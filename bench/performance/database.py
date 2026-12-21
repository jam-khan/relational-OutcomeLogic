#!/usr/bin/env python3
"""Measure a fixed-size unordered SQL sample against three row-ID joins."""

import argparse
from collections import defaultdict
import csv
import ctypes as ct
import gzip
import json
from pathlib import Path
import platform
import random
from statistics import median
import subprocess
import sys
import time

from paths import BUILD, HERE, ROOT
from schedules import GATE

WORK = BUILD / "database"
K = (10, 100, 1000, 10000, 100000, 1000000)
SIZES = (100000, 1000000, 10000000, 100000000)
WIDTHS = (8, 64, 256)
TABLE_CAP = 4 * 1024**3
ARMS = ("duckdb", "numpy", "cpp", "kuno")
METHODS = ("Reservoir", "Scan", "Bitmap", "Partial")
DBLP_SHA = "9eb0bd30312ddd04e2624f7c36c0983a2e99b116f0385be5a7fce6d6170f4cb3"
FIELDS = ("table", "width", "n", "k", "round", "order", "arm", "id_ns", "total_ns",
          "words", "method", "scratch", "peak_buffer_bytes", "spill_bytes")
JOIN = "SELECT d.rowid AS rid, d.* FROM data d JOIN picks p ON d.rowid = p.idx"


def tables():
    synthetic = [("synthetic", n, w) for n in SIZES for w in WIDTHS if n*w <= TABLE_CAP]
    return [("dblp", 1049866, 16), ("tpch", 6001215, 32), *synthetic]


def plans(shapes):
    """Ask the Lean selector once at query planning time for each static shape."""
    requests = sorted(set(shapes))
    lines = "".join(f"{n} {k} {max(65 + n//64, n-k)}\n" for n, k in requests)
    answers = subprocess.check_output([*GATE, "--select"], input=lines, cwd=ROOT, text=True)
    if len(answers.splitlines()) != len(requests):
        raise ValueError("Missing Lean choices")
    result = {}
    for pair, line in zip(requests, answers.splitlines()):
        method, extra = line.split()
        result[pair] = (method, int(extra))
    return result


def build():
    import subsets
    from upstream import digest
    WORK.mkdir(exist_ok=True, parents=True)
    subsets.WORK.mkdir(exist_ok=True, parents=True)
    obj, recipes = subsets.kernels()
    flags = ["-O3", "-Wall", "-Wextra", "-Werror", "-std=c++17", "-fPIC",
             "-dynamiclib" if sys.platform == "darwin" else "-shared"]
    subprocess.run(["clang++", *flags, "-iquote", BUILD, HERE/"database.cpp", obj,
                    "-o", WORK/"ids.so"], check=True)
    return dict(schedule=recipes[0]["name"], flags=flags, object_sha256=digest(obj),
                compiler=subprocess.check_output(["clang++", "--version"], text=True).splitlines()[0])


def connect():
    import duckdb
    return duckdb.connect(config={"threads": 1, "memory_limit": "4GB",
                                  "temp_directory": str(WORK/"tmp")})


def certify(db):
    # This guard is for physical rowid in the private, immutable base table.
    # User-defined keys, views and predicates are deliberately outside the API.
    n, lo, hi = db.execute("SELECT count(*), min(rowid), max(rowid) FROM data").fetchall()[0]
    if n and (lo != 0 or hi != n-1):
        raise ValueError("Need dense row IDs")
    return n


def populate(db, table, n, width, path):
    from upstream import digest
    if table == "dblp":
        if digest(path) != DBLP_SHA:
            raise ValueError("Unexpected SNAP DBLP input")
        import numpy as np
        src, dst = np.loadtxt(path, dtype=np.int64).T.copy()
        db.register("edges", dict(src=src, dst=dst))
        db.execute("CREATE TABLE data AS SELECT * FROM edges")
        db.unregister("edges")
    elif table == "tpch":
        db.execute("LOAD '" + str(path.resolve()).replace("'", "''") + "'")
        db.execute("CALL dbgen(sf=1)")
        cols = ", ".join(f"{c}::BIGINT AS {c}" for c in
                         ("l_orderkey", "l_partkey", "l_suppkey", "l_linenumber"))
        db.execute("CREATE TABLE data AS SELECT " + cols + " FROM lineitem")
        for t in ("lineitem", "orders", "customer", "part", "partsupp", "supplier", "nation", "region"):
            db.execute("DROP TABLE " + t)
    else:
        cols = ", ".join(f"hash(i+{j*n}) AS c{j}" for j in range(width//8))
        db.execute(f"CREATE TABLE data AS SELECT {cols} FROM range({n}) t(i)")
    start = time.perf_counter_ns()
    if certify(db) != n:
        raise ValueError("Unexpected table size")
    return time.perf_counter_ns() - start


def native():
    fn = ct.CDLL(str(WORK/"ids.so")).draw_ids
    w = ct.c_uint64
    fn.argtypes = [ct.c_int, ct.c_int, w, w, w, ct.c_void_p, w]
    fn.restype = w
    return fn


def indices(fn, arm, n, k, seed, plan):
    import numpy as np
    if arm == "numpy":
        return np.random.default_rng(seed).choice(n, k, replace=False, shuffle=False), None
    method, extra = plan
    a = np.empty(k + extra, dtype=np.int64)
    words = fn(arm == "kuno", METHODS.index(method), n, k, seed, a.ctypes.data, len(a))
    if words == 2**64 - 1:
        raise ValueError("Unexpected kernel reply")
    return (a[n-k:] if method == "Partial" else a[:k]), words


def execute(db, fn, arm, n, k, seed, plan):
    start = time.perf_counter_ns()
    if arm == "duckdb":
        ids = words = None
        split = start
        sql = f"SELECT rowid AS rid, * FROM data USING SAMPLE reservoir({k} ROWS) REPEATABLE({seed})"
    else:
        ids, words = indices(fn, arm, n, k, seed, plan)
        split = time.perf_counter_ns()
        db.register("picks", {"idx": ids})
        sql = JOIN
    result = db.execute(sql).fetchnumpy()
    end = time.perf_counter_ns()
    return result, ids, words, split - start, end - start


def validate(result, ids, n, k, width):
    import numpy as np
    got = np.sort(result["rid"])
    if (got.size != k or (k and (got[0] < 0 or got[-1] >= n)) or
            np.any(got[1:] == got[:-1]) or
            any(len(a) != k for a in result.values()) or
            sum(a.dtype.itemsize for a in result.values()) != width + 8):
        raise ValueError("Invalid sample shape, bounds or multiplicity")
    if ids is not None and not np.array_equal(got, np.sort(ids)):
        raise ValueError("Join did not preserve selected positions")


def check(fn, choices):
    import numpy as np
    with connect() as db:
        db.execute("CREATE TABLE data AS SELECT i%3 AS v FROM range(257) t(i)")
        n = certify(db)
        for k in (0, 1, 4, 10, 64, 200, n):
            for seed in range(4):
                for arm in ARMS:
                    out, ids, used, _, _ = execute(db, fn, arm, n, k, seed, choices[n, k])
                    validate(out, ids, n, k, 8)
                    if not np.array_equal(out["v"], out["rid"] % 3):
                        raise ValueError("Wrong payload or lost duplicates")
                    if arm == "cpp":
                        control = ids, used
                    if arm == "kuno" and (not np.array_equal(ids, control[0]) or used != control[1]):
                        raise ValueError("C++ and Kuno disagree")
        db.execute("DELETE FROM data WHERE rowid = 4")
        try:
            certify(db)
        except ValueError:
            pass
        else:
            raise ValueError("Accepted a gap in row IDs")
    print("Validated joins, all four plans, empty/full samples, repeated values and ID gaps")


def start_profile(db):
    db.execute("SET enable_profiling='json'")
    db.execute("SET profiling_output='" + str(WORK/"profile.json").replace("'", "''") + "'")


def finish_profile(db):
    profile = json.loads(db.get_profiling_information())
    db.disable_profiling()
    return profile


def diagnose(fn, target):
    """Inspect the sharp change in join cost at 100M rows, separately from timing."""
    def operators(nodes):
        for node in nodes:
            yield node
            yield from operators(node.get("children", ()))

    n = max(SIZES)
    choices = plans([(n, k) for k in K])
    with connect() as db, (target/"operators.csv").open("w", newline="") as out:
        populate(db, "synthetic", n, 8, None)
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(["seed", "k", "arm", "operator", "output_rows", "groups_scanned",
                         "total_groups", "rows_scanned", "filter", "operator_ms"])
        for seed in (1801, 1802, 1803):
            for k in K:
                for arm in ("duckdb", "kuno"):
                    start_profile(db)
                    result, ids, *_ = execute(db, fn, arm, n, k, seed, choices[n, k])
                    profile = finish_profile(db)
                    validate(result, ids, n, k, 8)
                    if ids is not None:
                        db.unregister("picks")
                    for op in operators(profile["operator"]):
                        writer.writerow([seed, k, arm, op["name"], op["intermediate_rows"],
                                         op.get("row_groups_scanned"), op.get("total_row_groups_to_scan"),
                                         op.get("rows_scanned"), op["extra_info"].get("Dynamic Filters"),
                                         round(1000 * op["timing"], 4)])


def trial_order(rounds, rng):
    for r in range(-1, rounds):
        seed = rng.randrange(1, 2**31 - 1)
        order = list(ARMS)
        rng.shuffle(order)
        yield r, seed, order


def measure(db, fn, key, k, plan, rounds, rng, writer):
    import numpy as np
    table, n, width = key
    peaks = {}
    # Use one separate, profiled warmup per arm. Profiling never spans timed rounds.
    for r, seed, order in trial_order(rounds, rng):
        control = {}
        for pos, arm in enumerate(order):
            if r < 0:
                start_profile(db)
            out, ids, used, setup, total = execute(db, fn, arm, n, k, seed, plan)
            if r < 0:
                system = finish_profile(db)["system"]
                peaks[arm] = system["peak_buffer_memory"], system["peak_temp_dir_size"]
            if ids is not None:
                db.unregister("picks")
            validate(out, ids, n, k, width)
            if arm in ("cpp", "kuno"):
                control[arm] = ids.copy(), used
            if r >= 0:
                writer.writerow([table, width, n, k, r, pos, arm, setup, total, used,
                                 *plan, *peaks[arm]])
            del out, ids
        if not np.array_equal(control["kuno"][0], control["cpp"][0]) or control["kuno"][1] != control["cpp"][1]:
            raise ValueError("Mismatch on the same random stream")
    print(f"{table} {n} x {width} bytes, k={k} {plan[0]}", flush=True)


def audit(fn, directory, paths, choices, info):
    """Replay small samples and measure the number drawn from the second half."""
    from upstream import digest
    import duckdb
    import numpy as np
    info.update(inputs={k: digest(v) for k, v in paths.items()}, duckdb=duckdb.__version__,
                numpy=np.__version__, threads=1)
    batches, _ = archive(directory, info)
    with connect() as db, (directory/"split.csv").open("w", newline="") as out:
        populate(db, "synthetic", 4096, 8, None)
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(["k", "seed", "duckdb_upper_half", "kuno_upper_half"])
        for k in (1, 10, 100, 1000):
            for seed in range(1801, 1901):
                counts = []
                for arm in ("duckdb", "kuno"):
                    result, ids, *_ = execute(db, fn, arm, 4096, k, seed, choices[4096, k])
                    validate(result, ids, 4096, k, 8)
                    if ids is not None:
                        db.unregister("picks")
                    counts.append((result["rid"] >= 2048).sum())
                writer.writerow([k, seed, *counts])
    with (directory/"coverage.csv").open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(["table", "n", "width", "k", "seed", "arm", "min_id", "max_id",
                         "below_40960", "upper_half"])
        for name, n, width in tables():
            with connect() as db:
                populate(db, name, n, width, paths.get(name))
                for k in (10, 100):
                    for seed in replay_seeds(batches, (name, n, width, k)):
                        for arm in ("duckdb", "kuno"):
                            result, ids, *_ = execute(db, fn, arm, n, k, seed, choices[n, k])
                            validate(result, ids, n, k, width)
                            if ids is not None:
                                db.unregister("picks")
                            rid = result["rid"]
                            writer.writerow([name, n, width, k, seed, arm, rid.min(), rid.max(),
                                             (rid < 40960).sum(), (rid >= n//2).sum()])


def collect(args):
    import duckdb
    import numpy as np
    from upstream import digest
    info = build()
    fn = native()
    if args.diagnose:
        args.output.mkdir(parents=True, exist_ok=True)
        diagnose(fn, args.output)
        return
    jobs = tables() if not args.check else []
    shapes = [(n, k) for _, n, _ in jobs for k in K if k <= n]
    if args.audit:
        shapes.extend((4096, k) for k in (1, 10, 100, 1000))
    choices = plans(shapes + [(257, k) for k in (0, 1, 4, 10, 64, 200, 257)])
    check(fn, choices)
    if args.check:
        return
    paths = dict(dblp=args.dblp, tpch=args.tpch)
    if args.audit:
        audit(fn, args.audit, paths, choices, info)
        return
    if args.rounds < 1 or args.batch < 1:
        raise ValueError("Need positive batch and round counts")
    target = args.output
    target.mkdir(parents=True, exist_ok=True)
    info.update(rounds=args.rounds, seed=1800 + args.batch, threads=1, duckdb=duckdb.__version__,
                python=platform.python_version(), numpy=np.__version__, machine=platform.machine(),
                system=platform.platform(), cpu=args.cpu, table_cap=TABLE_CAP,
                inputs={k: digest(v) for k, v in paths.items()}, tables=[])
    batch = f"batch-{args.batch}"
    rng = random.Random(info["seed"])
    with gzip.open(target / f"{batch}.csv.gz", "wt", newline="") as raw:
        writer = csv.writer(raw)
        writer.writerow(FIELDS)
        for key in jobs:
            name, n, width = key
            with connect() as db:
                guard = populate(db, name, n, width, paths.get(name))
                info["tables"].append(dict(name=name, n=n, width=width, guard_ns=guard))
                counts = [k for k in K if k <= n]
                rng.shuffle(counts)
                for k in counts:
                    measure(db, fn, key, k, choices[n, k], args.rounds, rng, writer)
                    raw.flush()
    (target / f"{batch}.json").write_text(json.dumps(info, indent=2) + "\n")


def read_batch(path, shapes):
    """Keep the four measurements in a round paired, even after shuffling."""
    meta = json.loads(path.read_text())
    guards = {(t["name"], t["n"], t["width"]): t["guard_ns"] for t in meta.pop("tables")}
    if list(guards) != tables() or min(guards.values()) <= 0 or meta["inputs"]["dblp"] != DBLP_SHA:
        raise ValueError(f"{path}: inconsistent snapshot")
    rounds = meta["rounds"]
    groups = {key: [{} for _ in range(rounds)] for key in shapes}
    with gzip.open(path.with_suffix(".csv.gz"), "rt", newline="") as stream:
        reader = csv.DictReader(stream)
        if reader.fieldnames != list(FIELDS):
            raise ValueError(f"{path}: wrong columns")
        for raw in reader:
            row = {f: int(v) if f not in ("table", "method", "arm") and v else v
                   for f, v in raw.items()}
            key = row["table"], row["n"], row["width"], row["k"]
            r, arm = row["round"], row["arm"]
            if (key not in groups or not 0 <= r < rounds or arm not in ARMS or arm in groups[key][r]
                    or not 0 <= row["id_ns"] < row["total_ns"] or row["peak_buffer_bytes"] <= 0
                    or row["spill_bytes"] < 0 or (row["id_ns"] == 0) != (arm == "duckdb")
                    or (row["words"] == "") != (arm in ("duckdb", "numpy"))):
                raise ValueError(f"{path}: invalid observation {key} {r} {arm}")
            groups[key][r][arm] = row
    rng = random.Random(meta["seed"])
    for key in tables():
        counts = [k for k in K if k <= key[1]]
        rng.shuffle(counts)
        for k in counts:
            for r, seed, order in trial_order(rounds, rng):
                if r < 0:
                    continue
                pair = groups[(*key, k)][r]
                if (len(pair) != len(ARMS) or any(pair[a]["order"] != i for i, a in enumerate(order))
                        or pair["kuno"]["words"] != pair["cpp"]["words"]):
                    raise ValueError(f"{path}: incomplete or mismatched round {key}, k={k}")
                pair["kuno"]["seed"] = seed
    return meta, guards, groups


def replay_seeds(batches, shape):
    return [p["kuno"]["seed"] for batch in batches for p in batch[shape]]


def archive(directory, required=None):
    shapes = [(*key, k) for key in tables() for k in K if k <= key[1]]
    paths = sorted(directory.glob("batch-*.json"))
    if not paths or {p.with_suffix(".csv.gz") for p in paths} != set(directory.glob("batch-*.csv.gz")):
        raise ValueError("Missing batch data or metadata")
    batches, guards, seeds = [], defaultdict(list), set()
    common = None
    for path in paths:
        meta, guard, groups = read_batch(path, shapes)
        if required and any(meta[k] != v for k, v in required.items()):
            raise ValueError(f"{path}: replay needs the original kernels, data and packages")
        seed = meta.pop("seed")
        if seed in seeds or (common and meta != common) or meta["rounds"] < 1:
            raise ValueError(f"{path}: repeated seed or incompatible runs")
        seeds.add(seed)
        common = meta
        batches.append(groups)
        for key, value in guard.items():
            guards[key].append(value)
    return batches, guards


def report(directory):
    """Rebuild the complete comparison from the raw archive, with no numerical packages."""
    batches, guards = archive(directory)

    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["table", "n", "width", "k", "method", "scratch_words", "random_words",
                     "rounds", "wins", "guard_ms", *(a + "_ms" for a in ARMS),
                     *(a + "_ids_us" for a in ARMS[1:]), *(a + "_join_ms" for a in ARMS[1:]),
                     *(a + "_peak_mib" for a in ARMS), "max_temp_bytes", "duckdb_over_kuno",
                     "batch_min", "batch_max", "with_guard", "cpp_over_kuno", "numpy_over_kuno"])
    for key in batches[0]:
        _, n, _, k = key
        pairs = [p for batch in batches for p in batch[key]]
        (method, scratch), = {(r["method"], r["scratch"]) for p in pairs for r in p.values()}
        expected = {"Bitmap": 65 + n//64, "Partial": n-k, "Scan": 0, "Reservoir": 0}
        words = [p["kuno"]["words"] for p in pairs]
        if scratch != expected[method] or min(words) < (n-k if method == "Reservoir" else k):
            raise ValueError(f"Invalid workspace or draw count at {key}")

        def duration(arm, group):
            return median(p[arm]["total_ns"] for p in group)

        def med(arm, field):
            return median(p[arm][field] for p in pairs)

        times = {a: duration(a, pairs) for a in ARMS}
        base, kuno = times["duckdb"], times["kuno"]
        guard = median(guards[key[:3]])
        ratios = [duration("duckdb", b[key]) / duration("kuno", b[key]) for b in batches]
        wins = sum(p["duckdb"]["total_ns"] > p["kuno"]["total_ns"] for p in pairs)
        joins = [median(p[a]["total_ns"] - p[a]["id_ns"] for p in pairs) for a in ARMS[1:]]
        writer.writerow([*key, method, scratch, median(words), len(pairs), wins, round(guard/1e6, 6),
                         *(round(times[a]/1e6, 6) for a in ARMS),
                         *(round(med(a, "id_ns")/1e3, 3) for a in ARMS[1:]),
                         *(round(t/1e6, 6) for t in joins),
                         *(round(med(a, "peak_buffer_bytes")/2**20, 3) for a in ARMS),
                         max(r["spill_bytes"] for p in pairs for r in p.values()),
                         *(round(r, 5) for r in (base/kuno, min(ratios), max(ratios),
                             base/(kuno+guard), times["cpp"]/kuno, times["numpy"]/kuno))])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--diagnose", action="store_true", help="profile the 100M-row queries")
    mode.add_argument("--audit", type=Path, help="replay archived small samples and inspect ID coverage")
    mode.add_argument("--report", type=Path, help="verify archived rounds and print CSV")
    parser.add_argument("--batch", type=int, default=1)
    parser.add_argument("--rounds", type=int, default=9)
    parser.add_argument("--output", type=Path, default=WORK/"results")
    parser.add_argument("--cpu", default=platform.machine())
    parser.add_argument("--dblp", type=Path, default=WORK/"dblp.gz")
    parser.add_argument("--tpch", type=Path, default=WORK/"tpch.duckdb_extension")
    args = parser.parse_args()
    if args.report:
        report(args.report)
    else:
        collect(args)
