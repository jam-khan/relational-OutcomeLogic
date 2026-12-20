#!/usr/bin/env python3
"""Replay and measure weighted choice and speculative recovery kernels."""

import argparse
from bisect import bisect_right
from collections import Counter, deque
import csv
import gzip
import io
from itertools import accumulate, product
import json
import math
from pathlib import Path
import platform
from random import Random
from statistics import median
import struct
import subprocess
import sys

import arm64
from run import assemble, replay
from schedules import compile_recipes
from stress import Native, RADIX, draw
from upstream import digest, gsl, SHA256
from paths import BUILD, HERE, RESULTS, UPSTREAM

WORK = BUILD / "choices"
HEADER = BUILD / "kuno-choices.h"
VECTORS = BUILD / "kuno-choices.jsonl"
INPUT = RESULTS / "recovery-data"
ENTRIES = ("weighted", "inverse", "integer_alias", "spec_cdf", "ranked")


def kernels():
    prior = RESULTS / "phase914-m4/selected-schedules.json"
    frozen = {r["entry"]: r for r in json.loads(prior.read_text())}
    # Reuse the same plans on both table lookups and on both recovery searches.
    plans = [dict(frozen[{"integer_alias": "inverse", "ranked": "spec_cdf"}.get(e, e)], entry=e)
             for e in ENTRIES]
    path = WORK / "recipes.json"
    path.write_text(json.dumps(plans, indent=2) + "\n")
    image = {}
    scheduled = compile_recipes(path)
    if len(scheduled) != len(plans):
        raise ValueError("Incomplete schedules")
    for r, plan in zip(scheduled, plans):
        if (r["id"], r["entry"], r["scratch"]) != ("sched_" + plan["name"], plan["entry"], True):
            raise ValueError("Unexpected schedule")
        name, *body = r["assembly"].splitlines()
        if name != "kuno_gen_" + r["entry"] + ":" or not body:
            raise ValueError(name)
        image[name[:-1]] = body
    native = WORK / "selected.S"
    assemble(image, native)
    if platform.machine() in ("arm64", "aarch64"):
        native = WORK / "arm64.S"
        native.write_text(arm64.translate(image, "", promote=False))
        subprocess.run(["clang", "-c", native, "-o", native.with_suffix(".o")], check=True)
    elif (sys.platform, platform.machine()) != ("linux", "x86_64"):
        raise ValueError("Need ARM64 or x86-64 Linux")
    obj = native.with_suffix(".o")
    replay({name: [name] for name in image}, [obj], WORK, VECTORS)
    cpu = Native(WORK / "check.so", HEADER)
    for name in ENTRIES:
        if name in ENTRIES[:3]:
            fields = dict(WORDS=13 if name == "integer_alias" else 11, SIZES=7, PTRS=8, OUTPUT=9, INDEX=5, RESTART=6)
        else:
            n = 4 if name == "ranked" else 3
            fields = dict(WORDS=9+2*n, SIZES=7, PTRS=7+n, OUTPUT=7+2*n,
                          ACCEPTED=5, RECOVERED=6, INVALID=7)
        if any(cpu.layout[name.upper()+"_"+k] != v for k, v in fields.items()):
            raise ValueError("Rust frame no longer matches " + name)
    check_alias(cpu)
    check_recovery(cpu)
    print(f"Checked {cpu.calls} additional weighted and recovery calls")
    return obj, plans


def alias(ws):
    total, n = sum(ws), len(ws)
    small, large, table = deque(), deque(), [n]

    def push(i, mass):
        (small if mass < total else large).appendleft((i, mass))

    for i in reversed(range(n)):
        push(i, n*ws[i])
    while small and large:
        i, x = small.popleft()
        j, y = large.popleft()
        table.extend([x, i, j])
        push(j, y - (total-x))
    for j, y in small or large:
        if y != total:
            raise ValueError("Unbalanced alias column")
        table.extend([total, j, j])
    return table


def check_alias(cpu):
    lean = [r["buffers"][0] for r in map(json.loads, VECTORS.read_text().splitlines())
            if r["name"] == "kuno_gen_integer_alias" and not r["tape"]]
    fixtures = [[0, 2, 5, 9], [1], [0, 3, 0], [1, 2, 3, 4, 0], [2**62, 1], [RADIX-1]]
    if list(map(alias, fixtures)) != lean:
        raise ValueError("Lean and Python prepared tables differ")
    (WORK / "fixtures.txt").write_text("".join(
        " ".join(map(str, [len(w), *w, *a])) + "\n" for w, a in zip(fixtures, lean)))
    for weights in product(range(4), repeat=4):
        if not sum(weights):
            continue
        table = alias(weights)
        n = len(weights)
        bound = n * sum(weights)
        counts = Counter()
        for i in range(bound):
            r, j = divmod(i, n)
            cut, low, high = table[1+3*j:4+3*j]
            label = low if r < cut else high
            counts[label] += 1
            word = (i * RADIX + RADIX % bound + bound - 1) // bound
            words = [0, word] if RADIX % bound else [word]
            if draw(bound, words) != (i, len(words)):
                raise ValueError("Unexpected ticket")
            cpu.check("integer_alias", [bound, RADIX % bound], words, [table],
                      (5, len(words), label), control="kuno_gen_integer_alias")
        if [counts[i] for i in range(n)] != [n*w for w in weights]:
            raise ValueError("Alias law changed")


def inputs():
    info = json.loads((INPUT / "inputs.json").read_text())
    path = INPUT / "counts.bin.gz"
    if digest(path) != info["sha256"] or info["vocab"] != 32000 or len(info["rows"]) != 45:
        raise ValueError("Unexpected replay input")
    return info


def check_recovery(cpu):
    info = inputs()
    raw = gzip.decompress((INPUT / "counts.bin.gz").read_bytes())
    (WORK / "counts.bin").write_bytes(raw)
    n = info["vocab"]
    if len(raw) != len(info["rows"])*16*n:
        raise ValueError("Wrong length")
    rng = Random(1600)
    for index, row in enumerate(info["rows"]):
        q = list(struct.unpack_from(f"<{n}Q", raw, 16*n*index))
        p = list(struct.unpack_from(f"<{n}Q", raw, 16*n*index + 8*n))
        cdf = list(accumulate(max(y-x, 0) for x, y in zip(q, p)))
        base = list(accumulate((max(x-y, 0) for x, y in zip(q, p)), initial=0))
        total = 1 << row["bits"]
        no = [x for x in range(n) if q[x] > p[x]]
        if (sum(q), sum(p), base.pop(), cdf[-1], len(no)) != (
                total, total, row["reject"], row["reject"], row["rejecting_rows"]):
            raise ValueError("Unbalanced counts")
        # Boundary decisions in distinct rejecting rows and the most likely proposal.
        tests = [(q.index(max(q)), 0)]
        if no:
            tests += [(x, u) for x in (no[0], no[-1], rng.choice(no)) for u in (p[x], q[x]-1)]
        for x, u in tests:
            for ranked in (True, False):
                v = rng.randrange(max(cdf[-1], 1))
                r = base[x] + u - p[x] if ranked else v
                expected = (5, 0, x) if u < p[x] else (6, 0, bisect_right(cdf, r))
                name = "ranked" if ranked else "spec_cdf"
                cpu.check(name, [x, u] if ranked else [x, u, v], [],
                          [q, p, cdf, base] if ranked else [q, p, cdf], expected,
                          control="kuno_gen_" + name)


def build(obj, plans, fetch):
    libs = gsl(fetch)
    target = WORK / "target"
    subprocess.run(["cargo", "rustc", "--release", "--locked", "--bin", "kuno-choices",
                    "--no-default-features", *([] if fetch else ["--offline"]),
                    "--manifest-path", UPSTREAM / "Cargo.toml", "--target-dir", target,
                    "--", f"-Cmetadata={digest(obj)}", f"-Clink-arg={obj}",
                    *(f"-Clink-arg={p}" for p in libs)], check=True)
    exe = target / "release/kuno-choices"
    files = [WORK / "selected.S", WORK / "selected.o", obj, exe, HEADER, VECTORS, *libs,
             UPSTREAM / "Cargo.lock", UPSTREAM / "Cargo.toml", UPSTREAM / "choices.rs", UPSTREAM / "ffi.rs",
             Path(__file__), HERE / "arm64.py", HERE / "schedules.py", HERE / "run.py",
             INPUT / "inputs.json", INPUT / "counts.bin.gz"]
    return exe, dict(platform=platform.platform(), machine=platform.machine(),
                     clang=subprocess.check_output(["clang", "--version"], text=True).splitlines()[0],
                     rustc=subprocess.check_output(["rustc", "-V"], text=True).strip(),
                     schedules=plans, rng="rand 0.9.2 SmallRng", seed=1516, gsl=SHA256,
                     rand_unbiased=False, hashes={p.name: digest(p) for p in files})


def workloads():
    for kind in ("compact", "factor", "wide", "skew"):
        for n in (8, 64, 256, 1024, 4096):
            ours = ["Cdf", "Alias"]
            if kind in ("compact", "factor"):
                ours.append("Inverse")
            yield f"{kind}-{n}", ours, ["Index", "RustAlias", "Gsl"]
    for i, row in enumerate(inputs()["rows"]):
        methods = ["Delayed", "Ranked"]
        if (1 << row["bits"]) * max(1, row["reject"]) < RADIX:
            methods.append("Packed")
        yield f"recovery-{i}", methods, []


def read_run(out):
    info = json.loads((out / "run.json").read_text())
    path = out / "rounds.csv.gz"
    if digest(path) != info["sha256"] or any(
            digest(INPUT / name) != info["hashes"][name] for name in ("inputs.json", "counts.bin.gz")):
        raise ValueError("Inputs or measurements changed")
    with gzip.open(path, "rt") as f:
        rows = list(csv.DictReader(f))
    data = {}
    for row in rows:
        key = (row["case"], row["mode"], int(row["draws"]), row["method"])
        values = {k: int(v) for k, v in row.items() if k not in ("case", "mode", "method")}
        if values["round"] != len(data.setdefault(key, [])) + 1:
            raise ValueError("Missing or repeated round")
        data[key].append(values)
    size = 0
    for case, ours, rivals in workloads():
        for mode, count in groups(bool(rivals)):
            curves = {m: data[case, mode, count, m] for m in ours + rivals}
            size += len(curves)
            if any(len(v) != info["rounds"] for v in curves.values()):
                raise ValueError(f"Incomplete run for {case}")
            for i in range(info["rounds"]):
                batches = {m: curve[i] for m, curve in curves.items()}
                repeats = batches[ours[0]]["repeats"]
                calls = repeats*count
                for m, t in batches.items():
                    if t["repeats"] != repeats or repeats <= 0 or t["ns"] <= 0 or t["bytes"] <= 0:
                        raise ValueError(f"Unpaired measurements in {case}")
                    if t["words"] < calls or t["accepted"] > calls or (not calls and t["words"]):
                        raise ValueError(f"Invalid counts for {case}")
                    if m == "Delayed" and t["words"] < 2*calls - t["accepted"]:
                        raise ValueError("Missing delayed draws")
                    if m in ("Ranked", "Inverse") and t["words"] != calls:
                        raise ValueError("Unexpected retry at a power of two")
                if "Inverse" in ours and batches["Cdf"]["checksum"] != batches["Inverse"]["checksum"]:
                    raise ValueError("Compact and original power-of-two tickets diverged")
                if "Packed" in ours and batches["Packed"]["words"] == calls:
                    if batches["Packed"]["accepted"] != batches["Ranked"]["accepted"]:
                        raise ValueError("Packed draw changed the proposal rank")
    if len(data) != size:
        raise ValueError("Extra workloads")
    return data


def groups(weighted):
    yield "Build", 0
    yield "Hot", 4096
    counts = [1, 16, 256, 4096]
    if weighted:
        counts = [1, 4, 16, 64, 256, 1024, 4096, 8192, 16384]
        for n in [0] + counts:
            yield "Update", n
    for n in counts:
        yield "Total", n


def times(curve):
    return [r["ns"]/r["repeats"] for r in curve]


def select(curves, candidates):
    # Fit only odd rounds. Require a 3% margin and two thirds of paired wins.
    train = {m: times(curves[m])[::2] for m in candidates}
    base = train[candidates[0]]
    allowed = [m for m, t in train.items() if median(t) <= 0.97*median(base)
               and 3*sum(x < y for x, y in zip(t, base)) >= 2*len(t)]
    return min(allowed, key=lambda m: median(train[m]), default=candidates[0])


def write_csv(out, name, rows, verify):
    buf = io.StringIO()
    writer = csv.DictWriter(buf, fieldnames=rows[0], lineterminator="\n")
    writer.writeheader()
    for row in rows:
        writer.writerow({k: round(v, 6) if isinstance(v, float) else v for k, v in row.items()})
    if verify:
        if (out / name).read_text() != buf.getvalue():
            raise ValueError(f"Archived {name} differs from raw data")
    else:
        (out / name).write_text(buf.getvalue())


def report(out, verify=False):
    data = read_run(out)
    summary, choices, thresholds = [], [], []
    for case, ours, rivals in workloads():
        for mode, draws in groups(bool(rivals)):
            curves = {m: data[case, mode, draws, m] for m in ours + rivals}
            for m, curve in curves.items():
                samples = sorted(times(curve))
                tail = len(samples)//10
                calls = sum(r["repeats"]*draws for r in curve)
                summary.append(dict(case=case, mode=mode, draws=draws, method=m, bytes=curve[0]["bytes"],
                                    ns=median(samples), low_ns=samples[tail], high_ns=samples[-tail-1],
                                    words_per_draw=sum(r["words"] for r in curve)/calls if calls else "",
                                    accepted=sum(r["accepted"] for r in curve)/calls if calls and not rivals else ""))
            if not draws:
                continue
            # A public proposal rules out ranked reuse. With a fixed proposal
            # the caller must use an independent recovery ticket on rejection.
            contracts = {"index": ours} if rivals else {
                "private": ours, "public": [m for m in ours if m != "Ranked"]}
            for contract, legal in contracts.items():
                selected = select(curves, legal)
                test = {m: times(curves[m])[1::2] for m in legal + rivals}
                best = min(rivals or legal, key=lambda m: median(test[m]))
                ratios = [x/y for x, y in zip(test[best], test[selected])]
                choices.append(dict(case=case, mode=mode, draws=draws, contract=contract,
                                    selected=selected, ns=median(test[selected]),
                                    baseline=ours[0], baseline_ns=median(test[ours[0]]),
                                    best=best, best_ns=median(test[best]),
                                    speedup=median(ratios), wins=sum(r > 1 for r in ratios)))
        if not rivals:
            continue
        def fit(m, mode, n):
            return median(times(data[case, mode, n, m])[::2])
        for method in ours[1:]:
            saved = (fit("Cdf", "Hot", 4096) - fit(method, "Hot", 4096))/4096
            for mode in ("Total", "Update"):
                prep = "Build" if mode == "Total" else "Update"
                cost = fit(method, prep, 0) - fit("Cdf", prep, 0)
                counts = [n for s, n in groups(True) if s == mode and n]
                sustained = next((n for n in counts if all(
                    fit(method, mode, k) < fit("Cdf", mode, k) for k in counts if k >= n)), "")
                thresholds.append(dict(case=case, mode=mode, method=method, extra_ns=cost,
                                       saving_ns=saved, linear_draws=max(1, math.ceil(cost/saved)) if saved > 0 else "",
                                       first_sustained_win=sustained))
    write_csv(out, "summary.csv", summary, verify)
    write_csv(out, "selection.csv", choices, verify)
    write_csv(out, "break-even.csv", thresholds, verify)
    print(f"Checked {len(summary)} measurement groups and {len(choices)} policy comparisons")



def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Only compile and replay Kuno entries")
    parser.add_argument("--fetch", action="store_true", help="Fetch missing GSL and Rust dependencies")
    parser.add_argument("--rounds", default=21, type=int)
    parser.add_argument("--cpu", default=platform.processor(), help="CPU label for the run")
    parser.add_argument("--report", type=Path, help="Recompute summaries from an archived run")
    parser.add_argument("--output", type=Path, default=WORK)
    args = parser.parse_args()
    if args.report:
        report(args.report, verify=True)
        return
    if args.rounds < 2:
        parser.error("Use at least two rounds for validation")
    WORK.mkdir(exist_ok=True)
    obj, plans = kernels()
    if args.check:
        return
    exe, info = build(obj, plans, args.fetch)
    data = subprocess.check_output([exe, str(args.rounds), WORK / "fixtures.txt", WORK / "counts.bin"])
    out = args.output
    out.mkdir(parents=True, exist_ok=True)
    rows = gzip.compress(data, mtime=0)
    (out / "rounds.csv.gz").write_bytes(rows)
    info.update(cpu=args.cpu, rounds=args.rounds, sha256=digest(out / "rounds.csv.gz"))
    (out / "run.json").write_text(json.dumps(info, indent=2) + "\n")
    report(out)


if __name__ == "__main__":
    main()
