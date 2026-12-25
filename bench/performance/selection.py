#!/usr/bin/env python3
"""Paired subset ablations with a frozen selector and two upstream rand APIs."""

import argparse
import csv
import gzip
import io
import json
from pathlib import Path
import random
from statistics import median
import subprocess

from paths import ROOT, digest
from schedules import GATE
import subsets

# First the previous subset suite, then nine additional sizes fixed before timing.
ORIGINAL = [(64, 1), (64, 16), (64, 63), (4096, 32), (4096, 512), (4096, 2048),
            (4096, 4064), (65536, 64), (65536, 32768), (65536, 65504), (1_000_000, 100)]
ADDITIONAL = [(257, 4), (1024, 96), (1024, 128), (8192, 3072), (8192, 4608),
              (32768, 8), (131072, 1024), (131072, 98304), (1_000_000, 500000)]
JOBS = ORIGINAL + ADDITIONAL
MODES = ("Kernel", "Generated", "OneShot")
RUST = ("Stream", "Index")
SEED = 1703


def budgets(n, k):
    table = 65 + n//64
    return dict(Tight=0, Table=table, Dispatch=max(table, n-k))


def candidates(k):
    return ["Reservoir", "Bitmap", "Partial"] + (["Scan"] if k <= 512 else [])


def check_policy(exe):
    cases = {(n, k, cap) for n, k in JOBS for cap in budgets(n, k).values()}
    for n in [*range(33), 63, 64, 65, 512, 4096, 16384, 65536, (1 << 64)-1]:
        table = 65 + n//64
        for cut in (0, 4, 128, n//8, n//2, n):
            for k in range(max(0, cut-1), min((1 << 64)-1, n+1, cut+1)+1):
                for cap in (0, table-1, table, max(n-k-1, 0), max(n-k, 0), n):
                    cases.add((n, k, cap))
    ordered = sorted(cases)
    lines = "".join(f"{n} {k} {cap}\n" for n, k, cap in ordered)

    def query(command):
        return subprocess.check_output(command, cwd=ROOT, input=lines, text=True).splitlines()

    lean, rust = query([*GATE, "--select"]), query([exe, "--policy"])
    if len(lean) != len(ordered) or len(rust) != len(ordered):
        raise ValueError("Incomplete selector checks")
    decisions = {}
    for case, expected, actual in zip(ordered, lean, rust):
        method, words = expected.split()
        if expected != actual or int(words) > case[-1]:
            raise ValueError(f"{case} Lean {expected}, Rust {actual}")
        decisions[case] = dict(method=method, extra_words=int(words))
    print(f"Checked {len(ordered)} choices and workspace costs against Lean", flush=True)
    return {f"{n}x{k}": {arm: decisions[n, k, cap] for arm, cap in budgets(n, k).items()}
            for n, k in JOBS}


def measure(exe, count, batches):
    output = io.StringIO()
    for batch in range(batches):
        jobs = JOBS.copy()
        random.Random(SEED + batch).shuffle(jobs)
        order = "".join(f"{n} {k}\n" for n, k in jobs)
        raw = subprocess.check_output([exe, str(count), str(batch)], input=order, text=True)
        header, *rows = raw.splitlines()
        if batch == 0:
            output.write("batch," + header + "\n")
        for row in rows:
            output.write(f"{batch},{row}\n")
        print(f"Measured batch {batch+1}/{batches}", flush=True)
    return output.getvalue()


def validated(raw, info):
    data = {}
    for row in csv.DictReader(io.StringIO(raw)):
        key = (int(row["n"]), int(row["k"]), int(row["batch"]), int(row["round"]),
               row["mode"], row["method"])
        if key in data:
            raise ValueError(f"Duplicate measurement {key}")
        data[key] = {f: int(row[f]) for f in ("calls", "ns", "used", "hash")}
    seen = 0
    for n, k in JOBS:
        choices = info["decisions"][f"{n}x{k}"]
        targets = {a: a for a in RUST}
        for method in candidates(k):
            targets[method] = targets[method+"Plain"] = method
        for arm, cap in budgets(n, k).items():
            if choices[arm]["extra_words"] > cap:
                raise ValueError(f"Over budget {n}/{k}/{arm}")
            targets[arm] = choices[arm]["method"]
        for batch in range(info["batches"]):
            for r in range(info["rounds"] + info["warmup"]):
                job = n, k, batch, r
                for arm in ("Fixed", "Dispatch"):
                    probe = data[job + ("Selector", arm)]
                    if probe["calls"] != 16384 or probe["ns"] <= 0:
                        raise ValueError(f"Invalid selector probe {job}/{arm}")
                    seen += 1
                calls = data[job + ("Kernel", "Stream")]["calls"]
                for arm, target in targets.items():
                    # Linear Floyd and bitmap Floyd also agree on tape order and cursor.
                    direct = "Bitmap" if target == "Scan" else target
                    base = data[job + ("Kernel", direct)]
                    if target not in RUST:
                        draws = n-k if target == "Reservoir" else k
                        if base["used"] < calls*draws:
                            raise ValueError(f"Missing tickets {job}/{arm}")
                    for mode in MODES:
                        key = (*job, mode, arm)
                        t = data[key]
                        if t["calls"] != calls or calls <= 0 or t["ns"] <= 0:
                            raise ValueError(f"Invalid timing {key}")
                        if t["hash"] != base["hash"] or t["used"] != (base["used"] if mode == "Kernel" else 0):
                            raise ValueError(f"Disagreement on paired input {key}")
                        seen += 1
    if seen != len(data):
        raise ValueError("Unexpected observations")
    return data

def report(raw, info):
    data = validated(raw, info)
    rng = random.Random(SEED)
    rounds, warmup = info["rounds"], info["warmup"]
    ids = [(b, r) for b in range(info["batches"]) for r in range(warmup, warmup+rounds)]
    summary = {}
    for n, k in JOBS:
        key = f"{n}x{k}"
        choices = info["decisions"][key]
        picked = choices["Dispatch"]["method"]
        deltas = [(data[n, k, b, r, "Selector", "Dispatch"]["ns"] -
                   data[n, k, b, r, "Selector", "Fixed"]["ns"])/16384 for b, r in ids]
        job = summary[key] = {"selected": picked, "isolated_dispatch_ns": median(deltas)}
        arms = [*RUST, *choices]
        for m in candidates(k):
            arms.extend((m, m+"Plain"))
        for mode in MODES:
            times = {}
            for arm in arms:
                rows = [data[n, k, b, r, mode, arm] for b, r in ids]
                times[arm] = [row["ns"]/row["calls"] for row in rows]
            ns = {arm: median(samples) for arm, samples in times.items()}
            if mode == "Kernel":
                job["words_per_call"] = {}
                for arm in [*RUST, *candidates(k)]:
                    rows = [data[n, k, b, r, mode, arm] for b, r in ids]
                    job["words_per_call"][arm] = sum(t["used"] for t in rows)/sum(t["calls"] for t in rows)
            rust = min(RUST, key=ns.get)

            def paired(base, arm):
                return [a/b for a, b in zip(times[base], times[arm])]

            def speed(base, arm):
                return median(paired(base, arm))

            ratios = paired(rust, "Dispatch")
            # Resample paired rounds within each process, preserving batch sizes.
            batches = [ratios[i:i+rounds] for i in range(0, len(ratios), rounds)]
            boot = sorted(median(x for block in batches for x in rng.choices(block, k=rounds))
                          for _ in range(2000))
            direct = min(candidates(k), key=ns.get)
            job[mode] = dict(
                ns=ns, rust=rust, vs_rust=median(ratios), ci95=[boot[50], boot[1949]],
                batch_ratios=[median(block) for block in batches],
                vs_stream=speed("Stream", "Dispatch"), vs_index=speed("Index", "Dispatch"),
                schedule_only=speed("ReservoirPlain", "Reservoir"),
                algorithm_only=speed("ReservoirPlain", picked+"Plain"),
                combined=speed("ReservoirPlain", picked),
                with_dispatch=speed("ReservoirPlain", "Dispatch"),
                selected_schedule=speed(picked+"Plain", picked),
                vs_scheduled_reservoir=speed("Reservoir", "Dispatch"),
                dispatch_ns=median(a-b for a, b in zip(times["Dispatch"], times[picked])),
                best_measured=direct, vs_best_measured=speed(direct, "Dispatch"),
                budgets_vs_rust={arm: speed(rust, arm) for arm in choices})
    return summary


def display(stats):
    print("Paired ratios for reusable buffers with generation, then vs Rust for each mode")
    print("       n x k      choice     sched      algo      both   runtime    kernel     reuse      once")
    for key, job in stats.items():
        g = job["Generated"]
        ratios = [g[m] for m in ("schedule_only", "algorithm_only", "combined", "with_dispatch")]
        ratios += [job[mode]["vs_rust"] for mode in MODES]
        print(f"{key:>14}  {job['selected']:>9}", *(f"{v:9.3f}" for v in ratios))
    for mode in MODES:
        ratios = [job[mode]["vs_rust"] for job in stats.values()]
        print(f"{mode}: {sum(r > 1 for r in ratios)}/{len(ratios)} faster, median {median(ratios):.3f}x")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Run a single smoke round")
    parser.add_argument("--fetch", action="store_true", help="Allow Cargo to fetch locked crates")
    parser.add_argument("--unbiased", action="store_true", help="Enable rand/unbiased")
    parser.add_argument("--rounds", default=20, type=int, help="Timed rounds per process")
    parser.add_argument("--batches", default=3, type=int, help="Independent processes")
    parser.add_argument("--cpu", help="CPU model for the archive")
    parser.add_argument("--output", type=Path, default=subsets.WORK / "selection")
    parser.add_argument("--report", type=Path, help="Validate and summarize an existing archive")
    args = parser.parse_args()
    if args.report:
        info = json.loads((args.report / "run.json").read_text())
        with gzip.open(args.report / "rounds.csv.gz", "rt") as f:
            stats = report(f.read(), info)
        if stats != json.loads((args.report / "summary.json").read_text()):
            raise ValueError("Archived summary differs from paired measurements")
        display(stats)
        return
    if not (1 <= args.rounds < 65532 and 1 <= args.batches <= 65536):
        parser.error("Expected positive batch and round counts within seed range")
    subsets.WORK.mkdir(parents=True, exist_ok=True)
    subprocess.run([*GATE, "--subsets"], cwd=ROOT, check=True)
    obj, plans = subsets.kernels()
    exe, info = subsets.build(obj, plans, args.unbiased, args.fetch)
    info.update(rounds=args.rounds, batches=args.batches, warmup=4, cpu=args.cpu,
                order_seed=SEED, decisions=check_policy(exe))
    info.pop("rows_seed")
    for path in (Path(__file__), ROOT / "Kuno/Samplers/Subsets/Selection.lean",
                 ROOT / "Kuno/Samplers/Subsets/Reservoir.lean", ROOT / "Kuno/Samplers/Subsets/Bitmap.lean",
                 ROOT / "Kuno/Scheduling/Word.lean", ROOT / "tests/CompilerGate.lean"):
        info["hashes"][path.name] = digest(path)
    if args.check:
        info.update(rounds=1, warmup=0, batches=1)
        data = validated(measure(exe, 1, 1), info)
        print(f"Checked {len(data)} timings across {len(JOBS)} inputs")
        return
    raw = measure(exe, args.rounds + info["warmup"], args.batches)
    stats = report(raw, info)
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / "rounds.csv.gz").write_bytes(gzip.compress(raw.encode(), mtime=0))
    for name, payload in (("run", info), ("summary", stats)):
        (args.output / f"{name}.json").write_text(json.dumps(payload, indent=2) + "\n")
    display(stats)


if __name__ == "__main__":
    main()
