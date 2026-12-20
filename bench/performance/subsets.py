#!/usr/bin/env python3
"""Known-size sampling. Check four kernels and compare two frozen schedules against Rust."""

import argparse
import csv
import ctypes as ct
import gzip
import io
import json
from pathlib import Path
import platform
import random
import re
from statistics import median
import subprocess
import sys

import arm64
from run import W, Result, assemble, replay
from schedules import compile_recipes
from upstream import digest
from paths import BUILD, HERE, RESULTS, UPSTREAM

WORK = BUILD / "subsets"
HEADER = BUILD / "kuno-subsets.h"
VECTORS = BUILD / "kuno-subsets.jsonl"
ENTRIES = ("reservoir", "floyd", "floyd_bits", "partial_shuffle")
SUFFIXES = ("", "_alt", "_plain")
M = 1 << 64


def recipes():
    result = []
    for suite, entry in [("transfer-m4", "reservoir"), ("phase914-m4", "mul_shuffle")]:
        prior = RESULTS / suite / "selected-schedules.json"
        template, = [r for r in json.loads(prior.read_text()) if r["entry"] == entry]
        result.extend(dict(template, entry=name) for name in ENTRIES)
    result.extend(dict(name="plain", entry=name, steps=[], scratch=True) for name in ENTRIES)
    return result


def kernels():
    plans = recipes()
    path = WORK / "recipes.json"
    path.write_text(json.dumps(plans, indent=2) + "\n")
    image, groups = {}, {}
    scheduled = compile_recipes(path)
    if len(scheduled) != len(plans):
        raise ValueError("Incomplete schedules")
    for i, (r, plan) in enumerate(zip(scheduled, plans)):
        if (r["id"], r["entry"], r["scratch"]) != ("sched_" + plan["name"], plan["entry"], True):
            raise ValueError("Unexpected schedule")
        orig = "kuno_gen_" + r["entry"]
        symbol = orig + SUFFIXES[i // len(ENTRIES)]
        label, *body = r["assembly"].replace(orig, symbol).splitlines()
        if label != symbol + ":" or not body:
            raise ValueError(symbol)
        image[symbol] = body
        groups.setdefault(orig, []).append(symbol)
    native = WORK / "selected.S"
    assemble(image, native)
    if platform.machine() in ("arm64", "aarch64"):
        native = WORK / "arm64.S"
        native.write_text(arm64.translate(image, "", promote=False))
        subprocess.run(["clang", "-c", native, "-o", native.with_suffix(".o")], check=True)
    elif (sys.platform, platform.machine()) != ("linux", "x86_64"):
        raise ValueError("Need ARM64 or x86-64 Linux")
    obj = native.with_suffix(".o")
    replay(groups, [obj], WORK, VECTORS)
    check(ct.CDLL(str(WORK / "check.so")), groups)
    return obj, plans


def reference(n, k, name, tape):
    reservoir = name.endswith("reservoir")
    partial = name.endswith("partial_shuffle")
    out = list(range(k)) if reservoir and k <= n else [M-1] * k
    if partial:
        out = list(range(n))
    if n < k:
        return 6, 0, None, out, set()
    used, seen = 0, set()
    for i in range(k if reservoir else n-k, n):
        while True:
            if used == len(tape):
                return 7, used, i, out, seen
            x, low = divmod(tape[used] * (i+1), M)
            used += 1
            if low >= M % (i+1):
                break
        if partial:
            out[x], out[i] = out[i], out[x]
        elif reservoir:
            if x < k:
                out[x] = i
        else:
            y = i if x in seen else x
            seen.add(y)
            out[i - (n-k)] = y
    return 5, used, n, out, seen


def check(lib, groups):
    layout = {k: int(v) for k, v in re.findall(r"#define (\w+) (\d+)", HEADER.read_text())}
    # The Rust ABI below uses a 14-word frame for all four entries.
    for entry in ENTRIES:
        fields = {"OUTPUT": 8, "SIZES": 6, "PTRS": 7, "SAMPLE": 5, "INVALID": 6, "MORE": 7}
        prefix = "KUNO_GEN_" + entry.upper() + "_"
        if layout[prefix + "WORDS"] > 14 or any(layout[prefix + k] != v for k, v in fields.items()):
            raise ValueError(f"Check the Rust frame layout for {entry}")
    masks = [1 << i for i in range(64)]
    for symbols in groups.values():
        for symbol in symbols:
            fn = getattr(lib, symbol)
            fn.argtypes = ct.POINTER(W), ct.POINTER(W), W
            fn.restype = Result
    rng = random.Random(1414)
    calls = 0
    for n, k in ([(n, k) for n in range(12) for k in range(n+2)] +
                 [(63, 31), (64, 64), (65, 33), (129, 128), (4096, 32), (1000000, 100)]):
        limit = min(4096, n + 8)
        words = [rng.getrandbits(64) for _ in range(limit)]
        cases = [words, [0] * limit, [1] * limit, [M-1] * limit, [0, 0] + words]
        cases += [words[:i] for i in range(min(n+2, 20))]
        for tape in cases:
            src = (W * len(tape))(*tape)
            for name, symbols in groups.items():
                partial = name.endswith("partial_shuffle")
                if partial and n > 4096:
                    continue  # The independent oracle compares every slot in the population.
                status, used, field, out, seen = reference(n, k, name, tape)
                extra, scratch = [], []
                if name.endswith("_bits"):
                    bits = [0] * (n//64 + 1)
                    for x in seen:
                        bits[x//64] |= 1 << (x % 64)
                    extra = masks + bits
                    scratch = masks + [0] * len(bits)
                initial = list(range(n)) if partial else [M-1] * k + scratch
                arg = (n-k if k <= n else n+1) if partial else n
                for symbol in symbols:
                    frame = (W * layout[name.upper()+"_WORDS"])()
                    arr = (W * len(initial))(*initial)
                    frame[0], frame[6], frame[7] = arg, len(arr), ct.addressof(arr)
                    reply = getattr(lib, symbol)(frame, src, len(tape))
                    actual = (reply.status, reply.cursor, frame[8] if status != 6 else None, list(arr))
                    if actual != (status, used, field, out + extra) or list(src) != tape:
                        raise ValueError(f"{symbol} failed at n={n}, k={k}, length={len(tape)}")
                    calls += 1
    print(f"Independent replay passed {calls} calls including collisions, rejection and partial writes")



def build(obj, plans, unbiased, fetch):
    flags = [] if unbiased else ["--no-default-features"]
    if not fetch:
        flags.append("--offline")
    target = WORK / "target"
    subprocess.run(["cargo", "rustc", "--release", "--locked", "--bin", "kuno-subsets",
                    *flags, "--manifest-path", UPSTREAM / "Cargo.toml", "--target-dir", target,
                    "--", f"-Cmetadata={digest(obj)}", f"-Clink-arg={obj}"], check=True)
    exe = target / "release/kuno-subsets"
    files = [WORK / "selected.S", WORK / "selected.o", obj, exe, HEADER, VECTORS,
             UPSTREAM / "Cargo.lock", UPSTREAM / "Cargo.toml", UPSTREAM / "subsets.rs", UPSTREAM / "ffi.rs",
             Path(__file__), HERE / "arm64.py", HERE / "schedules.py", HERE / "run.py"]
    info = dict(platform=platform.platform(), machine=platform.machine(),
                clang=subprocess.check_output(["clang", "--version"], text=True).splitlines()[0],
                rustc=subprocess.check_output(["rustc", "-V"], text=True).strip(),
                schedules=plans, rng="rand 0.9.2 SmallRng", seed=1414, rows_seed=2026,
                rand_unbiased=unbiased, hashes={p.name: digest(p) for p in files})
    return exe, info


MODES = ("Kernel", "Generated", "OneShot", "Validation")
METHODS = ("Reservoir", "Scan", "Bitmap", "Complement", "Stream", "Index",
           "ReservoirAlt", "ScanAlt", "BitmapAlt")


def methods(k):
    return [m for m in METHODS if k <= 4096 or not m.startswith("Scan")]


def validate(data, jobs, count):
    if len(jobs) != 11 or len(data) != count * len(MODES) * sum(len(methods(k)) for _, k in jobs):
        raise ValueError("Incomplete paired run")
    for n, k in jobs:
        for r in range(count):
            calls = data[n, k, r, "Kernel", "Stream"]["calls"]
            for m in methods(k):
                kernel = data[n, k, r, "Kernel", m]
                base = m.removesuffix("Alt").replace("Scan", "Bitmap")
                if m not in ("Stream", "Index"):
                    draws = n-k if base in ("Reservoir", "Complement") else k
                    if kernel["used"] < calls * draws:
                        raise ValueError(f"Missing tickets for {n}/{k}/{r}/{m}")
                for mode in MODES:
                    key = n, k, r, mode, m
                    t = data[key]
                    if t["calls"] != calls or calls <= 0 or t["ns"] <= 0:
                        raise ValueError(f"Unpaired measurements {key}")
                    if t["hash"] != kernel["hash"] or not 0 <= t["correct"] <= calls*k:
                        raise ValueError(f"Prefilled and generated samples disagree {key}")
                    if any(t[f] != data[n, k, r, mode, base][f] for f in ("used", "hash", "correct")):
                        raise ValueError(f"Schedules or membership tests disagree {key}")


def report(raw, rounds, warmup):
    data, jobs = {}, set()
    for row in csv.DictReader(io.StringIO(raw)):
        n, k = int(row["n"]), int(row["k"])
        jobs.add((n, k))
        key = n, k, int(row["round"]), row["mode"], row["method"]
        if key in data:
            raise ValueError(f"Duplicate measurement {key}")
        data[key] = {f: int(row[f]) for f in ("calls", "ns", "used", "hash", "correct")}
    validate(data, jobs, rounds + warmup)
    rng = random.Random(14)
    summary = {}
    ids = range(warmup, warmup + rounds)
    for n, k in sorted(jobs):
        # A simple choice made from the public input size alone.
        choice = "Scan" if k == 1 else ("Bitmap" if 2*k <= n else "Reservoir")
        job = summary[f"{n}x{k}"] = {"choice": choice, "bitmap_extra_bytes": 8*(65 + n//64)}
        for mode in MODES:
            times = {m: [data[n, k, r, mode, m]["ns"] / data[n, k, r, mode, m]["calls"]
                         for r in ids] for m in methods(k)}
            rust = min(("Stream", "Index"), key=lambda m: median(times[m]))
            results = job[mode] = {"rust": rust}
            for m, samples in times.items():
                used = sum(data[n, k, r, "Kernel", m]["used"] for r in ids)
                calls = sum(data[n, k, r, "Kernel", m]["calls"] for r in ids)
                stats = results[m] = dict(ns=median(samples), words_per_call=used / calls)
                for base in ("Stream", "Index", "Reservoir"):
                    ratios = [a / b for a, b in zip(times[base], samples)]
                    stats["vs_" + base] = median(ratios)
                    if base == rust and m not in ("Stream", "Index"):
                        boot = sorted(median(rng.choices(ratios, k=rounds)) for _ in range(2000))
                        stats["vs_rust_95"] = [boot[50], boot[1949]]
    return summary


def display(stats):
    print("Paired speedups over the faster Rust API in each mode")
    print(f"{'rows x k':>15}  {'Kuno':<10}", *(f"{m:>11}" for m in MODES))
    for job, info in stats.items():
        choice = info["choice"]
        ratios = [info[m][choice]["vs_" + info[m]["rust"]] for m in MODES]
        print(f"{job:>15}  {choice:<10}", *(f"{r:10.3f}x" for r in ratios))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="replay all schedules without Rust")
    parser.add_argument("--fetch", action="store_true", help="allow Cargo to fetch locked crates")
    parser.add_argument("--unbiased", action="store_true", help="enable rand/unbiased")
    parser.add_argument("--cpu", help="record host CPU model in the metadata")
    parser.add_argument("--rounds", default=80, type=int)
    parser.add_argument("--output", type=Path, default=WORK / "results")
    parser.add_argument("--report", type=Path, help="verify archived measurements without building")
    args = parser.parse_args()
    if args.report:
        info = json.loads((args.report / "run.json").read_text())
        with gzip.open(args.report / "rounds.csv.gz", "rt") as f:
            stats = report(f.read(), info["rounds"], info["warmup"])
        if stats != json.loads((args.report / "summary.json").read_text()):
            raise ValueError("Archived summary differs from paired measurements")
        print(f"Verified {len(stats)} subset jobs in {args.report}")
        display(stats)
        return
    if args.rounds < 1:
        parser.error("Expected positive --rounds")
    WORK.mkdir(parents=True, exist_ok=True)
    obj, plans = kernels()
    if args.check:
        return
    exe, info = build(obj, plans, args.unbiased, args.fetch)
    info.update(rounds=args.rounds, warmup=4, cpu=args.cpu)
    raw = subprocess.check_output([exe, str(args.rounds + info["warmup"])], text=True)
    stats = report(raw, args.rounds, info["warmup"])
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / "rounds.csv.gz").write_bytes(gzip.compress(raw.encode(), mtime=0))
    for name, payload in (("run", info), ("summary", stats)):
        (args.output / f"{name}.json").write_text(json.dumps(payload, indent=2) + "\n")
    print(f"Saved {len(stats)} subset jobs in {args.output}")
    display(stats)


if __name__ == "__main__":
    main()
