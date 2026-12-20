#!/usr/bin/env python3
"""Replay three scheduled shuffles, check the C epoch client and time real callers."""

import argparse
import csv
import ctypes as ct
import gzip
import io
import json
from pathlib import Path
import platform
import random
from statistics import median
import subprocess
import sys

import arm64
from run import W, assemble, replay
from schedules import compile_recipes
from paths import BUILD, HERE, RESULTS, ROOT, UPSTREAM

WORK = BUILD / "epochs"
CLIENT = ROOT / "clients"
VECTORS = BUILD / "kuno-epochs.jsonl"
FEEDS = {"mul_shuffle": "epoch_feed", "gcc_shuffle": "epoch_feed_rank",
         "single_shuffle": "epoch_feed_single"}


def run(*args):
    subprocess.run(args, check=True)


def kernels():
    # Freeze one recipe for the ablation, including the single-draw control.
    prior = RESULTS / "phase914-m4/selected-schedules.json"
    template, = [r for r in json.loads(prior.read_text()) if r["entry"] == "mul_shuffle"]
    recipes = [dict(template, entry=name) for name in FEEDS]
    path = WORK / "recipes.json"
    path.write_text(json.dumps(recipes, indent=2) + "\n")
    image = {}
    for r in compile_recipes(path):
        symbol = "kuno_gen_" + r["entry"]
        label, *body = r["assembly"].splitlines()
        if label != symbol + ":" or not body or not r["scratch"] or symbol in image:
            raise ValueError(f"Bad scheduled entry {symbol}")
        image[symbol] = body
    if set(image) != {"kuno_gen_" + k for k in FEEDS}:
        raise ValueError("Missing scheduled shuffles")
    native = WORK / "selected.S"
    assemble(image, native)
    if platform.machine() in ("arm64", "aarch64"):
        native = WORK / "arm64.S"
        native.write_text(arm64.translate(image, "", promote=False))
        run("clang", "-c", native, "-o", native.with_suffix(".o"))
    elif (sys.platform, platform.machine()) != ("linux", "x86_64"):
        raise ValueError("Need ARM64 or x86-64 Linux")
    objects = [native.with_suffix(".o"), WORK / "epoch.o"]
    run("clang", "-O3", "-Wall", "-Werror", "-fPIC", "-std=c11", "-DKUNO_EPOCH_COMPARE",
        "-I", BUILD, "-c", CLIENT / "epoch.c", "-o", objects[1])
    replay({name: [name] for name in image}, objects, WORK, VECTORS)
    check_client(ct.CDLL(str(WORK / "check.so")))
    return objects, recipes


class Epoch(ct.Structure):
    _fields_ = [("ids", ct.POINTER(W))] + [(s, W) for s in ("size", "next", "workers", "offset", "ready")]


def check_client(lib):
    """Check all splits, including changing the paired algorithm at a refill."""
    ep, ptr = ct.POINTER(Epoch), ct.POINTER(W)
    lib.epoch_init.argtypes = ep, ptr, W, W, W
    lib.epoch_batch.argtypes = ep, ptr, W
    lib.epoch_batch.restype = W
    for name in FEEDS.values():
        getattr(lib, name).argtypes = ep, ptr, W, ptr

    def check(actual, expected):
        if actual != expected:
            raise ValueError(f"Got {actual}, expected {expected} for {context}")

    calls = complete = 0
    for line in VECTORS.read_text().splitlines():
        c = json.loads(line)
        name = FEEDS[c["name"][len("kuno_gen_"):]]
        n, tape = len(c["buffers"][0]), c["tape"]
        done = c["status"] == 5
        choices = [name] if name == "epoch_feed_single" else ["epoch_feed", "epoch_feed_rank"]
        for split in range(len(tape) + 1):
            parts = [tape[:split], tape[split:]]
            blocks = [(W * len(p))(*p) for p in parts]
            for second in choices:
                for workers in sorted({1, 3, n + 2}):
                    covered = []
                    for rank in range(workers):
                        context = (name, second, n, tape, split, workers, rank)
                        e, ids, out = Epoch(), (W * n)(), (W * 3)()
                        check(lib.epoch_init(e, ids, n, rank, workers), 1)
                        used = 0
                        for fn, block in zip((name, second), blocks):
                            check(lib.epoch_batch(e, out, 3), 0)
                            cursor = W()
                            ready = getattr(lib, fn)(e, block, len(block), cursor)
                            used += cursor.value
                            if ready == 1:
                                break
                            check((ready, cursor.value), (0, len(block)))
                        check((ready, e.ready, used, list(ids)),
                              (int(done), int(done), c["cursor"], c["after"][0]))
                        check(lib.epoch_batch(e, out, 0), 0)
                        rows = []
                        for _ in range(n + 1):
                            got = lib.epoch_batch(e, out, 3)
                            if not got:
                                break
                            rows.extend(out[:got])
                        check(rows, c["after"][0][rank::workers] if done else [])
                        if not done:
                            check([e.next], c["fields"])
                        covered.extend(rows)
                        calls += 1
                    if done:
                        check(sorted(covered), list(range(n)))
                        complete += 1
            check([list(b) for b in blocks], parts)
    print(f"Epoch replay passed {calls} worker runs, {complete} complete partitions")



def build(objects, recipes, fetch, unbiased):
    import upstream
    upstream.WORK.mkdir(exist_ok=True)
    libs = upstream.gsl(fetch)
    flags = [] if unbiased else ["--no-default-features"]
    target = WORK / "target"
    run("cargo", "rustc", "--release", "--locked", "--bin", "kuno-epochs", *flags,
        "--manifest-path", UPSTREAM / "Cargo.toml", "--target-dir", target, "--",
        *(f"-Clink-arg={p}" for p in [*objects, *libs]))
    exe = target / "release/kuno-epochs"
    files = [*libs, *objects, exe, UPSTREAM / "Cargo.lock", UPSTREAM / "Cargo.toml", UPSTREAM / "epochs.rs",
             UPSTREAM / "ffi.rs", CLIENT / "epoch.c", CLIENT / "epoch.h", WORK / "selected.S",
             BUILD / "kuno-epochs.h", VECTORS, Path(__file__), HERE / "arm64.py"]
    info = dict(platform=platform.platform(), machine=platform.machine(),
                gsl=upstream.URL, gsl_sha256=upstream.SHA256,
                clang=subprocess.check_output(["clang", "--version"], text=True).splitlines()[0],
                rustc=subprocess.check_output(["rustc", "-V"], text=True).strip(),
                schedules=recipes, rng="rand 0.9.2 SmallRng", seed=1213, batch=64,
                rand_unbiased=unbiased, hashes={p.name: upstream.digest(p) for p in files})
    return exe, info


def report(raw, rounds, warmup):
    methods = ["Multiply", "Division", "Single", "Gsl", "Rust"]
    data = {}
    jobs = set()
    for row in csv.DictReader(io.StringIO(raw)):
        job = tuple(int(row[x]) for x in ("rows", "workers", "chunk"))
        jobs.add(job)
        key = job, row["mode"], row["method"], int(row["round"])
        if key in data:
            raise ValueError(f"Duplicate measurement {key}")
        data[key] = {k: int(row[k]) for k in ("calls", "ns", "used", "blocks", "hash")}
    if not jobs or len(data) != len(jobs) * 2 * len(methods) * (rounds + warmup):
        raise ValueError("Incomplete paired run")
    rng = random.Random(13)
    summary = {}
    for job in sorted(jobs):
        n, workers, chunk = job
        case = f"{n}x{workers}c{chunk}"
        for r in range(rounds + warmup):
            for m in methods:
                t, e = (data[job, mode, m, r] for mode in ("shuffle", "epoch"))
                if t["hash"] != e["hash"] or t["calls"] != e["calls"] or t["calls"] <= 0:
                    raise ValueError(f"Prefilled and generated runs disagree on {job}/{m}/{r}")
                if m in methods[:3]:
                    if e["used"] != t["used"] * workers or e["blocks"] * chunk < e["used"]:
                        raise ValueError(f"Word count mismatch on {job}/{m}/{r}")
                for mode in ("shuffle", "epoch"):
                    row = data[job, mode, m, r]
                    mul = data[job, mode, "Multiply", r]
                    if row["calls"] != mul["calls"] or row["ns"] <= 0:
                        raise ValueError(f"Unpaired measurements on {job}/{m}/{r}")
                    if m == "Division" and any(row[k] != mul[k] for k in ("hash", "used", "blocks")):
                        raise ValueError(f"Paired algorithms disagree on {job}/{r}")
        for mode in ("shuffle", "epoch"):
            ids = range(warmup, warmup + rounds)
            results = summary.setdefault(case, {})[mode] = {}
            for m in methods:
                times = [data[job, mode, m, r] for r in ids]
                ns = median(t["ns"] / t["calls"] for t in times)
                # The two libraries consume on demand. Infer counts by replaying the
                # corresponding prefilled streams without adding a counter to the RNG.
                words = median(data[job, "shuffle", m, r]["used"] /
                               data[job, "shuffle", m, r]["calls"] for r in ids)
                stats = results[m] = dict(ns=ns, used_per_worker=words)
                if mode == "epoch":
                    blocks = median(t["blocks"] / t["calls"] / workers for t in times)
                    stats.update(blocks_per_worker=blocks, generated_per_worker=(
                        blocks * chunk if m in methods[:3] else words))
                if m != "Multiply":
                    ratios = [data[job, mode, m, r]["ns"] / data[job, mode, "Multiply", r]["ns"]
                              for r in ids]
                    boot = sorted(median(rng.choices(ratios, k=rounds)) for _ in range(2000))
                    stats.update(mul_speedup=median(ratios), paired_95=[boot[50], boot[1949]])
            relative = " ".join(f"{m} {results[m]['mul_speedup']:.2f}x" for m in methods[1:])
            print(f"{mode:7} {case:15} {results['Multiply']['ns']:10.1f} ns    {relative}")
    return summary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="check the kernels and client only")
    parser.add_argument("--fetch", action="store_true", help="download GSL if missing")
    parser.add_argument("--unbiased", action="store_true", help="enable rand's unbiased feature")
    parser.add_argument("--rounds", default=120, type=int)
    parser.add_argument("--cpu", help="record host CPU model in the run metadata")
    parser.add_argument("--output", type=Path, default=WORK / "results")
    parser.add_argument("--report", type=Path, help="check an archived run without building")
    args = parser.parse_args()
    if args.report:
        info = json.loads((args.report / "run.json").read_text())
        with gzip.open(args.report / "rounds.csv.gz", "rt") as f:
            stats = report(f.read(), info["rounds"], info["warmup"])
        if stats != json.loads((args.report / "summary.json").read_text()):
            raise ValueError("Archived summary differs from the paired measurements")
        return
    if args.rounds < 1:
        parser.error("Expected positive --rounds")
    WORK.mkdir(parents=True, exist_ok=True)
    objects, recipes = kernels()
    if args.check:
        return
    exe, info = build(objects, recipes, args.fetch, args.unbiased)
    info.update(rounds=args.rounds, warmup=4, cpu=args.cpu)
    raw = subprocess.check_output([exe, str(args.rounds + info["warmup"])], text=True)
    stats = report(raw, args.rounds, info["warmup"])
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / "rounds.csv.gz").write_bytes(gzip.compress(raw.encode(), mtime=0))
    for name, payload in (("run", info), ("summary", stats)):
        (args.output / f"{name}.json").write_text(json.dumps(payload, indent=2) + "\n")


if __name__ == "__main__":
    main()
