#!/usr/bin/env python3
"""Compare frozen Kuno schedules with actual GSL, NumPy, rand and rand_distr."""

import argparse
import csv
import gzip
import hashlib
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
from optimize import functions
from run import assemble, replay
from schedules import compile_recipes
from paths import BUILD, RESULTS, UPSTREAM

WORK = BUILD / "upstream"
GSL = WORK / "gsl-2.8"
ARCHIVE = WORK / "gsl-2.8.tar.gz"
URL = "https://ftp.gnu.org/gnu/gsl/gsl-2.8.tar.gz"
SHA256 = "6a99eeed15632c6354895b1dd542ed5a855c0f15d9ad1326c6fe2b2c9e423190"
SUITES = [
    ("phase914-m4", "ports", "compiled", ["cached_bound", "weighted", "inverse", "mul_shuffle"]),
    ("transfer-m4", "transfer", "transfer", ["reservoir", "urn"]),
]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(*cmd, **kw):
    subprocess.run(cmd, check=True, **kw)


def gsl(fetch):
    if not ARCHIVE.exists() and fetch:
        run("curl", "-fLsS", "--retry", "2", "-o", ARCHIVE, URL)
    if not ARCHIVE.exists() or digest(ARCHIVE) != SHA256:
        raise ValueError(f"Expected {ARCHIVE} with SHA256 {SHA256}. Use --fetch to download it.")
    if not GSL.exists():
        run("tar", "-xzf", ARCHIVE, "-C", WORK)
    if not (GSL / ".libs/libgsl.a").exists():
        for log, args in [("configure", ["./configure", "--disable-shared", "--enable-static",
                                         "CC=clang", "CFLAGS=-O3"]), ("make", ["make", "-j6"])]:
            with (WORK / f"{log}.log").open("w") as out:
                run(*args, cwd=GSL, stdout=out, stderr=subprocess.STDOUT)
    return [GSL / ".libs/libgsl.a", GSL / "cblas/.libs/libgslcblas.a"]


def kernels():
    recipes = []
    selected = {}
    api = []
    for suite, header, _, entries in SUITES:
        archive = RESULTS / suite
        recipes.extend(r for r in json.loads((archive / "selected-schedules.json").read_text())
                       if r["entry"] in entries)
        winners = json.loads((archive / "selection.json").read_text())
        layout = dict(re.findall(r"#define KUNO_GEN_(\w+) (\d+)", (BUILD / f"kuno-{header}.h").read_text()))
        for entry in entries:
            selected[entry] = winners[entry]
            e = entry.upper()
            fields = ", ".join(f"{s.lower()}: {layout[e+'_'+s]}" for s in ("WORDS", "OUTPUT", "SIZES", "PTRS"))
            api.append(f'extern "C" {{ fn kuno_gen_{entry}(f:*mut u64,t:*const u64,n:usize) -> Reply; }}\n'
                       f'const {e}: Kernel = Kernel {{ run: kuno_gen_{entry}, {fields} }};')
    path = WORK / "recipes.json"
    path.write_text(json.dumps(recipes, indent=2))
    plans = {(r["entry"], r["id"]): r for r in compile_recipes(path)}
    if set(plans) != set(selected.items()):
        raise ValueError("Selected schedules do not match the archived choices")
    image = functions(plans, selected)
    (WORK / "api.rs").write_text("\n".join(api) + "\n")
    x86 = WORK / "selected.S"
    assemble(image, x86)
    native = x86
    if platform.machine() in ("arm64", "aarch64"):
        native = WORK / "arm64.S"
        native.write_text(arm64.translate(image, "", promote=False))
        run("clang", "-c", native, "-o", native.with_suffix(".o"))
    elif (sys.platform, platform.machine()) != ("linux", "x86_64"):
        raise ValueError("Need ARM64 or x86-64 Linux")
    obj = native.with_suffix(".o")
    for _, _, vectors, entries in SUITES:
        names = ["kuno_gen_" + e for e in entries]
        replay({s: [s] for s in names}, [obj], WORK, BUILD / f"kuno-{vectors}.jsonl")
    return obj, selected


def build(fetch, standard):
    import os
    import numpy as np
    libs = gsl(fetch)
    libs += [Path(np.__file__).parent / "random/lib/libnpyrandom.a",
             Path(np.get_include()).parent / "lib/libnpymath.a"]
    for path in libs:
        if not path.is_file():
            raise ValueError(f"Missing static library {path}")
    obj, selected = kernels()
    target = WORK / "target"
    flags = ["--no-default-features"] if standard else []
    run("cargo", "rustc", "--release", "--locked", "--bin", "kuno-upstream", *flags, "--manifest-path", UPSTREAM / "Cargo.toml",
        "--target-dir", target, "--", *(f"-Clink-arg={path}" for path in [obj, *libs]),
        env=dict(os.environ, KUNO_API=str(WORK / "api.rs")))
    exe = target / "release/kuno-upstream"
    files = [*libs, WORK / "selected.S", obj, exe, UPSTREAM / "Cargo.lock", UPSTREAM / "Cargo.toml",
             UPSTREAM / "main.rs", UPSTREAM / "ffi.rs", WORK / "api.rs", Path(__file__)]
    info = dict(platform=platform.platform(), numpy=np.__version__, gsl=URL, gsl_sha256=SHA256,
                clang=subprocess.check_output(["clang", "--version"], text=True).splitlines()[0],
                rustc=subprocess.check_output(["rustc", "-V"], text=True).strip(),
                rand_unbiased=not standard, schedules=selected, hashes={p.name: digest(p) for p in files})
    return exe, info


def report(raw, rounds, warmup):
    rows = list(csv.DictReader(io.StringIO(raw)))
    groups = {}
    for row in rows:
        key = (row["mode"], row["case"])
        block = groups.setdefault(key, {}).setdefault(row["method"], {})
        r = int(row["round"])
        if r in block or int(row["ns"]) <= 0:
            raise ValueError(f"Bad measurement {row}")
        block[r] = row
    if len(groups) != 22 or sum(map(len, groups.values())) != 88:
        raise ValueError("Incomplete benchmark suite")

    rng = random.Random(12)
    summary = {"rng": {}, "tape": {}}
    ids = range(warmup + 1, rounds + warmup + 1)
    for (mode, case), group in sorted(groups.items()):
        results = summary[mode][case] = {}
        for method, data in sorted(group.items()):
            if sorted(data) != list(range(1, rounds + warmup + 1)):
                raise ValueError(f"Incomplete rounds for {case}/{method}")
            for r, row in data.items():
                same = groups["tape", case][method][r]
                if row["checksum"] != same["checksum"] or row["calls"] != group["Kuno"][r]["calls"]:
                    raise ValueError(f"Inconsistent paired run for {case}/{method}")
            ns = median(int(data[i]["ns"]) / int(data[i]["calls"]) for i in ids)
            words = median(int(data[i]["words"]) / int(data[i]["calls"]) for i in ids)
            setup = median(float(data[i]["build_ns"]) for i in ids)
            stats = results[method] = dict(ns=ns, words=words, build_ns=setup)
            if method == "Kuno":
                continue
            ratios = [int(data[i]["ns"]) / int(group["Kuno"][i]["ns"]) for i in ids]
            boot = sorted(median(rng.choices(ratios, k=rounds)) for _ in range(2000))
            stats.update(kuno_speedup=median(ratios), paired_95=[boot[50], boot[1949]])
        comparisons = " ".join(f"{m} {x['kuno_speedup']:.2f}x" for m, x in results.items() if m != "Kuno")
        print(f"{mode:4} {case:18} Kuno {results['Kuno']['ns']:8.2f} ns    {comparisons}")
    return summary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fetch", action="store_true", help="download GSL if missing")
    parser.add_argument("--rounds", default=120, type=int, help="measured rounds per workload")
    parser.add_argument("--standard-ranges", action="store_true", help="omit rand's optional unbiased feature")
    parser.add_argument("--output", type=Path, default=WORK / "results")
    parser.add_argument("--report", type=Path, help="check an archived run without building")
    args = parser.parse_args()
    if args.report:
        run_info = json.loads((args.report / "run.json").read_text())
        with gzip.open(args.report / "rounds.csv.gz", "rt") as f:
            summary = report(f.read(), run_info["rounds"], run_info["warmup"])
        if summary != json.loads((args.report / "summary.json").read_text()):
            raise ValueError("Summary does not match the paired timings")
        return
    if args.rounds < 1:
        parser.error("Expected positive --rounds")
    WORK.mkdir(parents=True, exist_ok=True)
    exe, info = build(args.fetch, args.standard_ranges)
    info.update(rounds=args.rounds, warmup=4, seed=1213)
    raw = subprocess.check_output([exe, str(args.rounds + info["warmup"])], text=True)
    summary = report(raw, args.rounds, info["warmup"])
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / "rounds.csv.gz").write_bytes(gzip.compress(raw.encode(), mtime=0))
    for name, data in [("run", info), ("summary", summary)]:
        (args.output / f"{name}.json").write_text(json.dumps(data, indent=2) + "\n")


if __name__ == "__main__":
    main()
