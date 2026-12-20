#!/usr/bin/env python3
"""Check emitted sampler rewrites and measure them under the same compiler plan."""

import argparse
from bisect import bisect_right
from collections import Counter
import csv
import hashlib
import json
from itertools import accumulate, product
from pathlib import Path
import platform
from random import Random
import re
from statistics import median
import subprocess
import sys

import arm64
from run import CC, assemble, replay
from stress import Native, RADIX, draw
from paths import BUILD, HERE

WORK = BUILD / "rewrites"
HEADER = BUILD / "kuno-rewrites.h"


def build():
    WORK.mkdir(exist_ok=True)
    header = HEADER.read_text()
    names = re.findall(r"extern KunoResult (\w+)\(", header)
    functions = {}
    for line in (BUILD / "kuno-rewrites.S").read_text().splitlines():
        if line.startswith("kuno_gen_") and line.endswith(":"):
            name = line[:-1]
            functions[name] = []
        elif line:
            functions[name].append(line)
    if list(functions) != names or len(names) != 5:
        raise ValueError("regenerate the rewrite catalog with CompilerGate --rewrites")
    native = WORK / "x64.S"
    assemble(functions, native)
    if platform.machine() in ("arm64", "aarch64"):
        native = WORK / "arm64.S"
        native.write_text(arm64.translate(functions, header, promote=False))
    elif platform.machine() != "x86_64" or sys.platform != "linux":
        raise RuntimeError("native measurements support ARM64 or x86-64 Linux")
    obj = WORK / "native.o"
    subprocess.run(["clang", "-c", native, "-o", obj], check=True)
    replay({name: [name] for name in names}, [obj], WORK, BUILD / "kuno-rewrites.jsonl")
    subprocess.run([*CC, HERE / "rewrites.c", obj, "-o", WORK / "measure"], check=True)


def speculative(cpu):
    pairs = multiple = 0
    tables = list(product(range(3), repeat=4))
    for q, p in product(tables, repeat=2):
        if not sum(p) or sum(p) != sum(q):
            continue
        pairs += 1
        multiple += sum(x > y for x, y in zip(q, p)) > 1
        extra = [max(y-x, 0) for x, y in zip(q, p)]
        starts = list(accumulate((max(x-y, 0) for x, y in zip(q, p)), initial=0))[:-1]
        prefix = list(accumulate(extra))
        recovery = [i for i, count in enumerate(extra) for _ in range(count)]
        # Consecutive rejected tickets must fund each surplus row exactly once.
        unused = iter(recovery)
        ranked, reference = Counter(), Counter()
        for x, count in enumerate(q):
            for u in range(count):
                accept = u < p[x]
                reply = (5, 0, x) if accept else (6, 0, next(unused))
                cpu.check("ranked", [x, u], [], [list(q), list(p), prefix, starts],
                          reply, control="kuno_gen_ranked")
                ranked[reply] += 1
                for v in range(max(1, len(recovery))):
                    base = (5, 0, x) if accept else (6, 0, recovery[v])
                    cpu.check("speculative", [x, u, v], [], [list(q), list(p)], base,
                              control="kuno_gen_speculative")
                    cpu.check("spec_cdf", [x, u, v], [], [list(q), list(p), prefix], base,
                              control="kuno_gen_spec_cdf")
                    reference[base] += 1
        if reference != Counter({k: v * max(1, len(recovery)) for k, v in ranked.items()}):
            raise ValueError(f"joint acceptance/token law changed for {q}, {p}")
    print(f"Checked {pairs} balanced four-token tables including {multiple} with multiple rejecting rows")


def weighted(cpu):
    rng = Random(12)
    for m, d in [(1, 1), (6, 2), (4, 3), (4, 2**61+1), (17, 7), (64, 2**20)]:
        for i in range(80):
            cdf = sorted(rng.randrange(m+1) for _ in range(i % 18))
            inv = [bisect_right(cdf, j) for j in range(m)]
            tape = [0] * (i % 4) + [rng.randrange(RADIX) for _ in range(i % 7)]
            for name, n, table in [("weighted", m*d, [x*d for x in cdf]), ("inverse", m, inv)]:
                ticket, cursor = draw(n, tape)
                label = 0 if ticket is None else bisect_right(cdf, ticket // (n // m))
                expected = (6, cursor) if ticket is None else (5, cursor, label)
                cpu.check(name, [n, RADIX % n], tape, [table], expected, control="kuno_gen_" + name)


def validate(rows, rounds):
    for case in ("spec_small", "spec_wide", "weighted_exact", "weighted_retry"):
        for i in range(rounds):
            group = {r["variant"]: r for r in rows if r["case"] == case and int(r["round"]) == i}
            if case.startswith("spec"):
                same = ["linear", "cdf_eager", "cdf_delayed"]
                charge = "ranked"
            else:
                same = ["inverse", "scaled_cdf"]
                if case == "weighted_exact":
                    same.append("reference")
                charge = "inverse"
            if len({group[k]["checksum"] for k in same}) != 1 or float(group[charge]["words"]) != 1:
                raise ValueError(f"timed driver regression in {case}, round {i}")


def report(rows, out):
    rng = Random(12)
    cases = {}
    for case in dict.fromkeys(r["case"] for r in rows):
        results = [r for r in rows if r["case"] == case]
        variants = cases[case] = {}
        target = "ranked" if case.startswith("spec") else "inverse"
        def series(name, field):
            return [float(r[field]) for r in results if r["variant"] == name]
        for name in dict.fromkeys(r["variant"] for r in results):
            times = series(name, "ns")
            item = variants[name] = {"ns": median(times), "words": median(series(name, "words"))}
            if not name.startswith("build_") and name != target:
                ratios = [a / b for a, b in zip(times, series(target, "ns"))]
                item["speedup_to_" + target] = median(ratios)
                boot = sorted(median(rng.choices(ratios, k=len(ratios))) for _ in range(5000))
                item["paired_95"] = [boot[125], boot[4874]]
            print(f"{case:18} {name:16} {item['ns']:8.2f} ns  {item['words']:.3f} words")
    data = {"platform": platform.platform(), "compiler": subprocess.check_output(
        ["clang", "--version"], text=True).splitlines()[0],
        "target": "experimental ARM64 translation" if platform.machine() in ("aarch64", "arm64")
                  else "native x86-64", "plan": "fast", "rounds": len({r["round"] for r in rows}),
        "assembly_sha256": hashlib.sha256((BUILD / "kuno-rewrites.S").read_bytes()).hexdigest(),
        "cases": cases}
    out.with_suffix(".json").write_text(json.dumps(data, indent=2) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="skip timing")
    parser.add_argument("--rounds", type=int, default=24)
    parser.add_argument("--output", type=Path, default=WORK / "rounds.csv")
    args = parser.parse_args()
    if args.rounds < 1:
        parser.error("--rounds must be positive")
    build()
    cpu = Native(WORK / "check.so", HEADER)
    speculative(cpu)
    weighted(cpu)
    print(f"Passed {cpu.calls} native calls against independent oracles")
    out = WORK / "smoke.csv" if args.check else args.output
    rounds = 1 if args.check else args.rounds
    out.parent.mkdir(exist_ok=True, parents=True)
    with out.open("w") as stream:
        subprocess.run([WORK / "measure", str(rounds)], check=True, stdout=stream)
    with out.open() as stream:
        rows = list(csv.DictReader(stream))
    validate(rows, rounds)
    if not args.check:
        report(rows, out)
        print(f"Saved {out}")


if __name__ == "__main__":
    main()
