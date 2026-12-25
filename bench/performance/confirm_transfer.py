#!/usr/bin/env python3
"""Replay the two frozen choices on new tapes, with a vectorization diagnostic."""

import argparse
import csv
import gzip
import json
from pathlib import Path
import platform
from statistics import geometric_mean, median
import subprocess

from optimize import TRANSFER, names
from run import CC, replay
from paths import BUILD, HERE


def confirm(path, run, picks, seed, rounds):
    if not run.get("transfer") or run["control"] != "phase913" or set(picks) != set(TRANSFER):
        raise ValueError("use a complete transfer run with the phase913 control")
    if seed < run["seed_start"] + 2 * run["rounds_per_split"] or seed + rounds >= 2**64:
        raise ValueError("use fresh seeds after the original search")
    if not 2 <= rounds <= 2000:
        raise ValueError("expected 2 to 2000 rounds")
    out = path / "confirm"
    out.mkdir(exist_ok=True)
    obj = ("candidates-arm64.o" if platform.machine() in ("arm64", "aarch64") else "candidates.o")
    flags = ["-fno-vectorize", "-fno-slp-vectorize"]
    aliases = [f"-Dc_{entry}=novec_{entry}" for entry in TRANSFER]
    subprocess.run([*CC, "-fPIC", *flags, *aliases, "-c", HERE / "references/transfer.c",
                    "-o", out / "novec.o"], check=True)
    objects = [path / obj, path / "kernels.o", out / "novec.o"]
    lines, groups, checks = [], [], {}
    for entry, choice in picks.items():
        variants = {p: names(entry, p) for p in (choice["control"], choice["selected"])}
        variants.update(clang="c_" + entry, novec="novec_" + entry)
        checks["kuno_gen_" + entry] = list(variants.values())
        lines += [f"extern Call {symbol};" for symbol in variants.values()]
        lines.append(f"static const Variant v_{entry}[] = {{")
        lines += [f'VARIANT("{plan}", {symbol}, ORIGINAL, {entry.upper()}),'
                  for plan, symbol in variants.items()]
        lines.append("};")
        groups.append(f'{{"{entry}", {entry.upper()}, v_{entry}, {len(variants)}}},')
    (out / "candidates.h").write_text("\n".join(
        [*lines, "static const Group groups[] = {", *groups, "};", ""]))
    replay(checks, objects, out, BUILD / "kuno-transfer.jsonl")
    subprocess.run([*CC, "-I", out, "-DKUNO_SEARCH", "-DKUNO_TRANSFER", "-DKUNO_SCRATCH",
                    HERE / "runner/measure.c", *objects, "-o", out / "compare"], check=True)
    data = subprocess.check_output([out / "compare", str(rounds), str(seed)])
    (path / "confirmation.csv.gz").write_bytes(gzip.compress(data, mtime=0))
    info = dict(seed_start=seed, rounds=rounds, extra_c_flags=flags, timing=run["timing"])
    (path / "confirmation.json").write_text(json.dumps(info, indent=2) + "\n")


def report(path, picks):
    meta = json.loads((path / "confirmation.json").read_text())
    times, outcomes = {}, {}
    with gzip.open(path / "confirmation.csv.gz", "rt") as file:
        for row in csv.DictReader(file):
            group = row["entry"], row["workload"], int(row["round"])
            result = row["words"], row["checksum"], row["calls"]
            key = (*group, row["plan"])
            if key in times or outcomes.setdefault(group, result) != result:
                raise ValueError(f"mismatched or duplicate result for {key}")
            times[key] = int(row["elapsed_ns"])
    print(f'{meta["timing"]}, {meta["rounds"]} fresh rounds, frozen schedules')
    print("entry           old/pick    pick/clang   pick/novec   novec/clang")
    totals = []
    for entry, choice in picks.items():
        def ratio(a, b):
            return geometric_mean(median(times[entry, w, i, a] / times[entry, w, i, b]
                                         for i in range(meta["rounds"])) for w in choice["workloads"])

        p = choice["selected"]
        row = (ratio(choice["control"], p), ratio(p, "clang"), ratio(p, "novec"), ratio("novec", "clang"))
        totals.append(row)
        print(f"{entry:14} " + " ".join(f"{r:11.3f}" for r in row))
    print("geomean        " + " ".join(f"{geometric_mean(x):11.3f}" for x in zip(*totals)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--report", action="store_true", help="read saved results only")
    parser.add_argument("--seed", type=int, default=631000)
    parser.add_argument("--rounds", type=int, default=64)
    args = parser.parse_args()
    choices = json.loads((args.directory / "comparison.json").read_text())
    if not args.report:
        search = json.loads((args.directory / "run.json").read_text())
        confirm(args.directory, search, choices, args.seed, args.rounds)
    report(args.directory, choices)
