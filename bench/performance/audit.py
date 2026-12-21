#!/usr/bin/env python3
"""Recompute the application comparisons and check coverage of generated sampler entries."""

import argparse
from collections import Counter, defaultdict
import csv
import io
from pathlib import Path
import re
from statistics import median
import subprocess
import sys

from paths import HERE, RESULTS, ROOT

GUIDE = ROOT / "docs/evaluation/audit.md"


def archived(script, study):
    directory = RESULTS / (study+"-m4")
    content = subprocess.check_output([sys.executable, HERE/(script+".py"), "--report", directory])
    if content != (directory/"summary.csv").read_bytes():
        raise ValueError(f"{study} summary disagrees with raw trials")
    return csv.DictReader(io.StringIO(content.decode()))


def comparisons():
    # Each tuple uses the same unit within its workload. No averaging of
    # absolute times across sizes, stages, tasks or applications.
    groups = defaultdict(list)
    for r in archived("database", "database"):
        group = "DuckDB, k = 10" if int(r["k"]) == 10 else "DuckDB, k ≥ 100"
        groups[group].append((r["duckdb_ms"], r["cpp_ms"], r["kuno_ms"]))
    excluded = Counter()
    for r in archived("graph", "graph"):
        if r["comparison"] != "complete":
            excluded[r["comparison"]] += 1
            continue
        group = {"train10": "PyG, ten epochs", "loss": "PyG, loss and backward",
                 "sample": "PyG, synthetic" if r["graph"].startswith("synth-") else "PyG, real graphs"}
        groups[group[r["task"]]].append((r[r["best_pyg"]+"_ms"], r["cpp_ms"], r["kuno_ms"]))
    if excluded != {"short": 2, "prefix": 4}:
        raise ValueError(f"Review excluded PyG comparisons: {excluded}")
    for r in archived("distributed", "distributed"):
        group = "Distributed, sampler" if r["task"] == "sampler" else "Distributed, full loader"
        groups[group].append((r["stock_ms"], r["cpp_shared_ms"], r["kuno_shared_ms"]))
    for r in archived("tokens", "llama"):
        group = "llama.cpp, sampler" if r["stage"] == "sample" else "llama.cpp, decode"
        groups[group].append((r["llama_us"], r["cpp_us"], r["kuno_us"]))
    yield "| Workload | Cases | Stock / Kuno | Stock / C++ | C++ / Kuno | Kuno faster than C++ |"
    yield "|---|---:|---:|---:|---:|---:|"
    for name, cases in groups.items():
        rows = [tuple(map(float, row)) for row in cases]
        ratios = [median(row[i]/row[j] for row in rows) for i, j in ((0, 2), (0, 1), (1, 2))]
        values = " | ".join(f"{r:.4f}×" for r in ratios)
        wins = sum(kuno < cpp for _, cpp, kuno in rows)
        yield f"| {name} | {len(rows)} | {values} | {wins}/{len(rows)} |"


def check_catalog(path, guide):
    rows = guide.split("<!-- entries -->")[1].split("<!-- /entries -->")[0].splitlines()
    recorded = Counter()
    for line in rows:
        if line.startswith("| `"):
            recorded.update(re.findall(r"`([a-z0-9_]+)`", line.split("|")[1]))
    expected = Counter(path.read_text().splitlines())
    if not expected or expected != recorded or max(expected.values()) != 1:
        raise ValueError(f"Sampler audit mismatch. Missing {expected-recorded}, extra {recorded-expected}")
    print(f"Audited all {len(expected)} generated entries and replayed four application archives")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", type=Path, metavar="CATALOG")
    args = parser.parse_args()
    table = "\n".join(comparisons())
    if args.check:
        guide = GUIDE.read_text()
        if table not in guide:
            raise ValueError(f"Stale application table in {GUIDE}. Expected\n{table}")
        check_catalog(args.check, guide)
    else:
        print(table)
