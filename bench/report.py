#!/usr/bin/env python3
"""Compare any two matched variants without discarding rounds or slow paths."""

import argparse
import csv
import gzip
from math import ceil, comb
from pathlib import Path
from statistics import median


def interval(xs):
    # Central order statistics for a conservative 95% sign interval for the median.
    n = len(xs)
    tail, k = 0, 0
    while 40 * (tail + comb(n, k)) <= 2**n:
        tail += comb(n, k)
        k += 1
    if not k:
        return "n/a"
    values = sorted(xs)
    return f"{values[k-1]:.2f}–{values[-k]:.2f}"


def groups(path):
    results = {}
    with gzip.open(path / "rounds.csv.gz", "rt") as file:
        for r in csv.DictReader(file):
            cases = results.setdefault((r["workload"], int(r["cost"])), {})
            rounds = cases.setdefault(r["variant"], {})
            i = int(r["round"])
            if i in rounds:
                raise ValueError(f"duplicate result {r}")
            rounds[i] = {k: int(r[k]) for k in ("elapsed_ns", "words", "calls", "setup_ns", "builds")}
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", nargs="?", type=Path,
                        default=Path(__file__).resolve().parents[1] / ".lake/build/bench")
    parser.add_argument("--base", default="kuno")
    parser.add_argument("--other", default="tuned")
    parser.add_argument("--cost", type=int, choices=[0, 1, 8])
    args = parser.parse_args()
    print(f"{args.base} / {args.other}  (nanoseconds and 64-bit words per complete call)")
    print("workload          cost    base     other   ratio   95% interval     words    setup ns  payback")
    found = False
    for (name, cost), variants in groups(args.directory).items():
        if args.cost is not None and cost != args.cost:
            continue
        if args.base not in variants or args.other not in variants:
            continue
        found = True
        x, y = variants[args.base], variants[args.other]
        if x.keys() != y.keys() or any(x[r]["calls"] != y[r]["calls"] for r in x):
            raise ValueError(f"unmatched rounds at {name}")
        a, b = [[rows[r]["elapsed_ns"] / rows[r]["calls"] for r in x] for rows in (x, y)]
        words = [median(t["words"] / t["calls"] for t in rows.values()) for rows in (x, y)]
        ratios = [l / r for l, r in zip(a, b)]
        # Setup is incremental only for a comparison against the original input format.
        setup = 0
        if (args.base in ("kuno", "c") and args.other not in ("kuno", "c", "separate")
                and name.startswith(("weighted_", "spec_", "bound_"))):
            setup = median(t["setup_ns"] / t["builds"] for t in x.values() if t["builds"])
        saving = median(l - r for l, r in zip(a, b))
        payback = "-" if not setup else str(ceil(setup / saving)) if saving > 0 else "never"
        print(f"{name:17} {cost:2}  {median(a):8.2f} {median(b):8.2f}  {median(ratios):5.2f}  "
              f"{interval(ratios):>11} {words[0]:6.2f}/{words[1]:.2f}  {setup:8.1f}  {payback:>6}")
    if not found:
        raise SystemExit("No workloads have both requested variants.")


if __name__ == "__main__":
    main()
