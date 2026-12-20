#!/usr/bin/env python3
"""Compare any two matched variants without discarding rounds or slow paths."""

import argparse
import csv
import gzip
import json
from math import ceil, comb
from pathlib import Path
from statistics import geometric_mean, median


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


def schedule_ablation(run, scores, choices, elapsed):
    """Hold the starting schedule and scratch contract fixed on every entry.
    Code-equivalent proposals reuse the measurements of their representative."""
    from optimize import names

    if run.get("transfer"):
        phase = None
    else:
        phase = "p914" if run["control"] == "phase913" else "p913"

    def resolve(entry, step):
        name = f"sched_{phase}_{step}_scratch" if phase else f"sched_{step}_scratch"
        return run["duplicates"].get(names(entry, name), name)

    n = run["rounds_per_split"]
    if phase is None:
        pairs = [(f"p913_r{i}", f"p914_r{i}") for i in (0, 2, 4, 6)]
    elif phase == "p914":
        pairs = [("base", "ranges"), ("ranges", "samples"), ("samples", "paired"),
                 ("paired", "safe"), ("base", "draw"), ("safe", "all"), ("base", "all")]
    else:
        pairs = [("base", "coalesce"), ("coalesce", "split"), ("split", "trim"),
                 ("base", "pressure"), ("base", "pipeline"), ("base", "both"),
                 ("global", "all"), ("base", "all")]
    if any(resolve(e, pairs[0][0]) not in rows for e, rows in scores.items()):
        return  # Custom subsets need not contain the ablation suite.
    print("\nfixed scratch schedules       changed    speedup     bytes delta")
    for before, after in pairs:
        changed = delta = 0
        ratios = []
        for entry, rows in scores.items():
            a, b = resolve(entry, before), resolve(entry, after)
            if a not in rows or b not in rows:
                break
            changed += a != b
            delta += rows[b]["bytes"] - rows[a]["bytes"]
            ratios.append(geometric_mean(
                median(elapsed[entry, w, a, i] / elapsed[entry, w, b, i] for i in range(n, 2*n))
                for w in choices[entry]["workloads"]))
        else:
            label = f"{before} -> {after}"
            print(f"{label:27} {changed:5}/{len(scores):<3} {geometric_mean(ratios):9.4f} {delta:+15}")


def schedule_report(path, ablation_entry=None):
    """Report only hold-out pairs from a saved comparison. Keep entry weights equal."""
    def read(name):
        return json.loads((path / (name + ".json")).read_text())

    run, choices, scores = read("run"), read("comparison"), read("scores")
    # Refit with the original exit contract on the same training split.
    # Identify scratch recipes by their semantics, independently of names.
    full, full_control = {}, {}
    if run.get("scratch") and (path / "schedules.json").is_file():
        from optimize import choose, excluded
        private = {(r["entry"], "sched_" + r["name"])
                   for r in read("schedules") if r.get("scratch")}
        for entry, rows in scores.items():
            public = {p: v for p, v in rows.items() if (entry, p) not in private}
            full[entry] = choose(public)
            # Phase 9.10bc is the first control pool that also allows scratch.
            # Refit both sides of the comparison under the full-frame contract.
            if run.get("control") in ("phase910bc", "phase911", "phase912", "phase913"):
                previous = {p: v for p, v in rows.items() if not p.startswith(excluded(run["control"]))}
                if choose(previous) != choices[entry]["control"]:
                    raise ValueError(f"control selection disagrees for {entry}")
                full_control[entry] = choose({p: v for p, v in previous.items() if p in public})
    n = run["rounds_per_split"]
    elapsed, observations = {}, {}
    with gzip.open(path / "rounds.csv.gz", "rt") as file:
        for r in csv.DictReader(file):
            key = r["entry"], r["workload"], r["plan"], int(r["round"])
            if key in elapsed:
                raise ValueError(f"duplicate result {key}")
            group = r["entry"], r["workload"], int(r["round"])
            result = r["calls"], r["words"], r["checksum"]
            if observations.setdefault(group, result) != result:
                raise ValueError(f"unmatched calls, tape consumption or output for {key}")
            elapsed[key] = int(r["elapsed_ns"])
    ablations = run.get("control") in ("phase912", "phase913") and run.get("scratch")
    print(f'{run["timing"]}, {n} held-out rounds, control {run.get("control", "fixed")}')
    if ablation_entry is not None:
        if not ablations or ablation_entry not in scores:
            raise SystemExit(f"No schedule ablation for {ablation_entry}")
        print(ablation_entry)
        return schedule_ablation(run, {ablation_entry: scores[ablation_entry]}, choices, elapsed)
    print("entry           control/pick  baseline/pick  pick/clang  selected bytes")
    totals, size, stages = [], 0, []
    for entry, result in choices.items():
        pick = result["selected"]

        def ratio(a, b):
            return geometric_mean(median(elapsed[entry, w, a, i] / elapsed[entry, w, b, i]
                                         for i in range(n, 2*n)) for w in result["workloads"])

        row = (ratio(result["control"], pick), ratio("baseline", pick), ratio(pick, "clang"))
        if abs(row[0] - result["speedup"]) > 1e-10:
            raise ValueError(f"paired ratios disagree for {entry}")
        count = scores[entry][pick]["bytes"]
        size += count
        totals.append(row)
        print(f"{entry:15} {row[0]:12.3f} {row[1]:14.3f} {row[2]:11.3f} {count:15}")
        if full:
            p = full[entry]
            old = full_control.get(entry, result["control"])
            stages.append((ratio(old, p), ratio(p, pick),
                           ratio(p, "clang"), scores[entry][p]["bytes"]))
    a, b, c = map(geometric_mean, zip(*totals))
    print(f"{'geomean':15} {a:12.3f} {b:14.3f} {c:11.3f} {size:15} total")
    if stages:
        label = "oldFull/full" if full_control else "control/full"
        print(f"\nentry           {label}      full/pick  full/clang      full bytes")
        for entry, (a, b, c, count) in zip(choices, stages):
            print(f"{entry:15} {a:12.3f} {b:14.3f} {c:11.3f} {count:15}")
        x, y, z, sizes = zip(*stages)
        a, b, c = map(geometric_mean, (x, y, z))
        print(f"{'geomean':15} {a:12.3f} {b:14.3f} {c:11.3f} {sum(sizes):15} total")
    if ablations:
        schedule_ablation(run, scores, choices, elapsed)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", nargs="?", type=Path,
                        default=Path(__file__).resolve().parents[1] / ".lake/build/bench")
    parser.add_argument("--ablation-entry", help="show fixed-schedule comparisons for one entry")
    parser.add_argument("--base", default="kuno")
    parser.add_argument("--other", default="tuned")
    parser.add_argument("--cost", type=int, choices=[0, 1, 8])
    args = parser.parse_args()
    if (args.directory / "comparison.json").is_file():
        if args.base != "kuno" or args.other != "tuned" or args.cost is not None:
            parser.error("schedule comparisons take their choices from comparison.json")
        return schedule_report(args.directory, args.ablation_entry)
    if args.ablation_entry is not None:
        parser.error("--ablation-entry requires a saved schedule comparison")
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
