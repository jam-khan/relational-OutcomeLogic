#!/usr/bin/env python3
"""Measure kernel rechecking after the Lean proof comparisons have passed the audit."""

import argparse
import csv
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
from statistics import quantiles
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
METHODS = ("Direct", "Relational", "Equational")
CASES = ("shuffle", "subset", "weighted", "ranked")
HELPERS = (("uniformImage", "marginal"), ("continueDraw",),
           ("Rewrite.sound", "Rewrite.erase", "Rewrite.bind"))
PROOF_COUNT = {"tickets": 47, "reservoir": 13}
RESERVOIR_GROUPS = {
    "Direct.cases": ("Direct.correct",),
    "Relational.cases": ("Relational.derivation", "Relational.correct"),
    "Relational.combined": ("Relational.derivation", "Relational.correct", "Relational.while_lifted"),
    "shared.steps": ("seed_support", "guard", "grow", "split"),
    "shared.exits": ("progress", "visible", "total"),
    "shared.negative": ("Counterexample.marginals", "Counterexample.joint"),
}


def inputs():
    files = [ROOT / f for f in ("lakefile.toml", "lake-manifest.json", "lean-toolchain", "Kuno.lean",
                                "bench/proofs/ProofStudy.lean", "bench/proofs/CheckProofs.lean", "bench/proofs/run.py")]
    for directory in ("Kuno", "bench/proofs/ProofStudy"):
        files.extend((ROOT / directory).rglob("*.lean"))
    digest = sha256()
    for path in sorted(files):
        digest.update(path.relative_to(ROOT).as_posix().encode() + b"\0" + path.read_bytes() + b"\0")
    return digest.hexdigest()


def measure(study, rounds):
    subprocess.run(["lake", "build", "ProofStudy"], cwd=ROOT, check=True)
    env = dict(os.environ, KUNO_PROOF_ROUNDS=str(rounds),
               KUNO_RESERVOIR="1" if study == "reservoir" else "0")
    run = subprocess.run(["lake", "env", "lean", "-j1", "bench/proofs/CheckProofs.lean"], cwd=ROOT,
                         env=env, text=True, stdout=subprocess.PIPE)
    if run.returncode:
        sys.exit(run.stdout or "Lean audit failed")
    proofs = {}
    for line in run.stdout.splitlines():
        if not line.startswith(("proof,", "time,")):
            print(line)
            continue
        kind, name, x, y = line.split(",")
        if kind == "proof":
            if name in proofs:
                raise ValueError(f"duplicate declaration {name}")
            proofs[name] = dict(lines=int(x), nodes=int(y), ns=[])
        else:
            samples = proofs[name]["ns"]
            if int(x) != len(samples) + 1:
                raise ValueError(f"wrong round for {name}")
            samples.append(int(y))
    return dict(study=study, rounds=rounds, lean=subprocess.check_output(
        ["lake", "env", "lean", "--version"], cwd=ROOT, text=True).strip(),
        system=platform.system(), arch=platform.machine(), source_sha256=inputs(), proofs=proofs)


def summary(run):
    proofs = run["proofs"]
    study = run.get("study", "tickets")
    if len(proofs) != PROOF_COUNT[study] or run["rounds"] < 1:
        raise ValueError("expected one timing series per audited declaration")
    for name, row in proofs.items():
        if len(row["ns"]) != run["rounds"] or min(row["lines"], row["nodes"], *row["ns"]) <= 0:
            raise ValueError(f"incomplete measurements for {name}")

    def aggregate(names):
        rows = [proofs[n] for n in names]
        samples = [sum(ns) / 1e6 for ns in zip(*(r["ns"] for r in rows))]
        lo, mid, hi = quantiles(samples, method="inclusive") if len(samples) > 1 else samples * 3
        return (sum(r["lines"] for r in rows), sum(r["nodes"] for r in rows),
                round(mid, 6), round(lo, 6), round(hi, 6))

    yield ("declaration_or_group", "lines", "nodes", "median_ms", "p25_ms", "p75_ms")
    for name in proofs:
        yield (name, *aggregate([name]))
    if study == "reservoir":
        for label, names in RESERVOIR_GROUPS.items():
            yield (label, *aggregate(["Kuno.Study.Reservoir." + n for n in names]))
        return
    for method, helpers in zip(METHODS, HELPERS):
        prefix = f"Kuno.Study.{method}."
        for group, items in (("cases", CASES), ("helpers", helpers), ("combined", CASES + helpers)):
            yield (f"{method}.{group}", *aggregate([prefix + item for item in items]))
    shared = [n for n in proofs if not n.startswith("Kuno.Study.")]
    yield ("shared.selected", *aggregate(shared))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true", help="audit and check one replay per proof")
    mode.add_argument("--output", type=Path, help="directory for raw rounds and summary")
    mode.add_argument("--report", type=Path, help="verify and summarize a recorded directory")
    parser.add_argument("--reservoir", action="store_true", help="measure the stateful loop proofs")
    args = parser.parse_args()
    study = "reservoir" if args.reservoir else "tickets"
    if args.report:
        run = json.loads((args.report / "run.json").read_text())
        if args.reservoir and run.get("study") != "reservoir":
            parser.error("--reservoir requires a reservoir study report")
    else:
        # Three complete rotations for the smaller stateful comparison.
        rounds = PROOF_COUNT[study] * (3 if args.reservoir else 1)
        run = measure(study, 1 if args.check else rounds)
    rows = list(summary(run))
    if args.check:
        print(f"Checked {len(run['proofs'])} kernel replays")
        return
    if args.output:
        args.output.mkdir(parents=True, exist_ok=True)
        (args.output / "run.json").write_text(json.dumps(run, separators=(",", ":")) + "\n")
        with (args.output / "summary.csv").open("w", newline="") as out:
            csv.writer(out, lineterminator="\n").writerows(rows)
    if args.report:
        with (args.report / "summary.csv").open(newline="") as src:
            if list(csv.reader(src)) != [list(map(str, r)) for r in rows]:
                sys.exit("summary differs from recorded proof checks")
        if inputs() != run["source_sha256"]:
            print("Recorded sources differ from this checkout", file=sys.stderr)
    print(f"{run['rounds']} rounds on {run['system']} {run['arch']}, {run['lean']}")
    csv.writer(sys.stdout, lineterminator="\n").writerows(rows)


if __name__ == "__main__":
    main()
