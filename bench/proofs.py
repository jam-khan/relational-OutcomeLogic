#!/usr/bin/env python3
"""Measure kernel rechecking after all three Lean proofs have passed the audit."""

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

ROOT = Path(__file__).resolve().parents[1]
METHODS = ("Direct", "Relational", "Equational")
CASES = ("shuffle", "subset", "weighted", "ranked")
HELPERS = (("uniformImage", "marginal"), ("continueDraw",),
           ("Rewrite.sound", "Rewrite.erase", "Rewrite.bind"))
PROOF_COUNT = 47


def inputs():
    files = [ROOT / f for f in ("lakefile.toml", "lake-manifest.json", "lean-toolchain",
                                "bench/ProofStudy.lean", "bench/CheckProofs.lean", "bench/proofs.py")]
    for directory in ("Kuno", "RelationalOutcomeLogic", "bench/ProofStudy"):
        files.extend((ROOT / directory).rglob("*.lean"))
    digest = sha256()
    for path in sorted(files):
        digest.update(path.relative_to(ROOT).as_posix().encode() + b"\0" + path.read_bytes() + b"\0")
    return digest.hexdigest()


def measure(rounds):
    subprocess.run(["lake", "build", "ProofStudy"], cwd=ROOT, check=True)
    env = dict(os.environ, KUNO_PROOF_ROUNDS=str(rounds))
    run = subprocess.run(["lake", "env", "lean", "-j1", "bench/CheckProofs.lean"], cwd=ROOT,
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
    return dict(rounds=rounds, lean=subprocess.check_output(
        ["lake", "env", "lean", "--version"], cwd=ROOT, text=True).strip(),
        system=platform.system(), arch=platform.machine(), source_sha256=inputs(), proofs=proofs)


def summary(run):
    proofs = run["proofs"]
    if len(proofs) != PROOF_COUNT or run["rounds"] < 1:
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
    args = parser.parse_args()
    if args.report:
        run = json.loads((args.report / "run.json").read_text())
    else:
        run = measure(1 if args.check else PROOF_COUNT)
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
