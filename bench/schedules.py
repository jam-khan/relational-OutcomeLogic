#!/usr/bin/env python3
"""Example scheduling policies. Their only interface to Kuno is a JSON trace."""

import argparse
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
GATE = ["lake", "env", "lean", "--run", "scripts/CompilerGate.lean"]


def query(flag, arg):
    result = subprocess.run([*GATE, flag, arg], cwd=ROOT, capture_output=True, text=True)
    if result.returncode:
        raise ValueError((result.stderr + result.stdout).strip())
    return json.loads(result.stdout)


def inspect(entry):
    """Enumerate source paths, query indices, data dependencies and exits."""
    return query("--inspect", entry)


def compile_recipes(path):
    """Only Lean-generated programs reach the assembler."""
    return query("--schedules", Path(path).resolve())


def search(entry):
    """Reuse the same policy with any kernel containing an upper-bound search."""
    find = [["find", "bs", "search"]]
    for pair in [("lo", "hi"), ("mid", "lo"), ("mid", "hi"), ("mid", "pivot")]:
        steps = find + [["promote", "bs", role] for role in pair]
        yield dict(entry=entry, name="_".join(pair), steps=steps)
    bounds = find + [["promote", "bs", "lo"], ["promote", "bs", "hi"]]
    for action in ["peel", "unroll"]:
        yield dict(entry=entry, name=action, steps=bounds + [[action, "bs"]])
    # Make the residual loop use a different branch policy from the peeled copy.
    yield dict(entry=entry, name="residual", steps=bounds + [
        ["peel", "bs"], ["lower", "bs", "direct"]])


def shuffle(entry, paired_loop):
    steps = [["find", "pairs", "loop", str(paired_loop)], ["promote", "pairs", "guard"]]
    for slot in (1, 2, 3, 4, 6):
        yield dict(entry=entry, name=f"index_{slot}", steps=steps + [["pin", str(slot)]])
    yield dict(entry=entry, name="unroll", steps=steps + [["unroll", "pairs"]])


def examples():
    # The second outer loop in mul_shuffle follows a scalar loop with a nested retry.
    for entry in ("weighted", "spec_cdf", "spec_reuse"):
        yield from search(entry)
    yield from shuffle("gcc_shuffle", 0)
    yield from shuffle("mul_shuffle", 2)
    for entry in ("gcc_bound", "cached_bound", "gcc_pair", "mul_pair", "inverse"):
        yield dict(entry=entry, name="retry", steps=[
            ["find", "retry", "loop"], ["promote", "retry", "guard"], ["pin", "0"]])
    yield dict(entry="speculative", name="scan", steps=[
        ["find", "scan", "loop"], ["promote", "scan", "guard"], ["pin", "2"]])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inspect", metavar="ENTRY", help="inspect one entry instead of making recipes")
    args = parser.parse_args()
    print(json.dumps(inspect(args.inspect) if args.inspect else list(examples()), indent=2))
