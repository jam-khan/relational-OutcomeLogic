#!/usr/bin/env python3
"""Example scheduling policies. Their only interface to Kuno is a JSON trace."""

import argparse
import json
from pathlib import Path
import subprocess
from typing import NamedTuple

from paths import ROOT
from policies.registers import adaptive, examples, operand_policies, register_policies, transfer_policies, write_back
from policies.lowering import allocation_policies, instruction_policies, loop_policies, sampler_policies

GATE = ["lake", "env", "lean", "--run", "tests/CompilerGate.lean"]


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


class Pool(NamedTuple):
    """One cumulative search level and its persistent experiment identifiers."""
    name: str
    archive: str
    flag: str
    prefix: str


POOLS = (
    Pool("base", "phase9", "", ""),
    Pool("adaptive", "phase97", "--expanded", "sched_p97_"),
    Pool("write-back", "phase98", "--phase98", "sched_p98_"),
    Pool("operands", "phase910a", "--phase910", "sched_p910_"),
    Pool("registers", "phase910b", "--phase910b", "sched_p910b_"),
    Pool("scratch", "phase910bc", "--phase910c", "sched_p910c_"),
    Pool("loops", "phase911", "--phase911", "sched_p911_"),
    Pool("instructions", "phase912", "--phase912", "sched_p912_"),
    Pool("allocation", "phase913", "--phase913", "sched_p913_"),
    Pool("samplers", "phase914", "--phase914", "sched_p914_"),
)
LEVELS = tuple(pool.name for pool in POOLS)


def recipes(level):
    """Build the requested prefix of the search space."""
    result = list(examples())
    if level == "base":
        return result
    trees = inspect("all")
    previous = list(adaptive(trees))
    result.extend(previous)
    enabled = LEVELS[:LEVELS.index(level) + 1]
    if "write-back" in enabled:
        result.extend(write_back(trees, previous))
    if "operands" in enabled:
        result.extend(operand_policies())
    if "registers" in enabled:
        result.extend(register_policies(trees, "scratch" in enabled))
    if "loops" in enabled:
        result.extend(loop_policies(trees))
    if "instructions" in enabled:
        result.extend(instruction_policies(trees, result))
    if "allocation" in enabled:
        result.extend(allocation_policies(trees, result))
    if "samplers" in enabled:
        result.extend(sampler_policies(result))
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inspect", metavar="ENTRY", help="inspect one entry instead of making recipes")
    parser.add_argument("--through", choices=LEVELS, action="append", dest="levels",
                        help="include all policies through this level (default: base)")
    for pool in POOLS[1:]:
        parser.add_argument(pool.flag, dest="levels", action="append_const",
                            const=pool.name, help=argparse.SUPPRESS)
    parser.add_argument("--transfer", action="store_true", help="paired policies on ten new workloads")
    args = parser.parse_args()
    if args.inspect:
        result = inspect(args.inspect)
    elif args.transfer:
        result = list(transfer_policies(inspect("transfer")))
    else:
        result = recipes(max(args.levels or ["base"], key=LEVELS.index))
    print(json.dumps(result, indent=2))
