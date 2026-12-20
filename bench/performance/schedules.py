#!/usr/bin/env python3
"""Example scheduling policies. Their only interface to Kuno is a JSON trace."""

import argparse
import json
from pathlib import Path
import subprocess

from paths import ROOT
from policies import adaptive, examples, operand_policies, register_policies, transfer_policies, write_back
from lowering import allocation_policies, instruction_policies, loop_policies, sampler_policies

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


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inspect", metavar="ENTRY", help="inspect one entry instead of making recipes")
    parser.add_argument("--expanded", action="store_true", help="add dataflow-guided schedules")
    parser.add_argument("--phase98", action="store_true", help="include all earlier recipes and write-back policies")
    parser.add_argument("--phase910", action="store_true", help="include 9.8 plus paired operand policies")
    parser.add_argument("--phase910b", action="store_true", help="include allocations of up to six registers")
    parser.add_argument("--phase910c", action="store_true", help="also include private scratch-cell schedules")
    parser.add_argument("--phase911", action="store_true", help="include loop optimizations and controls")
    parser.add_argument("--phase912", action="store_true", help="include instruction selection and controls")
    parser.add_argument("--phase913", action="store_true", help="include live-range and scheduling policies")
    parser.add_argument("--phase914", action="store_true", help="include sampler ranges and fused draws")
    parser.add_argument("--transfer", action="store_true", help="paired policies on ten new workloads")
    args = parser.parse_args()
    allocate = args.phase913 or args.phase914
    select = args.phase912 or allocate
    loops = args.phase911 or select
    wide = args.phase910b or args.phase910c or loops
    if args.inspect:
        result = inspect(args.inspect)
    elif args.transfer:
        result = list(transfer_policies(inspect("transfer")))
    else:
        result = list(examples())
        if args.expanded or args.phase98 or args.phase910 or wide:
            trees = inspect("all")
            previous = list(adaptive(trees))
            result.extend(previous)
            if args.phase98 or args.phase910 or wide:
                result.extend(write_back(trees, previous))
            if args.phase910 or wide:
                result.extend(operand_policies())
            if wide:
                result.extend(register_policies(trees, args.phase910c or loops))
            if loops:
                result.extend(loop_policies(trees))
            if select:
                result.extend(instruction_policies(trees, result))
            if allocate:
                result.extend(allocation_policies(trees, result))
            if args.phase914:
                result.extend(sampler_policies(result))
    print(json.dumps(result, indent=2))
