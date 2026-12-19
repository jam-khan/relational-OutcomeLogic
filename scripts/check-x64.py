#!/usr/bin/env python3
"""Optional execution of Clang's x86-64 bytes, using the Lean gate's input vectors."""

import argparse
from collections import defaultdict
import json
import subprocess
from pathlib import Path

from x64_replay import machine, read_object, run

BUILD = Path(__file__).resolve().parents[1] / ".lake/build"


def assemble():
    src = BUILD / "kuno-compiled-x64.S"
    obj = BUILD / "kuno-test-x64.o"
    subprocess.run(["clang", "-target", "x86_64-unknown-linux-gnu", "-DKUNO_TEST", "-DKUNO_TUNED",
                    "-c", str(src), "-o", str(obj)], check=True)
    return obj


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--object", type=Path, help="replay an emitted selection or candidate object")
    parser.add_argument("--cases", type=Path, default=BUILD / "kuno-compiled.jsonl",
                        help="Lean-generated test vectors for the object")
    args = parser.parse_args()
    code, symbols = read_object(args.object or assemble(), "kuno_gen_")
    groups = defaultdict(list)
    for symbol in symbols:
        groups[symbol.partition("__")[0]].append(symbol)
    cpu = machine(code)
    initial = cpu.context_save()
    cases = args.cases.read_text().splitlines()
    tested = set()
    calls = 0
    for line in cases:
        case = json.loads(line)
        if not args.object and case["name"] not in groups:
            raise ValueError(f"missing procedure {case['name']}")
        for symbol in groups.get(case["name"], []):
            cpu.context_restore(initial)
            try:
                run(cpu, symbols[symbol], case)
            except Exception as exc:
                raise RuntimeError(f"{symbol} on {line}") from exc
            tested.add(symbol)
            calls += 1
    if not calls or tested != set(symbols):
        raise ValueError("test coverage does not match the exported procedures")
    print(f"Emulated {calls} calls to {len(symbols)} x86-64 procedures ({len(code)} text bytes)")


if __name__ == "__main__":
    main()
