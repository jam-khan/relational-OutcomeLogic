#!/usr/bin/env python3
"""Replay the assembly probes on every variant in a completed schedule search."""

import argparse
from pathlib import Path
import subprocess

from assembly import CONTRACTS, PREFIXES, counts, parse_disassembly, save_csv
from run import text_sizes
from x64_paths import Tracer, probes, vectors


def trace(directory, all_inputs=False):
    obj = directory / "candidates.o"
    prefix = PREFIXES["kuno"]
    sizes = dict(text_sizes(obj))
    text = subprocess.check_output(["objdump", "-d", "--no-show-raw-insn", obj], text=True)
    bodies = parse_disassembly(text, sizes)
    templates = {}
    corpus = list(vectors(CONTRACTS))
    for entry, _, case in corpus:
        templates.setdefault(entry, case)
    tracer = Tracer(obj, prefix)
    if all_inputs:
        replay(directory / "vector-plans.csv.gz", corpus, tracer, prefix, bodies, sizes)
    replay(directory / "probe-plans.csv", probes(templates), tracer, prefix, bodies, sizes)


def replay(output, inputs, tracer, prefix, bodies, sizes):
    seen, rows = set(), []
    for entry, label, case in inputs:
        for symbol, body in bodies.items():
            name, sep, plan = symbol.partition("__")
            if not sep or name != prefix + entry:
                continue
            try:
                path, mem, _ = tracer.trace(symbol[len(prefix):], case)
                executed = counts(body[pc] for pc in path)
            except Exception as exc:
                raise ValueError(f"{entry}/{plan} case {label}: {exc}") from exc

            def events(region):
                return mem[region + "_read"] + mem[region + "_write"]

            frame = sum(map(events, ("scalar", "descriptor", "spill", "output")))
            rows.append(dict(entry=entry, case=label, plan=plan, bytes=sizes[symbol], **executed,
                             frame=frame, scalar=events("scalar"), spill=events("spill"),
                             scalar_overwritten=mem["scalar_overwritten"],
                             descriptor=events("descriptor"), array=events("array"), tape=events("tape")))
            seen.add(symbol)
    if not rows or seen != set(sizes):
        raise ValueError(f"unmatched candidate symbols: {set(sizes) - seen}")
    save_csv(output, rows)
    print(f"Checked {len(rows)} x86-64 calls across {len(seen)} variants in {output.name}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="search output containing candidates.o")
    parser.add_argument("--all-inputs", action="store_true", help="also check every matching Lean vector")
    args = parser.parse_args()
    trace(args.directory, args.all_inputs)
