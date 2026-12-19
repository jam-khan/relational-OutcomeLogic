#!/usr/bin/env python3
"""Replay the assembly probes on every variant in a completed schedule search."""

import argparse
from pathlib import Path
import subprocess

from assembly import CONTRACTS, PREFIXES, counts, parse_disassembly, save_csv
from run import text_sizes
from x64_paths import Tracer, probes, vectors


def trace(directory):
    obj = directory / "candidates.o"
    prefix = PREFIXES["kuno"]
    sizes = dict(text_sizes(obj))
    text = subprocess.check_output(["objdump", "-d", "--no-show-raw-insn", obj], text=True)
    bodies = parse_disassembly(text, sizes)
    templates = {}
    for entry, _, case in vectors(CONTRACTS):
        templates.setdefault(entry, case)
    tracer = Tracer(obj, prefix)
    seen, rows = set(), []
    for entry, label, case in probes(templates):
        for symbol, body in bodies.items():
            name, sep, plan = symbol.partition("__")
            if not sep or name != prefix + entry:
                continue
            path, mem, _ = tracer.trace(symbol[len(prefix):], case)
            executed = counts(body[pc] for pc in path)

            def events(region):
                return mem[region + "_read"] + mem[region + "_write"]

            frame = sum(map(events, ("scalar", "descriptor", "spill", "output")))
            rows.append(dict(entry=entry, case=label, plan=plan, bytes=sizes[symbol], **executed,
                             frame=frame, scalar=events("scalar"),
                             scalar_overwritten=mem["scalar_overwritten"],
                             descriptor=events("descriptor"), array=events("array"), tape=events("tape")))
            seen.add(symbol)
    if not rows or seen != set(sizes):
        raise ValueError(f"unmatched candidate symbols: {set(sizes) - seen}")
    save_csv(directory / "probe-plans.csv", rows)
    print(f"Checked {len(rows)} x86-64 probes across {len(seen)} variants")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="search output containing candidates.o")
    trace(parser.parse_args().directory)
