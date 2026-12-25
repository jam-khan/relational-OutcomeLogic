#!/usr/bin/env python3
"""Replay the assembly probes on every variant in a completed schedule search."""

import argparse
from pathlib import Path
import subprocess

from assembly import CONTRACTS, TRANSFER, PREFIXES, counts, parse_disassembly, save_csv
from run import text_sizes
from stress import RADIX, draw
from analysis.x64_paths import Tracer, probes, transfer_probes, vectors


def trace(directory, all_inputs=False, shuffle_resumes=False, transfer=False):
    obj = directory / "candidates.o"
    prefix = PREFIXES["kuno"]
    sizes = dict(text_sizes(obj))
    text = subprocess.check_output(["objdump", "-d", "--no-show-raw-insn", obj], text=True)
    bodies = parse_disassembly(text, sizes)
    templates = {}
    corpus = list(vectors(TRANSFER, "kuno-transfer.jsonl") if transfer else vectors(CONTRACTS))
    for entry, _, case in corpus:
        templates.setdefault(entry, case)
    tracer = Tracer(obj, prefix)
    if all_inputs:
        replay(directory / "vector-plans.csv.gz", corpus, tracer, prefix, bodies, sizes)
    cases = transfer_probes(TRANSFER) if transfer else probes(templates)
    replay(directory / "probe-plans.csv", cases, tracer, prefix, bodies, sizes)
    if shuffle_resumes:
        check_resumes(templates, tracer, prefix, sizes)


def check_resumes(templates, tracer, prefix, sizes):
    """Check all short tails against an independent rank/divmod shuffle.
    A rejected attempt can exhaust the tape before either swap takes place."""
    variants = [s[len(prefix):] for s in sizes if s.startswith(
        (prefix + "gcc_shuffle__", prefix + "mul_shuffle__"))]
    if not variants:
        raise ValueError("no shuffle schedules to test")
    words = [x for i in range(1, 6) for x in (0, i * 0x9e3779b97f4a7c15 % RADIX)]
    calls = requests = 0
    for n in range(10):
        for start in range(n + 2):
            for cut in range(len(words) + 1):
                tape, ids = words[:cut], list(range(n))
                i, used = start, 0
                while i < n:
                    pair = (n - i) % 2 == 0
                    rank, count = draw((i+1)*(i+2) if pair else i+1, tape[used:])
                    used += count
                    if rank is None:
                        break
                    for j in (divmod(rank, i+2) if pair else [rank]):
                        ids[i], ids[j] = ids[j], ids[i]
                        i += 1
                for variant in variants:
                    base = templates[variant.partition("__")[0]]
                    frame = base["frame"].copy()
                    frame[0], frame[base["slots"]] = start, n
                    case = dict(base, frame=frame, buffers=[list(range(n))], after=[ids],
                                tape=tape, status=6 if i < n else 5, cursor=used,
                                fields=[i] if i < n else [])
                    try:
                        tracer.trace(variant, case)
                    except Exception as exc:
                        raise ValueError(f"{variant} {n=} {start=} {cut=}: {exc}") from exc
                    calls += 1
                    requests += i < n
    print(f"Checked {calls} shuffle calls across {len(variants)} variants, {requests} requests")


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
    parser.add_argument("--shuffle-resumes", action="store_true", help="check short tails and retries")
    parser.add_argument("--transfer", action="store_true", help="use the ten transfer workloads")
    args = parser.parse_args()
    if args.shuffle_resumes and args.transfer:
        parser.error("shuffle resumes require the original suite")
    trace(args.directory, args.all_inputs, args.shuffle_resumes, args.transfer)
