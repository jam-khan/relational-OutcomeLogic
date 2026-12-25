#!/usr/bin/env python3
"""Compare a selected Kuno ELF object to the matching Clang x86-64 kernels."""

import argparse
from collections import Counter
from importlib.metadata import version
import csv
import gzip
import io
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys

from optimize import CONTRACTS, TRANSFER
from run import CC, TARGET, text_sizes
from paths import BUILD, HERE, RESULTS, ROOT, digest

DEFAULT = RESULTS / "phase97-m4/selection.json"
CFLAGS = [*CC, *TARGET, "-march=x86-64", "-ffreestanding", "-fPIC"]
PREFIXES = {"kuno": "kuno_gen_", "clang": "c_"}


def save_json(path, value):
    path.write_text(json.dumps(value, indent=2) + "\n")


def save_csv(path, rows):
    stream = io.StringIO()
    writer = csv.DictWriter(stream, fieldnames=rows[0].keys(), lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
    data = stream.getvalue().encode()
    path.write_bytes(gzip.compress(data, mtime=0) if path.suffix == ".gz" else data)


def counts(instructions):
    ops = [inst.split()[0] for inst in instructions]
    return dict(instructions=len(ops),
                jcc=sum(op.startswith("j") and not op.startswith("jmp") for op in ops),
                cmov=sum(op.startswith("cmov") for op in ops),
                divides=sum(op.startswith(("div", "idiv")) for op in ops),
                multiplies=sum(op.startswith(("mul", "imul")) for op in ops))


def parse_disassembly(text, sizes):
    """Use ELF symbol extents to exclude inter-function alignment padding."""
    functions = {}
    symbol = None
    for line in text.splitlines():
        header = re.match(r"^\s*([0-9a-f]+) <([^>]+)>:$", line)
        if header:
            start, symbol = int(header[1], 16), header[2]
            if symbol in sizes:
                functions[symbol] = {}
            continue
        ins = re.match(r"^\s*([0-9a-f]+):\s+(.+)$", line)
        if symbol not in functions or not ins:
            continue
        pc = int(ins[1], 16)
        if pc >= start + sizes[symbol]:
            continue
        asm = " ".join(ins[2].split("#")[0].split())
        if not asm or "<unknown>" in asm or "(bad)" in asm or asm.startswith(".byte"):
            raise ValueError(f"unrecognized instruction at {line}")
        functions[symbol][pc] = asm
    if set(functions) != set(sizes) or not all(functions.values()):
        raise ValueError("incomplete disassembly")
    return functions


def disassemble(obj, tool, impl, out, entries):
    names = {PREFIXES[impl] + e: e for e in entries}
    sizes = dict(text_sizes(obj))
    if names.keys() - sizes.keys():
        raise ValueError(f"missing {impl} functions: {names.keys() - sizes.keys()}")
    flags = ["-d", "--no-show-raw-insn"]
    if "GNU" in subprocess.check_output([tool, "--version"], text=True):
        flags += ["-M", "att,suffix"]
    text = subprocess.check_output([tool, *flags, obj.name], cwd=obj.parent, text=True)
    (out / f"{impl}.dis").write_text(text)
    bodies = parse_disassembly(text, {k: sizes[k] for k in names})
    return {entry: (sizes[name], bodies[name]) for name, entry in names.items()}


def model(exe, cpu, instructions, optimistic):
    """Simulate one already-resolved path. Keep branches as instructions."""
    # The trace contains the actual next PC. Replace objdump's symbolic
    # jump operands with an assembly label since MCA ignores PC updates.
    lines = []
    for asm in instructions:
        op = asm.split()[0]
        if op.startswith("j"):
            asm = ("jmp" if op.startswith("jmp") else op) + " .Lend"
        elif re.search(r"\bnop[wlq]?\b", asm):
            asm = "nop"
        lines.append(asm)
    args = [exe, "-mtriple=x86_64-unknown-linux-gnu", "-mcpu=" + cpu, "-iterations=1",
            "-json", "-noalias=" + str(optimistic).lower()]
    result = subprocess.run(args, input="\n".join(lines + [".Lend:", ""]),
                            capture_output=True, text=True)
    if result.returncode or "not a recognized" in result.stderr:
        raise ValueError(f"LLVM-MCA failed for {cpu}: {result.stderr[:800]}")
    report = json.loads(result.stdout)
    region, = report["CodeRegions"]
    summary = region["SummaryView"]
    n = len(lines)
    if summary["Instructions"] != n or report["TargetInfo"]["CPUName"] != cpu:
        raise ValueError(f"LLVM-MCA changed the target or dropped instructions on {cpu}")
    # Some LLVM releases print unit indices as control characters on Zen.
    units = [re.sub(r"[\x00-\x1f]", lambda m: str(ord(m[0])), unit)
             for unit in report["TargetInfo"]["Resources"]]
    # LLVM-MCA stores the resource totals at the index after the last instruction.
    pressure = {units[r["ResourceIndex"]]: r["ResourceUsage"]
                for r in region["ResourcePressureView"]["ResourcePressureInfo"]
                if r["InstructionIndex"] == n}
    return dict(uops=summary["TotaluOps"], cycles=summary["TotalCycles"],
                block_throughput=summary["BlockRThroughput"],
                pressure=json.dumps(pressure, sort_keys=True, separators=(",", ":")))


def comparison(out, rows, samples, models, listings):
    # Include the counts and listings directly so the report works offline.
    data = dict(static=rows, probes=samples, listings=listings,
                models=[{k: v for k, v in r.items() if k != "pressure"} for r in models])
    payload = json.dumps(data, separators=(",", ":")).replace("<", "\\u003c")
    template = (HERE / "analysis/assembly.html").read_text()
    (out / "comparison.html").write_text(template.replace("<!--DATA-->", payload))


def trace_calls(objects, bodies, rows, out, mca, cpus, transfer):
    from analysis import x64_paths as xp

    machines = {k: xp.Tracer(path, PREFIXES[k]) for k, path in objects.items()}
    templates, corpus, samples, models = {}, [], [], []
    annotations = {}
    entries = TRANSFER if transfer else CONTRACTS
    vectors = xp.vectors(entries, "kuno-transfer.jsonl" if transfer else "kuno-compiled.jsonl")
    probes = xp.transfer_probes(entries) if transfer else xp.probes(templates)
    regions = (*xp.REGIONS, "constant") if transfer else xp.REGIONS
    for family, cases in [("gate", vectors), ("probe", probes)]:
        for entry, label, case in cases:
            if family == "gate":
                templates.setdefault(entry, case)
            for impl, machine in machines.items():
                code = bodies[impl][entry][1]
                try:
                    path, memory, accesses = machine.trace(entry, case)
                    executed = [code[pc] for pc in path]
                except Exception as exc:
                    raise ValueError(f"{impl}/{entry} {family} {label}: {exc}") from exc
                row = dict(entry=entry, case=label, impl=impl, status=case["status"],
                           words=case["cursor"], **counts(executed))
                for direction in ("read", "write"):
                    for name in regions:
                        key = name + "_" + direction
                        row[key] = memory[key]
                    row["frame_" + direction] = sum(memory[k + "_" + direction]
                                                    for k in ("scalar", "descriptor", "spill", "output"))
                row["scalar_overwritten"] = memory["scalar_overwritten"]
                if family == "gate":
                    corpus.append(row)
                    continue
                samples.append(row)
                hits = Counter(path)
                notes = {}
                for (pc, region, direction), count in accesses.items():
                    notes.setdefault(pc, []).append(f"{region} {direction} ×{count}")
                listing = [f"{pc:06x} {hits[pc]:5}  {inst:42} {' '.join(notes.get(pc, []))}".rstrip()
                           for pc, inst in code.items()]
                annotations[f"{entry}-{label}-{impl}"] = "\n".join(listing) + "\n"
                for cpu in cpus if mca else ():
                    for alias in (True, False):
                        metrics = model(mca, cpu, executed, alias)
                        models.append(dict(entry=entry, case=label, impl=impl, cpu=cpu,
                                           noalias=alias, **metrics))
        if set(templates) != set(entries):
            raise ValueError("missing Lean cases for one or more entries")
    if {r["entry"] for r in samples} != set(entries):
        raise ValueError("missing path probes")
    save_csv(out / "vectors.csv.gz", corpus)
    save_csv(out / "probes.csv", samples)
    if models:
        save_csv(out / "models.csv", models)
    folder = out / "annotated"
    folder.mkdir(exist_ok=True)
    for name, body in annotations.items():
        (folder / (name + ".txt")).write_text(body)
    comparison(out, rows, samples, models, annotations)
    print(f"Checked {len(corpus)//2} Lean inputs and {len(samples)//2} probes per implementation")
    if models:
        print(f"Modeled {len(models)} paths including both memory alias assumptions")
    return dict(gate_pairs=len(corpus)//2, probe_pairs=len(samples)//2, simulations=len(models),
                unicorn=version("unicorn"), pyelftools=version("pyelftools"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--selection", type=Path, help="rebuild these schedules (default phase97-m4)")
    source.add_argument("--object", type=Path, help="an already built Kuno object")
    parser.add_argument("--transfer", action="store_true", help="compare the ten transfer workloads")
    parser.add_argument("--output", type=Path, default=BUILD / "assembly")
    parser.add_argument("--trace", action="store_true", help="trace and check both objects in Unicorn")
    parser.add_argument("--scratch", action="store_true", help="accept scratch-mode recipes during replay")
    parser.add_argument("--mca", nargs="?", const="llvm-mca", metavar="EXE",
                        help="also model traced paths with LLVM-MCA")
    parser.add_argument("--cpus", nargs="+", default=["skylake", "znver3"])
    args = parser.parse_args()
    tool = shutil.which("llvm-objdump") or shutil.which("objdump")
    if not tool:
        parser.error("objdump is required")
    if args.mca and not shutil.which(args.mca):
        parser.error("supply the path to llvm-mca with --mca")
    args.cpus = list(dict.fromkeys(args.cpus))
    out = args.output.resolve()
    if not args.mca and ((out / "models.csv").exists() or
                         (not args.trace and (out / "probes.csv").exists())):
        parser.error("this folder has a more detailed report, use a fresh --output directory")
    out.mkdir(exist_ok=True, parents=True)
    entries = TRANSFER if args.transfer else CONTRACTS
    if args.transfer and not (args.selection or args.object):
        parser.error("--transfer needs a saved selection or an object")
    source_file = HERE / ("references/transfer.c" if args.transfer else "references/kernels.c")
    files = [source_file, Path(__file__)]
    files += ([BUILD / "kuno-transfer.h", HERE / "references/transfer.h"] if args.transfer else
              [BUILD / "kuno-ports.h", HERE / "references/kernels.h"])
    if not args.object:
        selection = (args.selection or DEFAULT).resolve()
        subprocess.run([sys.executable, HERE / "optimize.py", "--apply", selection,
                        *(["--scratch"] if args.scratch else []),
                        "--output", out / "replay"], check=True)
        args.object = out / "replay/selected.o"
        files += [selection, HERE / "optimize.py", BUILD / ("kuno-transfer-plans.jsonl" if args.transfer else "kuno-plans.jsonl")]
        if any(s.startswith("sched_") for s in json.loads(selection.read_text()).values()):
            files.append(selection.with_name("selected-schedules.json"))
    objects = {"kuno": args.object.resolve(), "clang": out / "clang.o"}
    if objects["kuno"] == objects["clang"]:
        parser.error("Kuno input would be overwritten by the Clang object")
    subprocess.run([*CFLAGS, "-c", source_file, "-o", objects["clang"]], check=True)
    bodies = {k: disassemble(obj, tool, k, out, entries) for k, obj in objects.items()}
    rows = []
    print("entry           Kuno/Clang bytes   Kuno/Clang instructions")
    for e in entries:
        for impl in PREFIXES:
            size, body = bodies[impl][e]
            rows.append(dict(entry=e, impl=impl, bytes=size, **counts(body.values())))
        a, b = rows[-2:]
        print(f'{e:15} {a["bytes"]:6}/{b["bytes"]:<10} {a["instructions"]:8}/{b["instructions"]}')
    save_csv(out / "static.csv", rows)
    manifest = dict(target=TARGET[1], march="x86-64",
                    c_flags=[".lake/build" if arg == str(BUILD) else arg for arg in CFLAGS[1:]],
                    compiler=subprocess.check_output(["clang", "--version"], text=True).splitlines()[0],
                    disassembler=subprocess.check_output([tool, "--version"], text=True).splitlines()[0],
                    object_sha256={k: digest(v) for k, v in objects.items()})
    if args.trace or args.mca:
        files += ([BUILD / "kuno-transfer.jsonl", BUILD / "kuno-transfer-probes.jsonl"]
                  if args.transfer else [BUILD / "kuno-compiled.jsonl"])
        files += [HERE / "analysis/x64_paths.py",
                  ROOT / "scripts/x64_replay.py", HERE / "stress.py", HERE / "analysis/assembly.html"]
        manifest.update(trace_calls(objects, bodies, rows, out, args.mca, args.cpus, args.transfer))
        if args.mca:
            lines = subprocess.check_output([args.mca, "--version"], text=True).splitlines()
            manifest["mca"] = next(s.strip() for s in lines if "version" in s.lower())
            manifest["iterations"] = 1
            manifest["noalias"] = [True, False]
            manifest["cpus"] = args.cpus
    manifest["sha256"] = {p.name: digest(p) for p in files}
    save_json(out / "manifest.json", manifest)
    print(f"Saved comparison in {out}")


if __name__ == "__main__":
    try:
        main()
    except (ImportError, OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
