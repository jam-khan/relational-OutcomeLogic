#!/usr/bin/env python3
"""Build a native measurement image, replay Lean vectors, and collect paired rounds."""

import argparse
from collections import Counter
import csv
import gzip
import ctypes as ct
import json
from pathlib import Path
import platform
import re
import subprocess
import sys

from runner import arm64
from paths import BUILD, HERE, digest

OUT = BUILD / "bench"
CC = ["clang", "-O3", "-Wall", "-Werror", "-std=c11", "-I", str(BUILD)]
TARGET = ["-target", "x86_64-unknown-linux-gnu"]
W = ct.c_uint64


class Result(ct.Structure):
    _fields_ = [("status", W), ("cursor", W)]


def emit():
    # Keep labels and instruction sequences intact. Mark boundaries for ELF sizes.
    header = (BUILD / "kuno-ports.h").read_text()
    names = re.findall(r"extern KunoResult (\w+)\(", header)
    functions = {}
    current = None
    for line in (BUILD / "kuno-compiled-x64.S").read_text().splitlines():
        if line.startswith("kuno_gen_") and line.endswith(":"):
            current = line[:-1]
            if current in names:
                functions[current] = []
        elif current in names and line and not line.startswith(("#", ".globl ")):
            functions[current].append(line)
    if list(functions) != names or len(names) != 11:
        raise ValueError("regenerate the assembly and header with tests/CompilerGate.lean")
    x86 = OUT / "x64.S"
    assemble(functions, x86)
    return native_image(functions, header, x86)


def assemble(functions, x86):
    elf = [".text"]
    for name, instructions in functions.items():
        elf += [f".globl {name}", f".type {name},@function", f"{name}:",
                *instructions, f".size {name},.-{name}"]
    elf.append('.section .note.GNU-stack,"",@progbits')
    x86.write_text("\n".join(elf) + "\n")
    subprocess.run(["clang", *TARGET, "-c", x86, "-o", x86.with_suffix(".o")], check=True)


def scheduled_object(image, folder):
    """Always assemble the x86 image. ARM uses the measurement-only translation."""
    native = folder / "selected.S"
    assemble(image, native)
    if platform.machine() in ("arm64", "aarch64"):
        native = folder / "arm64.S"
        native.write_text(arm64.translate(image, "", promote=False))
        subprocess.run(["clang", "-c", native, "-o", native.with_suffix(".o")], check=True)
    elif (sys.platform, platform.machine()) != ("linux", "x86_64"):
        raise ValueError("Need ARM64 or x86-64 Linux")
    return native.with_suffix(".o")


def compile_batch(folder, plans, suffixes=("",)):
    """Check scheduled scratch entries and keep every variant in its replay group."""
    from schedules import compile_recipes

    path = folder / "recipes.json"
    path.write_text(json.dumps(plans, indent=2) + "\n")
    scheduled = compile_recipes(path)
    if not plans or len(scheduled) != len(plans):
        raise ValueError("Incomplete schedules")
    groups, image = {}, {}
    for r, plan in zip(scheduled, plans):
        if (r["id"], r["entry"], r["scratch"]) != ("sched_" + plan["name"], plan["entry"], True):
            raise ValueError(f"Unexpected schedule for {plan['entry']}")
        original = "kuno_gen_" + r["entry"]
        variants = groups.setdefault(original, [])
        if len(variants) >= len(suffixes):
            raise ValueError(f"Extra schedule for {original}")
        symbol = original + suffixes[len(variants)]
        label, *body = r["assembly"].replace(original, symbol).splitlines()
        if label != symbol + ":" or not body or symbol in image:
            raise ValueError(f"Invalid symbol {symbol}")
        image[symbol] = body
        variants.append(symbol)
    if any(len(v) != len(suffixes) for v in groups.values()):
        raise ValueError("Missing schedule variant")
    return scheduled_object(image, folder), groups


def native_image(functions, header, x86):
    subprocess.run([*CC, *TARGET, "-ffreestanding", "-c", HERE / "references/kernels.c",
                    "-o", OUT / "c-x64.o"], check=True)
    if platform.machine() in ("arm64", "aarch64"):
        native = OUT / "arm64.S"
        native.write_text(arm64.translate(functions, header))
    elif platform.machine() == "x86_64" and sys.platform == "linux":
        native = x86
    else:
        raise RuntimeError("native timing supports ARM64 or x86-64 Linux")
    subprocess.run([*CC, "-ffreestanding", "-fPIC", "-c", HERE / "references/kernels.c", "-o", OUT / "kernels.o"], check=True)
    subprocess.run(["clang", "-c", native, "-o", OUT / "native.o"], check=True)
    objects = [OUT / "kernels.o", OUT / "native.o"]
    return objects, list(functions)


def text_sizes(*objects):
    for obj in objects:
        symbols = subprocess.check_output(["objdump", "-t", obj], text=True)
        for line in symbols.splitlines():
            parts = line.split()
            if ".text" in parts and "F" in parts:
                if "l" in parts:
                    raise ValueError(f"outlined function makes symbol sizes ambiguous: {line}")
                yield parts[-1], int(parts[-2], 16)


def replay(groups, objects, out, vectors=BUILD / "kuno-compiled.jsonl"):
    subprocess.run(["clang", "-dynamiclib" if sys.platform == "darwin" else "-shared",
                    *objects, "-o", out / "check.so"], check=True)
    lib = ct.CDLL(str(out / "check.so"))
    counts = Counter()

    def words(xs):
        return (W * len(xs))(*xs)

    for line in vectors.read_text().splitlines():
        c = json.loads(line)
        for symbol in groups.get(c["name"], []):
            f = getattr(lib, symbol)
            f.argtypes = (ct.POINTER(W), ct.POINTER(W), W)
            f.restype = Result
            frame, tape = words(c["frame"]), words(c["tape"])
            arrays = list(map(words, c["buffers"]))
            for i, a in enumerate(arrays):
                frame[c["slots"] + len(arrays) + i] = ct.addressof(a)
            reply = f(frame, tape, len(tape))
            fields = [frame[c["pos"] + 2*i] for i in range(len(c["fields"]))]
            actual = reply.status, reply.cursor, fields, list(map(list, arrays)), list(tape)
            want = c["status"], c["cursor"], c["fields"], c["after"], c["tape"]
            if actual != want:
                raise ValueError(f"{symbol} returned {actual}, expected {want} on {line}")
            counts[symbol] += 1
    if set(counts) != {symbol for group in groups.values() for symbol in group}:
        raise ValueError("missing replay cases")
    print(f"Native replay passed {sum(counts.values())} calls to {len(counts)} procedures")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="skip timing")
    parser.add_argument("--rounds", default=36, type=int)
    parser.add_argument("--output", type=Path, default=OUT)
    options = parser.parse_args()
    OUT.mkdir(exist_ok=True)
    objects, names = emit()
    prefixes = ["kuno_gen_", "c_"]
    if platform.machine() in ("arm64", "aarch64"):
        prefixes.append("reg_")
    replay({name: [name.replace("kuno_gen_", prefix) for prefix in prefixes]
            for name in names}, objects, OUT)
    sizes = dict(text_sizes(OUT / "x64.o", OUT / "c-x64.o"))
    if not all(sizes.get(name) for name in names):
        raise ValueError("could not read x86-64 symbol sizes")
    out = options.output
    out.mkdir(exist_ok=True, parents=True)
    with (out / "sizes.csv").open("w") as file:
        csv.writer(file, lineterminator="\n").writerows([("symbol", "x64_bytes"), *sizes.items()])
    subprocess.run([*CC, HERE / "runner/measure.c", *objects, "-o", OUT / "measure"], check=True)
    if options.check:
        return
    data = subprocess.check_output([OUT / "measure", str(options.rounds)])
    (out / "rounds.csv.gz").write_bytes(gzip.compress(data, mtime=0))
    manifest = {
        "platform": platform.system(), "release": platform.release(),
        "machine": platform.machine(), "rounds": options.rounds,
        "compiler": subprocess.check_output(["clang", "--version"], text=True).splitlines()[0],
        "sha256": {p.name: digest(p) for p in
                   [BUILD / "kuno-compiled-x64.S", BUILD / "kuno-ports.h", HERE / "references/kernels.c",
                    HERE / "references/kernels.h", HERE / "runner/measure.c", HERE / "runner/arm64.py", Path(__file__)]}}
    (out / "run.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print(f"Saved {options.rounds} paired rounds in {out}")


if __name__ == "__main__":
    main()
