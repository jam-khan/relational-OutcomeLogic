#!/usr/bin/env python3
"""Build a native measurement image, replay Lean vectors, and collect paired rounds."""

import argparse
from collections import Counter
import csv
import gzip
import hashlib
import ctypes as ct
import json
from pathlib import Path
import platform
import re
import subprocess
import sys

import arm64

HERE = Path(__file__).resolve().parent
BUILD = HERE.parent / ".lake/build"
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
        raise ValueError("regenerate the Phase 7 assembly and header with CompilerGate")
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


def native_image(functions, header, x86):
    subprocess.run([*CC, *TARGET, "-ffreestanding", "-c", HERE / "kernels.c",
                    "-o", OUT / "c-x64.o"], check=True)
    if platform.machine() in ("arm64", "aarch64"):
        native = OUT / "arm64.S"
        native.write_text(arm64.translate(functions, header))
    elif platform.machine() == "x86_64" and sys.platform == "linux":
        native = x86
    else:
        raise RuntimeError("native timing supports ARM64 or x86-64 Linux")
    subprocess.run([*CC, "-ffreestanding", "-fPIC", "-c", HERE / "kernels.c", "-o", OUT / "kernels.o"], check=True)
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
            out = f(frame, tape, len(tape))
            fields = [frame[c["pos"] + 2*i] for i in range(len(c["fields"]))]
            actual = out.status, out.cursor, fields, list(map(list, arrays)), list(tape)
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
    subprocess.run([*CC, HERE / "measure.c", *objects, "-o", OUT / "measure"], check=True)
    if options.check:
        return
    data = subprocess.check_output([OUT / "measure", str(options.rounds)])
    (out / "rounds.csv.gz").write_bytes(gzip.compress(data, mtime=0))
    manifest = {
        "platform": platform.system(), "release": platform.release(),
        "machine": platform.machine(), "rounds": options.rounds,
        "compiler": subprocess.check_output(["clang", "--version"], text=True).splitlines()[0],
        "sha256": {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in
                   [BUILD / "kuno-compiled-x64.S", BUILD / "kuno-ports.h", HERE / "kernels.c",
                    HERE / "kernels.h", HERE / "measure.c", HERE / "arm64.py", Path(__file__)]}}
    (out / "run.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print(f"Saved {options.rounds} paired rounds in {out}")


if __name__ == "__main__":
    main()
