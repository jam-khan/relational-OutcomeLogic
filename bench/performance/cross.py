#!/usr/bin/env python3
"""Replay x86-64 Kuno, GSL and rand on the same input streams, then model each path."""
import argparse
import csv
from importlib.metadata import version
import json
from pathlib import Path
import random
import re
import runpy
import struct
import subprocess
from statistics import median

from upstream import GSL, gsl
from subsets import reference
from paths import BUILD, HERE, RESULTS, ROOT, UPSTREAM, digest

WORK = BUILD / "stage-x64"
PORTS = BUILD / "ports"
TARGET = "x86_64-unknown-linux-gnu"
FRAME, STATE, ARENA, TAPE, DATA, ROWS = 0x2000, 0x3000, 0x600000, 0x700000, 0x720000, 0x740000
MASK = (1 << 64) - 1
CASES = ("shuffle64", "subset32")
SYMS = ["c_shuffle", "c_choose", "rust_shuffle", "rust_index", "rust_stream"]


def output(*args):
    return subprocess.check_output(args, text=True).strip()


def build():
    WORK.mkdir(exist_ok=True)
    # Use the pinned source trees and Linux headers unpacked by scripts/ports/build.py.
    gsl(False)
    cfg = runpy.run_path(str(ROOT / "scripts/ports/build.py"))
    for name, (_, expected) in cfg["ARCHIVES"].items():
        if digest(PORTS / name) != expected:
            raise ValueError(f"Bad port archive {name}")
    commands = []

    def run(*cmd):
        commands.append(list(map(str, cmd)))
        subprocess.run(cmd, check=True, cwd=WORK)

    rust = ["rustc", "--edition=2021", "--target", TARGET, "-O", "-Cpanic=abort"]
    for package, version, flags in [
        ("rand_core", "0.9.3", []),
        ("rand", "0.9.2", ["--cfg", 'feature="alloc"', "--extern", "rand_core=librand_core.rlib"])
    ]:
        run(*rust, "--crate-name", package, "--crate-type=rlib", *flags,
            PORTS / f"{package}-{version}/src/lib.rs")
    run(*rust, "--crate-type=staticlib", "-Clto", "--extern", "rand=librand.rlib",
        "-Ldependency=.", UPSTREAM / "trace.rs", "-o", "rand.a")
    # shuffle.c does not use libc errno. The pinned headers omit linux/errno.h.
    cc = ["clang", "-D_ERRNO_H=1", "-target", TARGET, "-O3", "-ffreestanding", "-fno-stack-protector",
          "-ffunction-sections", "--sysroot=" + str(PORTS / "sysroot"), "-I", GSL]
    run(*cc, "-c", GSL / "randist/shuffle.c", "-o", "shuffle.o")
    run(*cc, "-c", HERE / "references/trace_gsl.c", "-o", "gsl.o")
    host = output("rustc", "-vV").split("host: ")[1].split()[0]
    ld = Path(output("rustc", "--print", "sysroot")) / "lib/rustlib" / host / "bin/rust-lld"
    objects = []
    for phase, task in ((13, "epochs"), (14, "subsets")):
        src = BUILD / task / "selected.S"
        meta = json.loads((RESULTS / f"phase{phase}-m4/run.json").read_text())
        if digest(src) != meta["hashes"]["selected.S"]:
            raise ValueError(f"Phase {phase} schedule differs from the M4 run")
        obj = task + ".o"
        run("clang", "-target", TARGET, "-c", src, "-o", obj)
        objects.append(obj)
    run(ld, "-flavor", "gnu", "-static", "--gc-sections", "--image-base=0x200000",
        "-z", "separate-code", "-e", "rust_shuffle",
        *("-u" + s for s in SYMS + ["kuno_gen_mul_shuffle", "kuno_gen_floyd_bits"]),
        *objects, "gsl.o", "shuffle.o", "rand.a", "-o", "cross.elf")
    return commands


def check(cond, msg):
    if not cond:
        raise ValueError(msg)


def shuffle(tape):
    a = list(range(64))
    i = 1
    used = 0
    while i < 64 and used < len(tape):
        pair = i % 2 == 0
        b = (i+1) * (i+2 if pair else 1)
        rank, low = divmod(tape[used] * b, 1 << 64)
        used += 1
        if low >= (1 << 64) % b:
            for j in divmod(rank, i+2) if pair else [rank]:
                a[i], a[j] = a[j], a[i]
                i += 1
    return (5 if i == 64 else 6), used, i, a


def replay(lib, method, tape, task):
    from unicorn import x86_const
    n, k = (64, 64) if task == "shuffle64" else (4096, 32)
    rows = list(range(n))
    lib.put(TAPE, tape)
    if method.startswith("kuno"):
        if k == n:
            status, used, field, expected = shuffle(tape)
            frame = [1]+[0]*8+[n, DATA]+[0]*6
            initial = rows
            pos = 11
        else:
            status, used, field, expected, seen = reference(n, k, False, tape)
            masks = [1 << i for i in range(64)]
            flags = [0]*(n//64+1)
            initial = [MASK]*k + masks + flags
            for x in seen:
                flags[x//64] |= 1 << (x % 64)
            expected += masks + flags
            frame = [n]+[0]*5+[len(initial), DATA]+[0]*6
            pos = 8
        lib.put(FRAME, frame)
        lib.put(DATA, initial)
        check(lib.call(method, FRAME, TAPE, len(tape)) == status, "exit")
        check(lib.cpu.reg_read(x86_const.UC_X86_REG_RDX) == used, "cursor")
        if k != n or status != 5:
            check(lib.get(FRAME+pos*8, 1) == [field], "checkpoint")
        check(lib.get(DATA, len(expected)) == expected, "Kuno result")
    else:
        lib.put(STATE, [TAPE, len(tape), 0])
        lib.put(DATA, rows if k == n else [MASK]*k)
        if method == "rust_index":
            lib.put(ARENA, [ARENA+8])
            addr = lib.call(method, STATE, n, k)
            check(ARENA < addr <= ARENA+65536-4*k, "invalid index vector")
            ids = struct.unpack(f"<{k}I", lib.cpu.mem_read(addr, 4*k))
        else:
            if k == n:
                lib.call(method, STATE, DATA, n)
            elif method == "c_choose":
                lib.put(ROWS, rows)
                check(lib.call(method, STATE, DATA, n, k, ROWS) == 0, "GSL choose")
                check(lib.get(ROWS, n) == rows, "GSL source")
            else:
                check(lib.call(method, STATE, DATA, n, k) == k, "Rust stream")
            ids = lib.get(DATA, k)
            if method == "c_choose":
                check(sorted(ids) == ids, "GSL order")
        used = lib.get(STATE+16, 1)[0]
        check(len(set(ids)) == k and max(ids) < n and 0 < used <= len(tape), method)
        status = 5
    check(lib.get(TAPE, len(tape)) == tape, "input changed")
    return used, status


def model(exe, cpu, ops, bypass):
    # The dynamic path has already resolved each branch. MCA ignores PC changes.
    args = [exe, "-mtriple="+TARGET, "-mcpu="+cpu, "-iterations=1", "-all-views=false",
            "-summary-view", "-noalias="+str(bypass).lower()]
    p = subprocess.run(args, input="\n".join(ops+[".Lend:", ""]), capture_output=True, text=True)
    if p.returncode or "not a recognized" in p.stderr:
        raise ValueError(p.stderr[:1200])
    fields = dict(re.findall(r"^(.+?):\s+(\d+)", p.stdout, re.M))
    check(int(fields["Instructions"]) == len(ops), "incomplete path")
    return int(fields["Total Cycles"]), int(fields["Total uOps"])


def measure(exe, count):
    import unicorn as uc
    lib = runpy.run_path(str(ROOT / "scripts/check-ports.py"))["Linked"](WORK / "cross.elf")
    lib.cpu.mem_map(ARENA, 65536, uc.UC_PROT_READ | uc.UC_PROT_WRITE)
    lib.cpu.mem_map(TAPE, 0x50000, uc.UC_PROT_READ | uc.UC_PROT_WRITE)
    dis = output("objdump", "-d", "--no-show-raw-insn", WORK / "cross.elf")
    inst = {}
    for pc, op in re.findall(r"^\s*([0-9a-f]+):[ \t]+(.+)$", dis, re.M):
        op = " ".join(op.partition("#")[0].split())
        if re.match(r"^(j\w+|callq?)\s+[^*]", op):
            op = op.split()[0]+" .Lend"
        if re.search(r"\bnop[wlq]?\b", op):
            op = "nop"
        inst[int(pc, 16)] = op
    ops, mem = [], {}

    def memory(_u, access, addr, size, value, user):
        mem["reads" if access == uc.UC_MEM_READ else "writes"] += 1

    lib.cpu.hook_add(uc.UC_HOOK_CODE, lambda _u, pc, _n, _d: ops.append(inst[pc]))
    lib.cpu.hook_add(uc.UC_HOOK_MEM_READ | uc.UC_HOOK_MEM_WRITE, memory)
    for task in CASES:
        sh = task == "shuffle64"
        methods = (["kuno_gen_mul_shuffle", "rust_shuffle", "c_shuffle"] if sh else
                   ["kuno_gen_floyd_bits", "rust_index", "rust_stream", "c_choose"])
        paths = [(str(1450+i), []) for i in range(count)]
        paths += [("retry", [1, 0] if sh else [0]), ("short", [1, 1])]
        if not sh:
            paths.append(("collision", [1, 1]))
        for seed, prefix in paths:
            rng = random.Random(int(seed) if seed.isdigit() else 1400)
            tape = prefix if seed == "short" else prefix+[rng.getrandbits(64) for _ in range(8192)]
            for method in methods if seed.isdigit() else methods[:1]:
                ops.clear()
                mem.update(reads=0, writes=0)
                used, status = replay(lib, method, tape, task)
                check((status != 5) == (seed == "short"), "bad probe")
                if seed == "retry":
                    check(used > 32, "retry was not executed")
                if seed == "collision":
                    check(lib.get(DATA, 2) == [0, 4065], "collision was not executed")
                for cpu in ("skylake", "znver3"):
                    for bypass in (True, False):
                        cycles, uops = model(exe, cpu, ops, bypass)
                        yield dict(task=task, seed=seed, method=method, status=status, words=used,
                                   instructions=len(ops), branches=sum(t.startswith("j") for t in ops),
                                   **mem, cpu=cpu, noalias=bypass, cycles=cycles, uops=uops)


def report(rows, count):
    def archive(s):
        return json.loads((RESULTS / s / "summary.json").read_text())

    sh = archive("phase13-m4")["64x1c64"]["shuffle"]
    ss = archive("phase14-m4")["4096x32"]["Kernel"]
    gsl_old = archive("upstream-m4/standard")["tape"]["subset_4096_32"]
    m4 = {"kuno_gen_mul_shuffle": sh["Multiply"], "rust_shuffle": sh["Rust"],
          "c_shuffle": sh["Gsl"], "kuno_gen_floyd_bits": ss["Bitmap"],
          "rust_index": ss["Index"], "rust_stream": ss["Stream"], "c_choose": gsl_old["Gsl"]}
    check(len(rows) == (len(m4)*count+5)*4, "incomplete run")
    probes = {("shuffle64", "short"): (6, 2), ("subset32", "short"): (7, 2),
              ("shuffle64", "retry"): (5, 33), ("subset32", "retry"): (5, 33),
              ("subset32", "collision"): (5, 32)}
    for cpu in ("skylake", "znver3"):
        for flag in ("True", "False"):
            extra = {(r["task"], r["seed"]): (int(r["status"]), int(r["words"]))
                     for r in rows if r["cpu"] == cpu and str(r["noalias"]) == flag
                     and not str(r["seed"]).isdigit()}
            check(extra == probes, "bad probe coverage")
    summary = {}
    for method, ref in m4.items():
        stats = summary[method] = {"m4_ns": ref["ns"]}
        for cpu in ("skylake", "znver3"):
            for flag in ("True", "False"):
                batch = [r for r in rows if r["method"] == method and r["cpu"] == cpu
                         and str(r["noalias"]) == flag and str(r["seed"]).isdigit()]
                check({int(r["seed"]) for r in batch} == set(range(1450, 1450+count)), method)
                stats[cpu+("_bypass" if flag == "True" else "_ordered")] = median(
                    int(r["cycles"]) for r in batch)
        for key in ("instructions", "branches", "reads", "writes", "words"):
            stats[key] = median(int(r[key]) for r in batch)
    for k, rivals in [("kuno_gen_mul_shuffle", ["rust_shuffle", "c_shuffle"]),
                      ("kuno_gen_floyd_bits", ["rust_index", "rust_stream", "c_choose"])]:
        for name in rivals:
            wins = [summary[k][c] < summary[name][c] for c in summary[k]
                    if c.startswith(("skylake", "znver3"))]
            summary[name]["ordering_changes"] = any(wins) and not all(wins)
    return summary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mca", default="llvm-mca")
    parser.add_argument("--count", type=int, default=8)
    parser.add_argument("--output", type=Path, default=WORK / "report")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    if args.report:
        info = json.loads((args.report / "run.json").read_text())
        check(digest(args.report / "paths.csv") == info["sha256"]["paths.csv"], "changed traces")
        with (args.report / "paths.csv").open() as f:
            stats = report(list(csv.DictReader(f)), info["count"])
        check(stats == json.loads((args.report / "summary.json").read_text()), "summary mismatch")
        print("Verified", len(stats), "modeled kernels")
        return
    if args.count < 1:
        parser.error("Expected positive --count")
    commands = build()
    rows = list(measure(args.mca, args.count))
    stats = report(rows, args.count)
    args.output.mkdir(exist_ok=True, parents=True)
    with (args.output / "paths.csv").open("w") as f:
        writer = csv.DictWriter(f, fieldnames=rows[0], lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    paths = [WORK / "cross.elf", UPSTREAM / "trace.rs", HERE / "references/trace_gsl.c",
             GSL / "randist/shuffle.c", HERE / "cross.py", args.output / "paths.csv",
             WORK / "epochs.o", WORK / "subsets.o", ROOT / "scripts/check-ports.py"]
    info = dict(count=args.count, rustc=output("rustc", "-V"),
                clang=output("clang", "--version").splitlines()[0],
                mca=output(args.mca, "--version").splitlines()[1].strip(),
                iterations=1, target=TARGET, unicorn=version("unicorn"), pyelftools=version("pyelftools"),
                rand="0.9.2", rand_core="0.9.3", gsl="2.8",
                sha256={p.name: digest(p) for p in paths},
                commands=[[s.replace(str(ROOT), ".").replace(str(Path.home()), "~")
                           for s in cmd] for cmd in commands])
    for name, val in [("run", info), ("summary", stats)]:
        (args.output / (name+".json")).write_text(json.dumps(val, indent=2)+"\n")
    print("Replayed", len(rows)//4, "paths and modeled", len(rows), "CPU configurations")


if __name__ == "__main__":
    main()
