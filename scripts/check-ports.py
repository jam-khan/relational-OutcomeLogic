#!/usr/bin/env python3
"""Replay source vectors through the linked generated functions, clients and library oracles."""

import argparse
from collections import Counter
import json
from pathlib import Path
import struct
import subprocess

from elftools.elf.elffile import ELFFile
from unicorn import Uc, UC_ARCH_X86, UC_MODE_64, UC_PROT_EXEC, UC_PROT_READ, UC_PROT_WRITE
from unicorn import x86_const as x86

BUILD = Path(__file__).resolve().parents[1] / ".lake/build"
OUT = BUILD / "ports"
FRAME, TAPE, DATA, RESULT = 0x2000, 0x4000, 0x6000, 0x9000
EPOCH, USED, BATCH = 0xa000, 0xb000, 0xc000
STACK, RET = 0x38008, 0x500000
ARGS = (x86.UC_X86_REG_RDI, x86.UC_X86_REG_RSI, x86.UC_X86_REG_RDX,
        x86.UC_X86_REG_RCX, x86.UC_X86_REG_R8, x86.UC_X86_REG_R9)
GCC = ["gcc_bound", "gcc_pair", "gcc_shuffle"]


def check(got, expected):
    if got != expected:
        raise ValueError(f"got {got!r}, expected {expected!r}")


class Linked:
    def __init__(self, image="clients.elf"):
        self.cpu = Uc(UC_ARCH_X86, UC_MODE_64)
        self.cpu.mem_map(0x1000, 0x40000, UC_PROT_READ | UC_PROT_WRITE)
        with (OUT / image).open("rb") as stream:
            elf = ELFFile(stream)
            self.symbols = {s.name: s["st_value"] for s in
                            elf.get_section_by_name(".symtab").iter_symbols()}
            for seg in elf.iter_segments():
                if seg["p_type"] != "PT_LOAD":
                    continue
                addr = seg["p_vaddr"]
                first = addr & ~4095
                size = (addr + seg["p_memsz"] - first + 4095) & ~4095
                flags = UC_PROT_READ | (UC_PROT_EXEC if seg["p_flags"] & 1 else 0)
                self.cpu.mem_map(first, size, flags)
                self.cpu.mem_write(addr, seg.data())
        self.initial = self.cpu.context_save()

    def put(self, addr, values):
        if values:
            self.cpu.mem_write(addr, struct.pack(f"<{len(values)}Q", *values))

    def get(self, addr, count):
        if not count:
            return []
        return list(struct.unpack(f"<{count}Q", self.cpu.mem_read(addr, 8 * count)))

    def call(self, name, *args):
        self.cpu.context_restore(self.initial)
        self.put(STACK, [RET])
        self.cpu.reg_write(x86.UC_X86_REG_RSP, STACK)
        for reg, x in zip(ARGS, args):
            self.cpu.reg_write(reg, x)
        self.cpu.emu_start(self.symbols[name], RET, count=200000)
        check(self.cpu.reg_read(x86.UC_X86_REG_RIP), RET)
        check(self.cpu.reg_read(x86.UC_X86_REG_RSP), STACK + 8)
        return self.cpu.reg_read(x86.UC_X86_REG_RAX)

    def generated(self, c):
        self.put(FRAME, c["frame"])
        self.put(TAPE, c["tape"])
        for i, xs in enumerate(c["buffers"]):
            self.put(DATA + i * 4096, xs)
        check(self.call(c["name"], FRAME, TAPE, len(c["tape"])), c["status"])
        check(self.cpu.reg_read(x86.UC_X86_REG_RDX), c["cursor"])
        for i, v in enumerate(c["fields"]):
            check(self.get(FRAME + 8 * (c["pos"] + 2*i), 1), [v])
        for i, xs in enumerate(c["after"]):
            check(self.get(DATA + i * 4096, len(xs)), xs)
        check(self.get(TAPE, len(c["tape"])), c["tape"])

    def gcc(self, kind, c):
        array = c["buffers"][0] if kind == 2 else c["frame"][:kind+1]
        self.put(DATA, array)
        self.call("gcc_call", kind, DATA, len(array), TAPE, len(c["tape"]), RESULT)
        complete, cursor, x, y = self.get(RESULT, 4)
        check(cursor, c["cursor"])
        check(c["status"], 5 if complete else (6 if kind == 2 else 7))
        if kind == 2:
            check(self.get(DATA, len(array)), c["after"][0])
        elif complete:
            check([x, y][:kind+1], c["fields"])

    def epoch(self, c, kernel):
        size = len(c["buffers"][0])
        count = len(c["tape"])
        runs = 0
        for split in range(count + 1):
            for rank in range(3):
                check(self.call("epoch_init", EPOCH, DATA, size, rank, 3), 1)
                consumed = 0
                for length in (split, count - split):
                    ready = self.call(kernel, EPOCH, TAPE + 8*consumed, length, USED)
                    consumed += self.get(USED, 1)[0]
                    if ready == 1:
                        break
                    check(ready, 0)
                    check(self.call("epoch_batch", EPOCH, BATCH, 3), 0)
                check(consumed, c["cursor"])
                check(ready, int(c["status"] == 5))
                check(self.get(DATA, size), c["after"][0])
                if ready:
                    rows = []
                    for _ in range(size + 1):
                        n = self.call("epoch_batch", EPOCH, BATCH, 3)
                        if not n:
                            break
                        rows.extend(self.get(BATCH, n))
                    check(rows, c["after"][0][rank::3])
                else:
                    check(self.get(EPOCH + 16, 1), c["fields"])
                runs += 1
        return runs


def weighted(cases):
    lines = []
    for c in cases:
        ends = c["buffers"][0] + [c["frame"][0]]
        weights = [x - y for x, y in zip(ends, [0] + ends)]
        lines.append(" ".join(map(str, [len(weights), *weights, *c["tape"]])))
    answers = subprocess.check_output([OUT / "weighted"], input="\n".join(lines),
                                      text=True).splitlines()
    check(len(answers), len(cases))
    for c, line in zip(cases, answers):
        x, cursor = line.split()
        check((6, []) if x == "EOF" else (5, [int(x)]), (c["status"], c["fields"]))
        check(int(cursor), c["cursor"])


def speculative(c):
    q, p = c["buffers"]
    x, u, v = c["frame"][:3]
    if u >= q[x]:
        return 7, []
    if u < p[x]:
        return 5, [x]
    end = 0
    for i, (a, b) in enumerate(zip(q, p)):
        end += max(0, b - a)
        if v < end:
            return 6, [i]
    return 7, []


def check_distributions(cases):
    # Check every legal triple once, then count tokens without the decision tag.
    for q, p in (([4, 0, 0], [2, 1, 1]), ([1, 3, 2], [2, 0, 4]), ([0, 2, 2], [0, 2, 2])):
        width = max(1, sum(max(0, b - a) for a, b in zip(q, p)))
        group = [c for c in cases if c["buffers"] == [q, p]]
        actual = {tuple(c["frame"][:3]): c["fields"][0] for c in group}
        check(len(actual), len(group))
        check(set(actual), {(x, u, v) for x, size in enumerate(q)
                            for u in range(size) for v in range(width)})
        check(Counter(actual.values()), Counter({i: size * width for i, size in enumerate(p)
                                                 if size}))
        if q == [4, 0, 0]:
            check([actual[0, u, u // 2] for u in range(4)], [0, 0, 2, 2])
            check([actual[0, u, max(0, u - 2)] for u in range(4)], [0, 0, 1, 2])


def main():
    lib = Linked()
    counts, shards, rust, decisions = Counter(), 0, [], []
    for line in (BUILD / "kuno-compiled.jsonl").read_text().splitlines():
        c = json.loads(line)
        name = c["name"].removeprefix("kuno_gen_")
        if name not in GCC + ["weighted", "speculative"]:
            continue
        try:
            lib.generated(c)
            if name in GCC:
                lib.gcc(GCC.index(name), c)
                if name == "gcc_shuffle":
                    for kernel in ("epoch_feed", "epoch_feed_rank"):
                        shards += lib.epoch(c, kernel)
            elif name == "weighted":
                rust.append(c)
            else:
                check(speculative(c), (c["status"], c["fields"]))
                decisions.append(c)
            counts[name] += 1
        except Exception as exc:
            raise RuntimeError(f"case {line}") from exc
    check(set(counts), set(GCC + ["weighted", "speculative"]))
    weighted(rust)
    check_distributions(decisions)
    print(f"Linked x86-64 comparisons {dict(counts)}, {shards} epoch split/worker checks")


def scheduled_epochs():
    lib = Linked("epochs.elf")
    feeds = {"kuno_gen_single_shuffle": "epoch_feed_single",
             "kuno_gen_gcc_shuffle": "epoch_feed_rank", "kuno_gen_mul_shuffle": "epoch_feed"}
    counts, shards = Counter(), 0
    for line in (BUILD / "kuno-epochs.jsonl").read_text().splitlines():
        c = json.loads(line)
        lib.generated(c)
        shards += lib.epoch(c, feeds[c["name"]])
        counts[c["name"]] += 1
    check(set(counts), set(feeds))
    print(f"Scheduled x86-64 replay passed {sum(counts.values())} calls, {shards} epoch worker checks")


def scheduled_subsets():
    lib = Linked("subsets.elf")
    counts = Counter()
    for line in (BUILD / "kuno-subsets.jsonl").read_text().splitlines():
        c = json.loads(line)
        for suffix in ("", "_alt"):
            name = c["name"] + suffix
            lib.generated(dict(c, name=name))
            counts[name] += 1
    check(len(counts), 6)
    print(f"Scheduled x86-64 subset replay passed {sum(counts.values())} calls")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--epochs", action="store_true", help="also check the scheduled epoch image")
    parser.add_argument("--subsets", action="store_true", help="also check the scheduled subset image")
    args = parser.parse_args()
    main()
    if args.epochs:
        scheduled_epochs()
    if args.subsets:
        scheduled_subsets()
