"""Trace matched x86-64 calls. Each path is checked before it is reported."""

from collections import Counter
import json
import sys

from run import BUILD, HERE
from stress import RADIX, draw
from unicorn import UC_HOOK_CODE, UC_HOOK_MEM_READ, UC_HOOK_MEM_WRITE, UC_MEM_READ

sys.path.insert(0, str(HERE.parent / "scripts"))
from x64_replay import BUFFER, FRAME, SP, TAPE, TEXT, machine, read_object, run

# Distinguish frame slots from stack spills and caller-owned data using
# addresses. Clang can move the frame pointer out of RDI or reuse RDI.
REGIONS = ("scalar", "descriptor", "spill", "output", "stack", "tape", "array", "return")


def region(case, addr, size):
    if TEXT <= addr and addr + size <= TEXT + (1 << 20):
        return "constant"
    if FRAME <= addr and addr + size <= FRAME + 8 * len(case["frame"]):
        i = (addr - FRAME) // 8
        if i < case["slots"]:
            return "scalar"
        if i < case["pos"]:
            return "descriptor"
        return "spill" if (i - case["pos"]) % 2 else "output"
    if SP - 128 <= addr and addr + size <= SP:
        return "stack"
    if addr == SP and size == 8:
        return "return"
    if TAPE <= addr and addr + size <= TAPE + 8 * len(case["tape"]):
        return "tape"
    for i, data in enumerate(case["buffers"]):
        start = BUFFER + 4096 * i
        if start <= addr and addr + size <= start + 8 * len(data):
            return "array"
    raise ValueError(f"unaccounted memory access at {addr:#x} of {size} bytes")


class Tracer:
    def __init__(self, obj, prefix):
        self.prefix = prefix
        code, self.symbols = read_object(obj, prefix)
        self.cpu = machine(code)
        self.initial = self.cpu.context_save()
        self.cpu.hook_add(UC_HOOK_CODE, self.instruction)
        self.cpu.hook_add(UC_HOOK_MEM_READ | UC_HOOK_MEM_WRITE, self.memory)

    def instruction(self, cpu, pc, size, data):
        self.path.append(pc - TEXT)

    def memory(self, cpu, access, addr, size, value, data):
        name = region(self.case, addr, size)
        direction = "read" if access == UC_MEM_READ else "write"
        self.counts[name + "_" + direction] += 1
        self.accesses[self.path[-1], name, direction] += 1
        # Track only full 64-bit scalar stores. Any intervening access,
        # including a partial read or write, invalidates the candidate.
        if name == "scalar":
            for slot in range(addr // 8, (addr + size - 1) // 8 + 1):
                previous = self.pending.pop(slot, None)
                if direction == "write" and size == 8 and addr % 8 == 0:
                    if previous is not None:
                        self.counts["scalar_overwritten"] += 1
                        self.accesses[previous, "overwritten", "before read"] += 1
                    self.pending[slot] = self.path[-1]

    def trace(self, entry, case):
        self.case, self.path = case, []
        self.counts, self.accesses, self.pending = Counter(), Counter(), {}
        self.cpu.context_restore(self.initial)
        run(self.cpu, self.symbols[self.prefix + entry], case, c_stack=self.prefix == "c_")
        return self.path, self.counts, self.accesses


def vectors(entries, file="kuno-compiled.jsonl"):
    """Keep the original file line numbers so an outlier is easy to replay."""
    for line, text in enumerate((BUILD / file).read_text().splitlines(), 1):
        case = json.loads(text)
        entry = case["name"].removeprefix("kuno_gen_")
        if entry in entries:
            yield entry, line, case


def transfer_probes(entries):
    for entry, _, case in vectors(entries, "kuno-transfer-probes.jsonl"):
        yield entry, "sample", case


def probes(templates):
    """Fixed successful paths with independent mathematical outputs.
    Use the frame layout from the Lean vectors. Never mix these with the gate corpus.
    """
    def probe(entry, name, args, tape, arrays, fields, cursor, status=5, after=None):
        base = templates[entry]
        slots, pos = base["slots"], base["pos"]
        frame = args + [0] * (slots - len(args)) + list(map(len, arrays))
        frame += [BUFFER + 4096 * i for i in range(len(arrays))]
        if len(frame) != pos:
            raise ValueError(f"wrong layout for {entry}")
        return entry, name, dict(base, frame=frame + base["frame"][pos:], buffers=arrays,
                                 after=arrays if after is None else after, tape=tape,
                                 status=status, fields=fields, cursor=cursor)

    word = 0x9e3779b97f4a7c15
    for tape, name in [([word], "first"), ([0, word], "retry")]:
        x, used = draw(10, tape)
        for entry in ("gcc_bound", "cached_bound"):
            args = [10] if entry == "gcc_bound" else [10, RADIX % 10]
            yield probe(entry, name, args, tape, [], [x], used)
        rank, used = draw(1000 * 999, tape)
        for entry in ("gcc_pair", "mul_pair"):
            yield probe(entry, name, [1000, 999], tape, [], list(divmod(rank, 999)), used)

    ids = list(range(31))
    tape = [word * i % RADIX for i in range(1, 32)]
    used = 0
    for i in range(1, len(ids), 2):
        rank, count = draw((i+1)*(i+2), tape[used:])
        used += count
        for j, index in enumerate(divmod(rank, i+2), i):
            ids[j], ids[index] = ids[index], ids[j]
    for entry in ("gcc_shuffle", "mul_shuffle"):
        yield probe(entry, "rows31", [1], tape, [list(range(31))], [], used, after=[ids])

    for n in (8, 256):
        weights = [0, 2, 5, 9] * (n // 4)
        direct = [i for i, w in enumerate(weights) for _ in range(w)]
        ends = [sum(weights[:i]) for i in range(1, n)]
        ticket, used = draw(len(direct), [word])
        for entry, table in [("weighted", ends), ("inverse", direct)]:
            yield probe(entry, f"labels{n}", [len(direct), 0], [word], [table],
                        [direct[ticket]], used)

    n = 256
    draft, target = [2*n] + [0]*(n-1), [n] + [1]*(n-2) + [2]
    cdf = list(range(n-1)) + [n]
    for entry in ("speculative", "spec_cdf", "spec_reuse"):
        arrays = [draft, target] + ([] if entry == "speculative" else [cdf])
        for name, u, v, status, token in [("accept", 1, 5, 5, 0), ("recover", n+133, 133, 6, 134)]:
            args = [0, u] if entry == "spec_reuse" else [0, u, v]
            yield probe(entry, name, args, [], arrays, [token], 0, status)

