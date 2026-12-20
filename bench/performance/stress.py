"""Independent native oracles for the variants, their prepared data and separate draws."""

from collections import Counter
import ctypes as ct
from itertools import product
from random import Random
import re

from run import OUT, Result, W
from paths import BUILD

RADIX = 1 << 64


class Native:
    def __init__(self, library=OUT / "check.so", declarations=BUILD / "kuno-ports.h"):
        self.lib = ct.CDLL(str(library))
        header = declarations.read_text()
        self.layout = {k: int(n) for k, n in re.findall(r"#define KUNO_GEN_(\w+) (\d+)", header)}
        self.calls = 0

    def check(self, name, args, words, arrays, expected, after=None, control=None):
        def offset(field):
            return self.layout[name.upper() + "_" + field]

        frame = (W * offset("WORDS"))()
        buffers = [(W * len(row))() for row in arrays]
        tape = (W * len(words))(*words)
        symbols = ["kuno_gen_" + name, "c_" + name]
        if hasattr(self.lib, "reg_" + name):
            symbols.append("reg_" + name)
        for symbol in ([control] if control else symbols):
            frame[:len(args)] = args
            for i, row in enumerate(buffers):
                frame[offset("SIZES") + i] = len(row)
                frame[offset("PTRS") + i] = ct.addressof(row)
                row[:] = arrays[i]
            fn = getattr(self.lib, symbol)
            fn.restype = Result
            result = fn(frame, tape, W(len(words)))
            fields = [frame[offset("OUTPUT") + 2*i] for i in range(len(expected) - 2)]
            actual = (result.status, result.cursor, *fields)
            if actual != expected or list(tape) != words or \
                    list(map(list, buffers)) != (arrays if after is None else after):
                raise ValueError(f"{symbol} on {args}, {words}, {arrays}: {actual} vs {expected}")
            self.calls += 1


def draw(n, words):
    for i, w in enumerate(words):
        rank, low = divmod(w * n, RADIX)
        if low >= RADIX % n:
            return rank, i + 1
    return None, len(words)


def shuffles(cpu, rng, trial):
    n = rng.randint(0, 200)
    words = [0] * (trial % 5) + [rng.randrange(RADIX) for _ in range(rng.randint(0, n+2))]
    start = rng.randint(1, max(1, n))
    initial = [rng.randrange(RADIX) for _ in range(n)]
    for paired in (False, True):
        ids = initial[:]
        j, used = start, 0
        while j < n:
            two = paired and (n - j) % 2 == 0
            rank, count = draw((j+1)*(j+2) if two else j+1, words[used:])
            used += count
            if rank is None:
                break
            for index in (divmod(rank, j+2) if two else [rank]):
                ids[j], ids[index] = ids[index], ids[j]
                j += 1
        expected = (5, used) if j >= n else (6, used, j)
        cpu.check("mul_shuffle", [start], words, [initial], expected, [ids],
                  None if paired else "c_single_shuffle")
    return words


def random_cases(cpu):
    rng = Random(43)
    for i in range(500):
        n = rng.randrange(1, RADIX)
        words = [0] * (i % 5) + [rng.randrange(RADIX) for _ in range(i % 12)]
        x, k = draw(n, words)
        cpu.check("cached_bound", [n, RADIX % n], words, [], (7, k) if x is None else (5, k, x))
        a = rng.randint(1, 2**32-1)
        b = rng.randint(1, (RADIX-1)//a)
        rank, k = draw(a*b, words)
        cpu.check("mul_pair", [a, b], words, [], (7, k) if rank is None else (5, k, *divmod(rank, b)))
        x, k = draw(a, words)
        y, j = draw(b, words[k:])
        cpu.check("gcc_pair", [a, b], words, [], (7, k+j) if y is None else (5, k+j, x, y),
                  control="c_separate")
        words = shuffles(cpu, rng, i)
        weights = [rng.randrange(7) for _ in range(rng.randint(1, 128))] + [1]
        direct = [j for j, size in enumerate(weights) for _ in range(size)]
        n = len(direct)
        table = (W * n)()
        prefix = (W * (len(weights)-1))(*(sum(weights[:j]) for j in range(1, len(weights))))
        cpu.lib.make_inverse(table, W(n), prefix, W(len(prefix)))
        if list(table) != direct:
            raise ValueError(f"inverse table for {weights}")
        x, k = draw(n, words)
        cpu.check("inverse", [n, RADIX % n], words, [direct], (6, k) if x is None else (5, k, direct[x]))


def speculative(cpu):
    eligible, blocked = 0, 0
    for q, p in product(product(range(4), repeat=3), repeat=2):
        if sum(q) != sum(p) or not sum(p):
            continue
        recovery = [i for i in range(3) for _ in range(p[i] - q[i])]
        width = len(recovery)
        ends = [sum(j <= i for j in recovery) for i in range(3)]
        table = (W * 3)()
        cpu.lib.make_recovery(table, (W * 3)(*q), (W * 3)(*p), W(3))
        if list(table) != ends:
            raise ValueError(f"recovery table for {q}, {p}")
        buffers = [list(q), list(p), ends]
        fresh, offsets = Counter(), Counter()
        for i, count in enumerate(q):
            for u in range(count):
                for v in range(max(1, width)):
                    result = (5, 0, i) if u < p[i] else (6, 0, recovery[v])
                    cpu.check("spec_cdf", [i, u, v], [], buffers, result)
                    fresh[result[2]] += 1
                if u < p[i]:
                    result = (5, 0, i)
                elif q[i] - p[i] == width:
                    result = (6, 0, recovery[u - p[i]])
                else:
                    result = (7, 0)
                    blocked += 1
                cpu.check("spec_reuse", [i, u], [], buffers, result)
                if result[0] != 7:
                    offsets[result[2]] += 1
        if [fresh[i] for i in range(3)] != [x * max(1, width) for x in p]:
            raise ValueError(f"independent law for {q}, {p}")
        if sum(offsets.values()) == sum(p):
            if [offsets[i] for i in range(3)] != list(p):
                raise ValueError(f"reuse law for {q}, {p}")
            eligible += 1
    print(f"Native stress passed {cpu.calls} calls, {eligible} reuse laws, {blocked} blocked tickets")


if __name__ == "__main__":
    native = Native()
    random_cases(native)
    speculative(native)
