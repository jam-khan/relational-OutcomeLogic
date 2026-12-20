#!/usr/bin/env python3
"""Independent integer oracles for the transfer suite. Test every measured candidate."""

import argparse
from bisect import bisect_right
import json
from pathlib import Path
import platform
from random import Random

from optimize import TRANSFER, names
from run import replay
from stress import RADIX, draw
from paths import BUILD


def trials(rng):
    # Leading zeros deliberately reject on non-power-of-two bounds.
    words = [0] * rng.randrange(4) + [rng.getrandbits(64) for _ in range(128)]
    n = rng.randrange(1, 49)
    data = [rng.getrandbits(64) for _ in range(n)]
    threshold = rng.randrange(1, 8) << 61
    pairs = zip(words[::2], words[1::2])
    for j, (a, b) in enumerate(pairs):
        if (a < threshold) != (b < threshold):
            yield "debias", [threshold], words, [], [int(a < threshold)], 2*j+2, []
            break
    for j, w in enumerate(words):
        x, y = w % (1 << 31), (w >> 32) % (1 << 31)
        if x*x + y*y < 1 << 62:
            yield "disk", [], words, [], [x, y], j+1, []
            break
    ceiling = rng.randrange(2, 20)
    start = rng.randrange(ceiling+1)
    x, j = start, 0
    while j < n and 0 < x < ceiling:
        x += 2*(words[j] % 2)-1
        j += 1
    yield "ruin", [start, ceiling, n], words, [], [x], j, []

    ids = [i for i in range(n) if words[i] < threshold]
    yield "dropout", [threshold], words, [data], [len(ids)], n, [ids + data[len(ids):]]
    rounded = [(x + (1 << 32)-1 - (u >> 32)) >> 32 for x, u in zip(data, words)]
    yield "rounding", [], words, [data, data], [n], n, [data, rounded]

    used = 0

    def ticket(bound):
        nonlocal used
        value, count = draw(bound, words[used:])
        if value is None:
            raise ValueError("oracle needs a longer tape")
        used += count
        return value

    k = rng.randrange(n+1)
    # Each slot ends with the last stream index that selected it.
    last = {ticket(i+1): i for i in range(k, n)}
    sample = [last.get(i, i) for i in range(k)]
    yield "reservoir", [n], words, [data[:k]], [n], used, [sample]
    used = 0
    red = rng.randrange(n+1)
    hits = 0
    for remaining in range(n, n-k, -1):
        hits += ticket(remaining) < red-hits
    yield "urn", [n, red, k], words, [], [hits], used, []

    used = 0
    graph = [[rng.randrange(n) for _ in range(rng.randrange(9))] for _ in range(n)]
    offsets = [0]
    for row in graph:
        offsets.append(offsets[-1] + len(row))
    arrays = [offsets, [v for row in graph for v in row]]
    start = v = rng.randrange(n)
    for _ in range(k):
        if not graph[v]:
            break
        v = graph[v][ticket(len(graph[v]))]
    yield "walk", [start, k], words, arrays, [v], used, arrays

    used = 0
    total = sum(data[ticket(n)] for _ in range(k)) % RADIX
    yield "bootstrap", [k], words, [data], [total], used, [data]
    used = 0
    step = rng.randrange(1, 1000)
    cdf = sorted(rng.randrange(n*step+1) for _ in range(k)) + [n*step]
    offset = ticket(step)
    parents = [bisect_right(cdf, offset + i*step) for i in range(n)]
    yield "systematic", [step], words, [cdf, data], [n], used, [cdf, parents]


def check(path, rounds):
    scores = json.loads((path / "scores.json").read_text())
    if scores.keys() != TRANSFER.keys():
        raise ValueError("use a complete transfer search")
    groups = {"kuno_gen_" + e: ["c_" + e, *(names(e, p) for p in plans)] for e, plans in scores.items()}
    templates = {}
    for line in (BUILD / "kuno-transfer.jsonl").read_text().splitlines():
        case = json.loads(line)
        templates[case["name"]] = case
    out = path / "stress"
    out.mkdir(exist_ok=True)
    file = out / "vectors.jsonl"
    rng = Random(21367)
    with file.open("w") as f:
        for _ in range(rounds):
            for entry, args, tape, arrays, fields, cursor, after in trials(rng):
                base = templates["kuno_gen_" + entry]
                frame = base["frame"].copy()
                frame[:len(args)] = args
                for i, data in enumerate(arrays):
                    frame[base["slots"]+i] = len(data)
                case = dict(base, frame=frame, status=5, fields=fields, cursor=cursor,
                            tape=tape, buffers=arrays, after=after)
                f.write(json.dumps(case) + "\n")
    obj = "candidates-arm64.o" if platform.machine() in ("arm64", "aarch64") else "candidates.o"
    replay(groups, [path / obj, path / "kernels.o"], out, file)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--rounds", type=int, default=256)
    args = parser.parse_args()
    check(args.directory, args.rounds)
