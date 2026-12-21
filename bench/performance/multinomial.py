#!/usr/bin/env python3
"""Reproduce the multinomial precision probes. Only --cuda uses PyTorch or a GPU."""

import argparse
from bisect import bisect_left, bisect_right
from collections import Counter
import csv
from fractions import Fraction
from itertools import accumulate, permutations, product
import json
import math
from pathlib import Path
import sys

# Significand bits including the leading one. All probe values are normal or zero.
PRECISIONS = {"bfloat16": 8, "float16": 11, "float32": 24}
GRID = 1 << 53
DRAWS = 1 << 18
SEED = 1805


def rounded(x, bits):
    """Round this probe's exact dyadic inputs to nearest, ties to even."""
    if not x:
        return 0.0
    frac, exponent = math.frexp(x)
    return math.ldexp(round(math.ldexp(frac, bits)), exponent-bits)


def weights(bits):
    m = 1 << bits
    return m, 1, m-1


def prepare(row, bits):
    # Check every binary reduction tree for these three inputs, including
    # rounding at each addition. The row total is exact in all six cases.
    def cast(x):
        return rounded(x, bits)

    if any(cast(x) != x for x in row):
        raise ValueError("Weights are not representable")
    totals = {cast(cast(a+b)+c) for a, b, c in permutations(row)}
    if totals != {sum(row)}:
        raise ValueError("This example would depend on reduction order")
    probs = [cast(x/sum(row)) for x in row]
    if any(Fraction(p) != Fraction(w, sum(row)) for p, w in zip(probs, row)):
        raise ValueError("Normalization has already changed a weight")
    # Isolate prefix storage, even granting an exact accumulator.
    return [cast(x) for x in accumulate(probs)]


def first_lanes(blocks):
    return tuple(block[0] for block in blocks)


def check_lanes():
    # Retain all four results in order. Duplicating lane zero fools four
    # marginal checks but fails this joint check.
    quads = list(product(range(2), repeat=4))
    old = Counter(first_lanes(bs) for bs in product(quads, repeat=4))
    new = Counter(quads)
    duplicate = Counter((q[0],)*4 for q in quads)
    if old != Counter({q: count*4096 for q, count in new.items()}) or duplicate == new:
        raise ValueError("Incorrect joint lane counts")
    for i in range(4):
        if sum(q[i]*n for q, n in duplicate.items()) != 8:
            raise ValueError("Expected identical marginals")


def verify_kernel(path):
    # Independently reconstruct the exact grid and expected rank from integer
    # weights. Consume the results of source and Kraken execution, never re-time.
    expected = {}
    for bits in PRECISIONS.values():
        row = weights(bits)
        cuts = tuple(x*GRID//sum(row) for x in accumulate(row[:2]))
        for cut in cuts:
            for word in (cut*2048-1, cut*2048):
                # j/M < prefix/total, evaluated by cross multiplication.
                j = word >> 11
                answer = next(i for i, x in enumerate(accumulate(row)) if j*sum(row) < x*GRID)
                expected[cuts, word] = answer
    for line in path.read_text().splitlines():
        r = json.loads(line)
        if r["name"] != "kuno_gen_weighted" or r["frame"][0] != GRID:
            continue
        if len(r["tape"]) != 1 or len(r["buffers"]) != 1:
            raise ValueError("Malformed weighted call")
        key = (tuple(r["buffers"][0]), r["tape"][0])
        if (r["frame"][1] != 0 or r["cursor"] != 1 or r["status"] != 5
                or r["after"] != r["buffers"] or r["fields"] != [expected.pop(key)]):
            raise ValueError(f"Incorrect weighted return at {key}")
    if expected:
        raise ValueError(f"Missing multinomial boundary cases: {expected}")


def model():
    check_lanes()
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(["input", "cdf", "order", "weights", "stored_prefixes", "unit_probability",
                  "unit_reachable", "exact_grid_tickets"])
    for name, bits in PRECISIONS.items():
        for dtype, precision in [(name, bits), ("float32" if bits < 24 else "float64", 24 if bits < 24 else 53)]:
            for order in ("peak-first", "unit-first"):
                m, _, other = weights(bits)
                row = (m, 1, other) if order == "peak-first" else (1, m, other)
                cdf = prepare(row, precision)
                i = row.index(1)
                # The pinned CUDA binary search returns the first prefix >= u.
                # For a nonempty interval the right endpoint is a witness.
                reachable = bisect_left(cdf, cdf[i]) == i
                if reachable != (precision > bits or i == 0):
                    raise ValueError("Unexpected storage boundary")
                cuts = [x*GRID//sum(row) for x in accumulate(row)]
                lo = cuts[i-1] if i else 0
                if bisect_right(cuts, lo) != i or (cuts[i]-lo)*sum(row) != GRID:
                    raise ValueError("Grid does not preserve this interval")
                out.writerow([name, dtype, order, " ".join(map(str, row)), " ".join(map(str, cdf)),
                              str(Fraction(1, sum(row))), int(reachable), cuts[i]-lo])


def device():
    import torch
    if not torch.cuda.is_available():
        raise SystemExit("No CUDA device. Use the default arithmetic check for offline results.")
    print(json.dumps(dict(torch=torch.__version__, revision=torch.version.git_version,
                          cuda=torch.version.cuda, gpu=torch.cuda.get_device_name(),
                          seed=SEED, draws=DRAWS)))
    # The fp32 counterexample expects < 0.01 hits, so a frequency check
    # at this budget is uninformative. Test both orders and promoted inputs.
    for name in ("float16", "bfloat16"):
        if name == "bfloat16" and not torch.cuda.is_bf16_supported():
            print(json.dumps(dict(dtype=name, skipped="bfloat16 unavailable")))
            continue
        m, _, other = weights(PRECISIONS[name])
        for row in [(m, 1, other), (1, m, other)]:
            for dtype in (name, "float32"):
                x = torch.tensor(row, device="cuda", dtype=getattr(torch, dtype))
                gen = torch.Generator(device="cuda").manual_seed(SEED)
                sample = torch.multinomial(x, DRAWS, replacement=True, generator=gen)
                hits = torch.bincount(sample, minlength=3).cpu().tolist()
                print(json.dumps(dict(dtype=dtype, weights=row, counts=hits,
                                      unit_hits=hits[row.index(1)], expected=DRAWS/sum(row))))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--vectors", type=Path, help="also check Kuno's --choices vectors")
    mode.add_argument("--cuda", action="store_true", help="run the separate PyTorch CUDA probe")
    args = parser.parse_args()
    if args.cuda:
        device()
    else:
        if args.vectors:
            verify_kernel(args.vectors)
        model()
