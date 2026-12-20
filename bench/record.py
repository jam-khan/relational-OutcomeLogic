#!/usr/bin/env python3
"""Regenerate the integer draft/target replay data. No model or NumPy needed for replay."""

import argparse
import gzip
import hashlib
import json
from pathlib import Path
import random
import subprocess

import numpy as np

HERE = Path(__file__).resolve().parent
CACHE = HERE.parent / ".lake/build/spec-data"
SOURCE = "https://huggingface.co/karpathy/tinyllamas/resolve/0bd21da7698eaf29a0d7de3992de8a46ef624add"
FILES = {
    "stories15M.bin": "cd590644d963867a2b6e5a1107f51fad663c41d79c149fbecbbb1f95fa81f49a",
    "stories42M.bin": "9f65a1000e17d0bc167dd6332e0ce5119a0222a3d920cead5bce413bfab2ee7b",
}


def softmax(x):
    y = np.exp(x - x.max(axis=-1, keepdims=True))
    return y / y.sum(axis=-1, keepdims=True)


def norm(x, gain):
    return gain * (x / np.sqrt(np.mean(x*x) + np.float32(1e-5)))


def matvec(matrix, x):
    # Keep accumulation order independent of the platform BLAS.
    return np.einsum("ij,j->i", matrix, x, optimize=False)


class Story:
    """One-token forward pass for the tied, full-head, little-endian llama2.c checkpoints."""

    def __init__(self, name, fetch):
        path = CACHE / name
        if not path.exists() and fetch:
            CACHE.mkdir(parents=True, exist_ok=True)
            subprocess.run(["curl", "-fLsS", "--retry", "2", "-o", path, SOURCE + "/" + name],
                           check=True)
        if not path.exists() or hashlib.sha256(path.read_bytes()).hexdigest() != FILES[name]:
            raise ValueError(f"Missing or unrecognized checkpoint {name}. See --fetch")
        with path.open("rb") as f:
            def read(*shape):
                return np.fromfile(f, "<f4", count=np.prod(shape)).reshape(shape)
            d, h, layers, heads, kv, vocab, length = map(int, np.fromfile(f, "<i4", count=7))
            if heads != kv or d % (2 * heads) or vocab != 32000:
                raise ValueError("Unexpected configuration")
            self.emb = read(vocab, d)
            self.att = read(layers, d)
            self.q, self.k, self.v, self.o = (read(layers, d, d) for _ in range(4))
            self.ffn = read(layers, d)
            self.gate, self.down, self.up = read(layers, h, d), read(layers, d, h), read(layers, h, d)
            self.final = read(d)
            size = d // heads
            read(2, length, size // 2)  # Legacy position tables. Compute angles below.
            if f.read(1):
                raise ValueError("Unexpected trailing weights")
        self.freq = np.float32(10000) ** (-np.arange(0, size, 2, dtype=np.float32) / size)
        self.keys = np.empty((layers, heads, length, size), dtype=np.float32)
        self.values = np.empty_like(self.keys)

    def step(self, token, pos):
        x = self.emb[token]
        layers, heads, _, size = self.keys.shape
        sin, cos = np.sin(pos * self.freq), np.cos(pos * self.freq)

        def rotate(y):
            a, b = y.reshape(heads, -1, 2).transpose(2, 0, 1)
            return np.stack((a*cos - b*sin, b*cos + a*sin), axis=-1).reshape(heads, size)

        for l in range(layers):
            z = norm(x, self.att[l])
            query = rotate(matvec(self.q[l], z))
            self.keys[l, :, pos] = rotate(matvec(self.k[l], z))
            self.values[l, :, pos] = (matvec(self.v[l], z)).reshape(heads, size)
            score = np.einsum("hi,hti->ht", query, self.keys[l, :, :pos+1]) / np.sqrt(np.float32(size))
            ctx = np.einsum("ht,hti->hi", softmax(score), self.values[l, :, :pos+1])
            x = x + matvec(self.o[l], ctx.ravel())
            z = norm(x, self.ffn[l])
            a = matvec(self.gate[l], z)
            x = x + matvec(self.down[l], a / (1 + np.exp(-a)) * matvec(self.up[l], z))
        logits = matvec(self.emb, norm(x, self.final))
        if not np.all(np.isfinite(logits)):
            raise ValueError("Nonfinite logits")
        return logits


def quantize(probs, bits):
    scaled = probs * (1 << bits)
    counts = scaled.astype("<u8")
    missing = (1 << bits) - int(counts.sum())
    if not 0 <= missing <= len(counts):
        raise ValueError("Invalid probabilities")
    # Stable descending remainder, with the smaller token id winning ties.
    counts[np.argsort(counts - scaled, kind="stable")[:missing]] += 1
    if int(counts.sum()) != 1 << bits:
        raise ValueError("Lost mass")
    return counts, float(np.abs(counts / (1 << bits) - probs).sum() * 0.5)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fetch", action="store_true", help="Download and check both model files")
    parser.add_argument("--output", type=Path, default=HERE / "results/recovery-data")
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    draft, target = (Story(name, args.fetch) for name in FILES)
    rows = []
    data = bytearray()
    for seed, temp in [(1601, 0.7), (1602, 1.0), (1603, 1.3)]:
        rng, tokens = random.Random(seed), [1]
        fixed, hardest = [], None
        for pos in range(96):
            q, p = [softmax(model.step(tokens[-1], pos).astype(np.float64) / temp)
                    for model in (draft, target)]
            candidate = (float(np.abs(p-q).sum()/2), tokens.copy(), q, p)
            if pos + 1 in (4, 8, 16, 32):
                fixed.append(candidate)
            if pos >= 32 and (hardest is None or candidate[0] > hardest[0]):
                hardest = candidate
            tokens.append(int(np.searchsorted(np.cumsum(p), rng.random(), side="right")))
            if tokens[-1] == 2:
                break
        for tv, prefix, q, p in [*fixed, hardest]:
            for bits in (16, 24, 40):
                a, dq = quantize(q, bits)
                b, dp = quantize(p, bits)
                diff = a.astype(np.int64) - b.astype(np.int64)
                rows.append(dict(seed=seed, temperature=temp, prefix=prefix, stress=len(prefix) > 32, bits=bits,
                                 tv_q=dq, tv_p=dp, original_reject=tv,
                                 reject=int(diff.clip(0).sum()), rejecting_rows=int((diff > 0).sum())))
                data.extend(a.tobytes() + b.tobytes())
    if len(rows) != 45:
        raise ValueError("Incomplete trajectory")
    archive = gzip.compress(bytes(data), compresslevel=6, mtime=0)
    info = dict(source=SOURCE, checkpoints=FILES, numpy=np.__version__, vocab=32000,
                format="row-major pairs of 32000 little-endian u64 counts, draft then target",
                sha256=hashlib.sha256(archive).hexdigest(), rows=rows)
    (args.output / "counts.bin.gz").write_bytes(archive)
    (args.output / "inputs.json").write_text(json.dumps(info, indent=2) + "\n")
    print(f"Recorded {len(rows)} pairs, {len(archive)} compressed bytes")


if __name__ == "__main__":
    main()
