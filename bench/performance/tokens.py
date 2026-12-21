#!/usr/bin/env python3
"""Build, time and replay the llama.cpp token-only application."""

import argparse
import csv
from fractions import Fraction
import gzip
from hashlib import sha256
from itertools import accumulate, product
import json
import math
import os
from pathlib import Path
import platform
from statistics import median
from struct import pack, unpack
import subprocess
import sys

from paths import BUILD, HERE

WORK = BUILD / "llama"
REVISION = "18e1bd7e513971330432b4d0f5b217cf5237dbc1"
MODEL = "66967fbece6dbe97886593fdbb73589584927e29119ec31f08090732d1861739"
ARMS = ("llama", "pruned", "direct", "cpp", "kuno")
CONFIGS = ("top40", "nucleus", "full")
STEPS = 64
GRID = 1 << 53


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def build(assets):
    import choices
    lib = assets / "llamabuild/bin"
    src = assets / "llama.cpp"
    revision = subprocess.check_output(["git", "-C", src, "rev-parse", "HEAD"], text=True).strip()
    if revision != REVISION or digest(assets/"model.gguf") != MODEL:
        raise ValueError("Expected the pinned llama.cpp revision and TinyStories model")
    subprocess.run(["git", "-C", src, "diff", "--exit-code", "HEAD"], check=True)
    choices.WORK.mkdir(parents=True, exist_ok=True)
    obj, plans = choices.kernels()
    flags = ["-O3", "-std=c++17", "-Wall", "-Wextra", "-Werror"]
    subprocess.run(["clang++", *flags, "-iquote", BUILD, "-isystem", src/"include",
                    "-isystem", src/"ggml/include", HERE/"tokens.cpp", obj,
                    "-L", lib, "-Wl,-rpath,"+str(lib), "-lllama", "-o", WORK/"tokens"], check=True)
    suffix = "dylib" if sys.platform == "darwin" else "so"
    return dict(revision=revision, model_sha256=MODEL, vocab=32000, steps=STEPS, prompts=3,
                platform=platform.platform(), machine=platform.machine(), flags=flags,
                compiler=subprocess.check_output(["clang++", "--version"], text=True).splitlines()[0],
                library_sha256=digest(lib/f"libllama.{suffix}"), client_sha256=digest(HERE/"tokens.cpp"),
                object_sha256=digest(obj), schedule=plans[0]["name"], threads=1, warmups=2)


def collect(args):
    if min(args.groups, args.rounds) < 1:
        raise ValueError("Expected positive group and round counts")
    WORK.mkdir(parents=True, exist_ok=True)
    assets = args.assets.resolve()
    info = build(assets)
    out = args.output
    out.mkdir(parents=True, exist_ok=True)
    info.update(cpu=args.cpu, groups=args.groups, rounds=args.rounds)
    env = dict(os.environ, OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1", VECLIB_MAXIMUM_THREADS="1")
    for g in range(args.groups):
        group = WORK/f"group-{g}"
        group.mkdir(exist_ok=True)
        with (group/"model.log").open("w") as log:
            subprocess.run([WORK/"tokens", assets/"model.gguf", str(args.rounds), str(g), group],
                           check=True, stderr=log, env=env)
        cases = (group/"cases.csv").read_bytes()
        if g == 0:
            (out/"cases.csv").write_bytes(cases)
        elif cases != (out/"cases.csv").read_bytes():
            raise ValueError("Inconsistent top-p examples")
        print(f"Completed process {g+1}/{args.groups}", flush=True)
    for name in ("audit", "trials"):
        with gzip.open(out/f"{name}.csv.gz", "wt") as f:
            for g in range(args.groups):
                with (WORK/f"group-{g}/{name}.csv").open() as part:
                    header = next(part)
                    if g == 0:
                        f.write("group,"+header)
                    for line in part:
                        f.write(f"{g},"+line)
    info["sha256"] = {p: digest(out/p) for p in ("audit.csv.gz", "trials.csv.gz", "cases.csv")}
    (out/"run.json").write_text(json.dumps(info, indent=2)+"\n")
    report(out)


def f32(x):
    return unpack("f", pack("f", float(x)))[0]


def exact(weights, p):
    """Shortest nucleus using exact ratios of the recorded binary32 weights."""
    if len(weights) != 40 or weights[0] != 1 or min(weights) < 0 or weights != sorted(weights, reverse=True):
        raise ValueError("Invalid ranked probabilities")
    sums = list(accumulate(map(Fraction, weights)))
    target = Fraction(f32(p))*sums[-1]
    return next(i+1 for i, x in enumerate(sums) if x >= target)


def examples(folder):
    with (folder/"cases.csv").open() as src:
        rows = list(csv.DictReader(src))
    if len(rows) != 4:
        raise ValueError("Incomplete top-p probes")
    for r, (p, peak) in zip(rows, product((.95, .999999), (0, 39))):
        w, tail = (float.fromhex(r[key]) for key in ("second_weight", "tail_weight"))
        expected = exact([1., w] + [tail]*38, p)
        second = -2.94445 if p == .95 else -17
        if (f32(r["p"]) != f32(p) or int(r["peak"]) != peak or f32(r["runner_up"]) != f32(second)
                or int(r["grid"]) != expected or int(r["reference"]) != expected
                or expected != (2 if p == .95 else 16) or not 1 <= int(r["llama"]) <= 40
                or not math.isclose(float(r["second_retained"]), w/(1+w+(expected-2)*tail))):
            raise ValueError(f"Invalid top-p example {r}")


def audit(folder, groups):
    expected = set(product(range(groups), CONFIGS, range(3), range(STEPS)))
    counts = {c: [0]*5 for c in CONFIGS}
    with gzip.open(folder/"audit.csv.gz", "rt") as src:
        for r in csv.DictReader(src):
            c = r["config"]
            expected.remove((int(r["group"]), c, int(r["prompt"]), int(r["step"])))
            stock, opt = int(r["llama_size"]), int(r["kuno_size"])
            word, rank = int(r["word"]), int(r["rank"])
            if not (0 <= rank < opt and 0 <= word < 2**64 and r["fallback"] in ("0", "1")):
                raise ValueError("Invalid recorded draw")
            if c == "nucleus":
                weights = [float.fromhex(w) for w in r["weights"].split()]
                n = exact(weights, .95)
                # Replay the binary64 prefix computation in order, independently
                # checking the mathematical strict crossing at the archived ticket.
                sums = list(accumulate(weights))
                kept = next(i+1 for i, x in enumerate(sums) if x >= f32(.95)*sums[-1])
                unit = Fraction(word >> 11, GRID)
                first = next(i for i, x in enumerate(sums[:kept]) if unit < Fraction(x/sums[kept-1]))
                if (opt, rank) != (kept, first) or not 1 <= stock <= 40:
                    raise ValueError("Wrong support or draw in model trace")
            else:
                n = 40 if c == "top40" else 32000
                if stock != n or opt != n or r["weights"]:
                    raise ValueError("Unexpected candidate count")
            stats = counts[c]
            stats[0] += 1
            stats[1] += stock != n
            stats[2] += opt != n
            stats[3] += r["llama_id"] != r["kuno_id"]
            stats[4] += int(r["fallback"])
    if expected:
        raise ValueError("Incomplete logit audit")
    return counts


def read_trials(folder, info):
    trials = {}
    with gzip.open(folder/"trials.csv.gz", "rt") as src:
        for r in csv.DictReader(src):
            c, stage, arm = r["config"], r["stage"], r["method"]
            group, prompt, rnd = (int(r[k]) for k in ("group", "prompt", "round"))
            seed = group*100000 + prompt*10000 + CONFIGS.index(c)*1000 + 141+rnd
            ids = tuple(map(int, r["ids"].split()))
            us = float(r["us"])
            if (int(r["seed"]) != seed or len(ids) != STEPS or not 0 <= min(ids) <= max(ids) < 32000
                    or not 0 < us < math.inf or not 0 <= int(r["fallbacks"]) <= STEPS):
                raise ValueError("Malformed trial")
            key = (c, stage, group, prompt, rnd)
            arms = trials.setdefault(key, {})
            if arm in arms:
                raise ValueError("Duplicate trial")
            arms[arm] = (us, int(r["order"]), ids)
    return trials


def report(folder):
    info = json.loads((folder/"run.json").read_text())
    groups, rounds = info["groups"], info["rounds"]
    if (info["revision"] != REVISION or info["model_sha256"] != MODEL or info["vocab"] != 32000
            or info["steps"] != STEPS or info["prompts"] != 3 or min(groups, rounds) < 1
            or info["threads"] != 1 or info["warmups"] != 2):
        raise ValueError("Unexpected workload")
    for name in ("audit.csv.gz", "trials.csv.gz", "cases.csv"):
        if digest(folder/name) != info["sha256"][name]:
            raise ValueError("Modified archive: "+name)
    examples(folder)
    diagnostics = audit(folder, groups)
    trials = read_trials(folder, info)
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(["config", "stage", "pairs", *[m+"_us" for m in ARMS], "llama_over_kuno",
                  "group_min", "group_max", "cpp_over_kuno", "llama_over_pruned", "llama_over_direct",
                  "llama_tokens_s", "kuno_tokens_s", "compared_ids", "different_ids", "trace_rows",
                  "llama_support_errors", "kuno_support_errors", "trace_different_ids", "trace_fallbacks"])
    for c, stage in product(CONFIGS, ("sample", "decode")):
        names = ("llama", "cpp", "kuno") if c == "full" else ARMS
        times = {a: [[] for _ in range(groups)] for a in names}
        mismatch = 0
        for g, prompt, r in product(range(groups), range(3), range(rounds)):
            arms = trials.pop((c, stage, g, prompt, r))
            if set(arms) != set(names) or sorted(v[1] for v in arms.values()) != list(range(len(names))):
                raise ValueError("Incomplete pairing")
            if (arms["cpp"][2] != arms["kuno"][2] or
                    (c != "full" and (arms["pruned"][2] != arms["llama"][2]
                                      or arms["direct"][2] != arms["kuno"][2]))):
                raise ValueError("Pruning or integer lookup changed the paired output")
            mismatch += sum(x != y for x, y in zip(arms["llama"][2], arms["kuno"][2]))
            for a in names:
                times[a][g].append(arms[a][0])
        med = {a: median(t for group in ts for t in group) for a, ts in times.items()}
        ratios = [median(x)/median(y) for x, y in zip(times["llama"], times["kuno"])]
        pairs = groups*3*rounds
        out.writerow([c, stage, pairs, *[round(med[a], 6) if a in med else "" for a in ARMS],
                      round(med["llama"]/med["kuno"], 6), round(min(ratios), 6), round(max(ratios), 6),
                      round(med["cpp"]/med["kuno"], 6),
                      *[round(med["llama"]/med[a], 6) if a in med else "" for a in ("pruned", "direct")],
                      *[round(1e6/med[a], 3) if stage == "decode" else "" for a in ("llama", "kuno")],
                      pairs*STEPS, mismatch, *(diagnostics[c] if stage == "sample" else [""]*5)])
    if trials:
        raise ValueError("Unexpected trials")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--assets", type=Path, default=BUILD/"apps")
    parser.add_argument("--output", type=Path, default=WORK/"results")
    parser.add_argument("--cpu", default=platform.machine())
    parser.add_argument("--groups", type=int, default=3)
    parser.add_argument("--rounds", type=int, default=9)
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    if args.report:
        report(args.report)
    else:
        collect(args)
