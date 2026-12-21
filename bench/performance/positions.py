"""Generated position samplers and matched controls for application benchmarks."""

import ctypes as ct
import platform
import subprocess
import sys

from paths import BUILD, HERE, ROOT
from schedules import GATE

WORK = BUILD / "positions"
METHODS = ("Reservoir", "Scan", "Bitmap", "Partial")


def plans(shapes):
    """Ask the Lean selector once at query planning time for each static shape."""
    requests = sorted(set(shapes))
    lines = "".join(f"{n} {k} {max(65 + n//64, n-k)}\n" for n, k in requests)
    answers = subprocess.check_output([*GATE, "--select"], input=lines, cwd=ROOT, text=True)
    if len(answers.splitlines()) != len(requests):
        raise ValueError("Missing Lean choices")
    result = {}
    for pair, line in zip(requests, answers.splitlines()):
        method, extra = line.split()
        result[pair] = (method, int(extra))
    return result


def build():
    import subsets
    from upstream import digest
    WORK.mkdir(exist_ok=True, parents=True)
    subsets.WORK.mkdir(exist_ok=True, parents=True)
    obj, recipes = subsets.kernels()
    flags = ["-O3", "-Wall", "-Wextra", "-Werror", "-std=c++17", "-fPIC",
             "-dynamiclib" if sys.platform == "darwin" else "-shared"]
    subprocess.run(["clang++", *flags, "-iquote", BUILD, HERE/"positions.cpp", obj,
                    "-o", WORK/"ids.so"], check=True)
    return dict(schedule=recipes[0]["name"], flags=flags, object_sha256=digest(obj),
                compiler=subprocess.check_output(["clang++", "--version"], text=True).splitlines()[0])


def native():
    fn = ct.CDLL(str(WORK/"ids.so")).draw_ids
    w = ct.c_uint64
    fn.argtypes = [ct.c_int, ct.c_int, w, w, w, ct.c_void_p, w]
    fn.restype = w
    return fn


def indices(fn, arm, n, k, seed, plan):
    import numpy as np
    if arm == "numpy":
        return np.random.default_rng(seed).choice(n, k, replace=False, shuffle=False), None
    method, extra = plan
    a = np.empty(k + extra, dtype=np.int64)
    words = fn(arm == "kuno", METHODS.index(method), n, k, seed, a.ctypes.data, len(a))
    if words == 2**64 - 1:
        raise ValueError("Unexpected kernel reply")
    return (a[n-k:] if method == "Partial" else a[:k]), words
