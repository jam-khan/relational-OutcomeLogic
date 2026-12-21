#!/usr/bin/env python3
"""Uniform directed negative edges and PyG link reconstruction on CPU."""

import argparse
from collections import defaultdict
import csv
import gzip
import itertools
import json
import multiprocessing
from pathlib import Path
import platform
import random
from statistics import median
import sys
import time

from paths import BUILD
import positions

WORK = BUILD / "graph"
MASK_LIMIT = 64 * 1024**2
FIRST_SEED = 18020
INPUTS = {
    "email": "4b47acdb80197b085fe63c819c357ae488131ee904ed93d1b219a68b0f9e245f",
    "wiki": "7d3e53626e14b8b09fb3b396bece9d481ad606bd64ceab066349ff57d4ada7fc",
    "dblp": "9eb0bd30312ddd04e2624f7c36c0983a2e99b116f0385be5a7fce6d6170f4cb3",
}
SIZES = {"email": (1005, 25571), "wiki": (7115, 103689), "dblp": (317080, 1049866)}
DENSITIES = (0, 100, 5000, 9000, 9900, 9990, 9999)
FIELDS = ("graph", "task", "k", "round", "seed", "order", "arm", "setup_ns",
          "rank_ns", "sample_ns", "total_ns", "words", "returned")


def decode(n, codes):
    """Unpack the row-major off-diagonal universe to a PyG [2,k] edge index."""
    import numpy as np
    import torch
    if not codes.size:
        return torch.empty((2, 0), dtype=torch.long)
    src, dst = np.divmod(codes, n - 1)
    dst += dst >= src
    return torch.from_numpy(np.stack((src, dst)))


class Complement:
    """A snapshot of the absent edges, indexed by rank. Rebuild after mutation."""

    def __init__(self, n, edges):
        import numpy as np
        import torch
        if (edges.device.type != "cpu" or edges.dtype != torch.long or
                edges.ndim != 2 or edges.size(0) != 2 or n < 0 or n*(n-1) >= 2**63):
            raise ValueError("Expected a CPU [2,E] int64 tensor and a representable universe")
        a = edges.numpy()
        if a.size and (a.min() < 0 or a.max() >= n):
            raise ValueError("Vertex outside the graph")
        self.n = n
        size = n*(n-1)
        u, v = a
        ids = u*(n-1) + v - (v > u)
        if np.any(u == v):
            ids = ids[u != v]
        # A dense input already occupies space proportional to the universe.
        self.dense = size <= MASK_LIMIT and 2*len(ids) >= size
        if self.dense:
            mask = np.ones(size, dtype=np.bool_)
            mask[ids] = False
            self.index = np.flatnonzero(mask)
            self.count = len(self.index)
        else:
            ids.sort()
            if len(ids) > 1 and np.any(ids[1:] == ids[:-1]):
                ids = ids[np.r_[True, ids[1:] != ids[:-1]]]
            self.index = ids
            self.count = size - len(self.index)
            self.index -= np.arange(len(self.index), dtype=np.int64)

    def edges(self, ranks):
        import numpy as np
        if self.dense:
            codes = self.index[ranks]
        else:
            # For forbidden code b[i], b[i]-i positions below it are legal.
            codes = ranks + np.searchsorted(self.index, ranks, side="right")
        return decode(self.n, codes)

    def draw(self, fn, k, seed, plan, arm="kuno"):
        if not 0 <= k <= self.count:
            raise ValueError("More negatives requested than available")
        ranks, words = positions.indices(fn, arm, self.count, k, seed, plan)
        return self.edges(ranks), words


def datasets(folder):
    import numpy as np
    import torch
    from upstream import digest
    for name, sha in INPUTS.items():
        path = folder / (name + ".gz")
        if digest(path) != sha:
            raise ValueError(f"Unexpected {name} data")
        pairs = np.loadtxt(path, dtype=np.int64)
        nodes, ids = np.unique(pairs, return_inverse=True)
        n = len(nodes)
        if (n, len(pairs)) != SIZES[name]:
            raise ValueError(f"Unexpected {name} graph size")
        ids = ids.reshape(-1, 2)
        if name == "dblp":
            ids = np.concatenate((ids, ids[:, ::-1]))
        yield name, n, torch.from_numpy(ids.T.copy())
    n = 512
    perm = np.random.default_rng(1802).permutation(n*(n-1))
    for bp in DENSITIES:
        yield f"synth-{bp}", n, decode(n, perm[:len(perm)*bp//10000])


def workloads(name, count, positive):
    if name == "dblp":
        return [("sample", k) for k in (128, 1024, 4096, 8192)]
    if name in INPUTS:
        return [("sample", k) for k in (128, 1024, 10000, positive)] + [("loss", positive)]
    counts = {k for k in (128, 1024, 8192) if k <= count}
    if count < 30000:
        counts.update((1, count//2, count*95//100))
    return [("sample", k) for k in sorted(counts)]


def memory(folder, target):
    """Measure the Python/NumPy allocations for index construction in isolation."""
    import tracemalloc
    target.mkdir(parents=True, exist_ok=True)
    with (target/"memory.csv").open("w", newline="") as stream:
        writer = csv.writer(stream, lineterminator="\n")
        writer.writerow(["graph", "input_bytes", "index_bytes", "build_peak_bytes", "dense_mask_bytes"])
        for name, n, edge in datasets(folder):
            peaks = []
            for _ in range(3):
                tracemalloc.start()
                try:
                    index = Complement(n, edge)
                    peaks.append(tracemalloc.get_traced_memory()[1])
                finally:
                    tracemalloc.stop()
                retained = index.index.nbytes
                del index
            if min(peaks) < retained:
                raise RuntimeError("NumPy allocator did not report the index to tracemalloc")
            writer.writerow([name, edge.numel()*edge.element_size(), retained, median(peaks), n*(n-1)])


def strategies(pairs):
    # For DBLP a bitmap alone would exceed 11 GiB. Use the verified linear
    # Floyd kernel for bounded mini-batches, with no population-sized array.
    small = [(n, k) for n, k in pairs if n <= MASK_LIMIT]
    plans = positions.plans(small)
    for n, k in pairs:
        if n > MASK_LIMIT:
            if k > 8192:
                raise ValueError("No sparse plan benchmarked at this batch size")
            plans[n, k] = ("Scan", 0)
    return plans


def oracle(n, edges):
    """Independent full-matrix numbering, including the diagonal."""
    import numpy as np
    src, dst = edges.numpy()
    return np.unique(src * n + dst)


def validate(n, blocked, k, result):
    import numpy as np
    import torch
    if result.dtype != torch.long or result.shape != (2, k):
        raise ValueError(f"Expected {k} edges, got {tuple(result.shape)}")
    u, v = result.numpy()
    if (np.any(u == v) or np.any(u < 0) or np.any(v < 0) or
            np.any(u >= n) or np.any(v >= n)):
        raise ValueError("Loop or invalid vertex")
    codes = u*n + v
    if np.unique(codes).size != k:
        raise ValueError("Repeated negative edge")
    # Avoid allocating a boolean table on the DBLP universe.
    j = np.searchsorted(blocked, codes)
    inside = j < len(blocked)
    if np.any(blocked[j[inside]] == codes[inside]):
        raise ValueError("Selected a positive edge")


def check(fn):
    import numpy as np
    import torch
    graphs = 0
    for n in range(5):
        pairs = list(itertools.permutations(range(n), 2))
        for mask in range(1 << len(pairs)):
            seen = [p for i, p in enumerate(pairs) if mask >> i & 1]
            expected = [p for p in pairs if p not in seen]
            data = seen + seen[:2] + [(i, i) for i in range(n)]
            edge = torch.tensor(data, dtype=torch.long).reshape(-1, 2).T
            index = Complement(n, edge)
            got = index.edges(np.arange(index.count, dtype=np.int64)).T.tolist()
            if got != [list(p) for p in expected]:
                raise ValueError(f"Complement mismatch on {n} vertices, mask {mask}")
            graphs += 1
    sample = torch.tensor([[0, 0, 1, 3], [1, 1, 1, 0]])
    for invalid in (-1, 5):
        try:
            Complement(5, torch.tensor([[invalid], [1]]))
        except ValueError:
            continue
        raise ValueError("Invalid vertex accepted")
    index = Complement(20, sample)
    for k in (-1, index.count+1):
        try:
            index.draw(fn, k, 0, None)
        except ValueError:
            continue
        raise ValueError("Invalid count accepted")
    sizes = [0, 1, 8, 80, index.count-1, index.count]
    choices = strategies([(index.count, k) for k in sizes] + [(0, 0)])
    for k in sizes:
        for seed in range(10):
            plan = choices[index.count, k]
            result, words = index.draw(fn, k, seed, plan)
            ref, used = index.draw(fn, k, seed, plan, "cpp")
            if not torch.equal(result, ref) or words != used:
                raise ValueError("Generated kernel and C++ disagree")
            validate(20, oracle(20, sample), k, result)
    empty = Complement(1, torch.tensor([[0], [0]]))
    result, _ = empty.draw(fn, 0, 0, choices[0, 0])
    validate(1, oracle(1, torch.tensor([[0], [0]])), 0, result)
    print(f"Checked {graphs} directed graphs, duplicate inputs, loops and all kernel plans")


def audit(fn, folder):
    """Probe cardinality and support separately from the timed runs."""
    import numpy as np
    import torch
    from torch_geometric.utils import negative_sampling
    import torch_geometric
    edge = torch.tensor([[0], [1]])
    cases = [("omit", 4, edge, 10), ("duplicate", 4, edge.repeat(1, 12), 2),
             ("retry", 16, decode(16, np.arange(216)), 1)]
    plans = strategies([(11, 10), (11, 2), (24, 1)])
    with (folder/"audit.csv").open("w", newline="") as dest:
        writer = csv.writer(dest, lineterminator="\n")
        writer.writerow(["pyg", "case", "arm", "seed", "returned", "omitted"])
        for case, n, edges, k in cases:
            index = Complement(n, edges)
            blocked = oracle(n, edges)
            for arm in ("sparse", "dense", "kuno"):
                for seed in range(512):
                    random.seed(seed)
                    if arm == "kuno":
                        result, _ = index.draw(fn, k, seed, plans[index.count, k])
                    else:
                        result = negative_sampling(edges, n, k, method=arm)
                    got = result.size(1)
                    validate(n, blocked, got, result)
                    if got > k or (arm == "kuno" and got != k):
                        raise ValueError("Wrong cardinality")
                    missing = ""
                    if case == "omit":
                        candidates = set(itertools.permutations(range(n), 2)) - {(0, 1)}
                        omitted = candidates - set(map(tuple, result.T.tolist()))
                        missing = " ".join(f"{u}-{v}" for u, v in sorted(omitted))
                    writer.writerow([torch_geometric.__version__, case, arm, seed, got, missing])


def arms(n):
    baseline = ["sparse"] if n*(n-1) > MASK_LIMIT else ["sparse", "dense"]
    return [*baseline, "cold", "kuno", "cpp", "numpy"]


def train(writer, fn, graph, plan, rng):
    """Time ten full-batch updates on a fixed graph, including one index build."""
    import torch
    from torch_geometric.nn import GAE, GCNConv
    from torch_geometric.utils import negative_sampling
    name, n, edge, _, blocked = graph
    k = edge.size(1)
    features = torch.randn(n, 32)
    for r in range(-1, 3):
        seed = rng.randrange(2**32)
        order = ["sparse", "dense", "kuno", "cpp", "numpy"]
        rng.shuffle(order)
        for i, arm in enumerate(order):
            torch.manual_seed(seed)
            random.seed(seed)
            model = GAE(GCNConv(32, 16, cached=True))
            optimizer = torch.optim.SGD(model.parameters(), lr=0.01)
            replies = []
            start = time.perf_counter_ns()
            index = None if arm in ("sparse", "dense") else Complement(n, edge)
            prep = time.perf_counter_ns() - start if index is not None else 0
            for epoch in range(10):
                optimizer.zero_grad(set_to_none=True)
                z = model.encode(features, edge)
                if index is None:
                    neg = negative_sampling(edge, n, k, method=arm)
                else:
                    neg, _ = index.draw(fn, k, seed + epoch, plan, arm)
                loss = model.recon_loss(z, edge, neg)
                loss.backward()
                optimizer.step()
                replies.append(neg)
            elapsed = time.perf_counter_ns() - start
            if not torch.isfinite(loss) or not all(torch.isfinite(p).all() for p in model.parameters()):
                raise ValueError("Nonfinite training run")
            for result in replies:
                validate(n, blocked, k, result)
            if r >= 0:
                writer.writerow([name, "train10", k, r, seed, i, arm, prep, "", "", elapsed, "", k])
    print(f"{name} train10 {k} {plan[0]}", flush=True)


def measure(writer, fn, graph, task, k, plan, rng, rounds):
    import torch
    from torch_geometric.nn import GAE
    from torch_geometric.utils import negative_sampling
    name, n, edge, cached, blocked = graph
    if task == "loss":
        model = GAE(torch.nn.Identity())
        z = (0.1 * torch.randn(n, 32)).requires_grad_()
    for r in range(-1, rounds):
        seed = rng.randrange(2**32)
        order = arms(n)
        rng.shuffle(order)
        generated = {}
        for i, arm in enumerate(order):
            random.seed(seed)
            if task == "loss":
                z.grad = None
            used = None
            prep = draw = 0
            start = time.perf_counter_ns()
            if arm in ("sparse", "dense"):
                result = negative_sampling(edge, n, k, method=arm)
            else:
                index = Complement(n, edge) if arm == "cold" else cached
                mid = time.perf_counter_ns()
                if arm == "cold":
                    prep = mid - start
                ranks, used = positions.indices(fn, "kuno" if arm == "cold" else arm,
                                                index.count, k, seed, plan)
                draw = time.perf_counter_ns() - mid
                result = index.edges(ranks)
                del ranks, index
            sample = time.perf_counter_ns()
            if task == "loss":
                loss = model.recon_loss(z, edge, result)
                loss.backward()
                end = time.perf_counter_ns()
                if not torch.isfinite(loss) or not torch.isfinite(z.grad).all():
                    raise ValueError("Invalid reconstruction loss or gradient")
                del loss
            else:
                end = sample
            got = result.size(1)
            validate(n, blocked, got, result)
            if got > k or (got != k and arm not in ("sparse", "dense")):
                raise ValueError("Invalid output count")
            if used is not None:
                generated[arm] = (result, used)
            if r >= 0:
                writer.writerow([name, task, k, r, seed, i, arm, prep, draw, sample-start,
                                 end-start, used, got])
            del result
        ref, words = generated["cpp"]
        for arm in ("cold", "kuno"):
            result, used = generated[arm]
            if used != words or not torch.equal(ref, result):
                raise ValueError(f"{name} {arm} disagrees with C++ at seed {seed}")
    print(f"{name} {task} {k} {plan[0]}", flush=True)


def run_batch(args, batch, choices):
    import torch
    torch.set_num_threads(1)
    torch.set_num_interop_threads(1)
    fn = positions.native()
    rng = random.Random(FIRST_SEED + batch)
    torch.manual_seed(FIRST_SEED + batch)
    with gzip.open(args.output/f"batch-{batch+1}.csv.gz", "wt", newline="") as stream:
        writer = csv.writer(stream)
        writer.writerow(FIELDS)
        for name, n, edge in datasets(args.inputs):
            index, blocked = Complement(n, edge), oracle(n, edge)
            graph = name, n, edge, index, blocked
            jobs = workloads(name, index.count, edge.size(1))
            rng.shuffle(jobs)
            for task, k in jobs:
                measure(writer, fn, graph, task, k, choices[index.count, k], rng, args.rounds)
                stream.flush()
            if name in ("email", "wiki"):
                train(writer, fn, graph, choices[index.count, edge.size(1)], rng)
            del index, blocked, edge, graph


def collect(args):
    import torch
    import torch_geometric
    import numpy as np
    from upstream import digest
    torch.set_num_threads(1)
    torch.set_num_interop_threads(1)
    if args.batches <= 0 or args.rounds <= 0:
        raise ValueError("Expected positive batch and round counts")
    target = args.output
    target.mkdir(parents=True, exist_ok=True)
    info = positions.build()
    fn = positions.native()
    check(fn)
    audit(fn, target)
    if args.check:
        return
    tables, pairs = {}, []
    for name, n, edge in datasets(args.inputs):
        c = Complement(n, edge)
        tables[name] = dict(vertices=n, edges=edge.size(1), eligible=c.count,
                            layout="explicit" if c.dense else "gaps", index_bytes=c.index.nbytes)
        pairs.extend((c.count, k) for _, k in workloads(name, c.count, edge.size(1)))
        del edge, c
    choices = strategies(pairs)
    info.update(torch=torch.__version__, pyg=torch_geometric.__version__, numpy=np.__version__,
                system=platform.platform(), python=platform.python_version(), cpu=args.cpu,
                threads=1, inputs=INPUTS, tables=tables, batches=args.batches, rounds=args.rounds,
                first_seed=FIRST_SEED, plans={f"{n}/{k}": list(v) for (n, k), v in choices.items()},
                pyg_source=digest(Path(torch_geometric.__file__).parent/"utils"/"_negative_sampling.py"))
    (target/"run.json").write_text(json.dumps(info, indent=2) + "\n")
    for batch in range(args.batches):
        worker = multiprocessing.get_context("spawn").Process(target=run_batch,
                                                              args=(args, batch, choices))
        worker.start()
        worker.join()
        if worker.exitcode:
            raise RuntimeError(f"Batch {batch+1} failed")


def read_batch(path, info):
    """Recover the expected paired trials and reject missing or mismatched measurements."""
    trials = {}
    with gzip.open(path, "rt", newline="") as f:
        reader = csv.DictReader(f)
        if reader.fieldnames != list(FIELDS):
            raise ValueError(f"{path}: unexpected columns")
        for rec in reader:
            row = {q: int(v) if v and q not in ("graph", "task", "arm") else v
                   for q, v in rec.items()}
            key = row["graph"], row["task"], row["k"], row["round"], row["arm"]
            if key in trials:
                raise ValueError(f"{path}: repeated observation {key}")
            trials[key] = row
    groups = defaultdict(list)
    for name, graph in info["tables"].items():
        n, count = graph["vertices"], graph["eligible"]
        if not 0 <= count <= n*(n-1) or graph["index_bytes"] != 8*(
                count if graph["layout"] == "explicit" else n*(n-1)-count):
            raise ValueError(f"Invalid complement size for {name}")
        jobs = workloads(name, count, graph["edges"])
        if name in ("email", "wiki"):
            jobs.append(("train10", graph["edges"]))
        for task, k in jobs:
            train_run = task == "train10"
            methods = [arm for arm in arms(n) if arm != "cold" or not train_run]
            for r in range(3 if train_run else info["rounds"]):
                pair = {a: trials.pop((name, task, k, r, a)) for a in methods}
                if (len({x["seed"] for x in pair.values()}) != 1 or
                        sorted(x["order"] for x in pair.values()) != list(range(len(methods)))):
                    raise ValueError(f"{path}: broken pairing at {name}/{k}")
                for arm, row in pair.items():
                    setup = arm == "cold" or (train_run and arm not in ("sparse", "dense"))
                    if (not 0 <= row["setup_ns"] < row["total_ns"] or
                            (row["setup_ns"] > 0) != setup or not 0 <= row["returned"] <= k or
                            (row["returned"] != k and (train_run or arm not in ("sparse", "dense")))):
                        raise ValueError(f"{path}: invalid measurement {row}")
                    if not train_run and not (row["setup_ns"] + row["rank_ns"] < row["sample_ns"]
                                              <= row["total_ns"]):
                        raise ValueError(f"{path}: invalid time breakdown")
                if not train_run:
                    method, _ = info["plans"][f"{count}/{k}"]
                    words = {pair[a]["words"] for a in ("kuno", "cold", "cpp")}
                    if len(words) != 1 or min(words) < (count-k if method == "Reservoir" else k):
                        raise ValueError(f"{path}: inconsistent tape consumption")
                groups[name, task, k].append(pair)
    if trials:
        raise ValueError(f"{path}: unexpected trials")
    return groups


def check_audit(folder, version):
    with (folder/"audit.csv").open() as stream:
        rows = list(csv.DictReader(stream))
    counts = {"omit": 10, "duplicate": 2, "retry": 1}
    eligible = {f"{i}-{j}" for i, j in itertools.permutations(range(4), 2)} - {"0-1"}
    expected = set(itertools.product(counts, ("sparse", "dense", "kuno"), range(512)))
    for row in rows:
        case, arm = row["case"], row["arm"]
        expected.remove((case, arm, int(row["seed"])))
        got = int(row["returned"])
        omitted = row["omitted"].split()
        if (row["pyg"] != version or not 0 <= got <= counts[case]
                or (arm == "kuno" and got != counts[case])
                or len(omitted) != (len(eligible) - got if case == "omit" else 0)
                or len(set(omitted)) != len(omitted) or not set(omitted) <= eligible):
            raise ValueError(f"Invalid audit row {row}")
    if expected:
        raise ValueError("Missing audit observations")


def check_memory(path, tables):
    """Cross-check the independent allocation profile against the timed graphs."""
    remaining = set(tables)
    with path.open() as stream:
        for row in csv.DictReader(stream):
            name = row["graph"]
            remaining.remove(name)
            table = tables[name]
            n = table["vertices"]
            if (int(row["input_bytes"]) != 16 * table["edges"]
                    or int(row["index_bytes"]) != table["index_bytes"]
                    or int(row["build_peak_bytes"]) < table["index_bytes"]
                    or int(row["dense_mask_bytes"]) != n * (n - 1)):
                raise ValueError(f"Inconsistent allocation profile for {name}")
    if remaining:
        raise ValueError(f"Missing allocation profiles for {sorted(remaining)}")


def report(folder):
    """Regenerate per-workload summaries using the standard library only."""
    info = json.loads((folder/"run.json").read_text())
    if info["inputs"] != INPUTS or set(info["tables"]) != set(INPUTS) | {
            f"synth-{bp}" for bp in DENSITIES}:
        raise ValueError("Unexpected dataset selection")
    check_audit(folder, info["pyg"])
    if (folder/"memory.csv").exists():
        check_memory(folder/"memory.csv", info["tables"])
    batches = [read_batch(folder/f"batch-{j+1}.csv.gz", info) for j in range(info["batches"])]
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["graph", "task", "k", "eligible", "layout", "index_bytes", "method",
                     "scratch_words", "random_words", "rounds", "comparison", "short_sparse",
                     "short_dense", "sparse_ms", "dense_ms", "cpp_ms", "numpy_ms", "kuno_ms",
                     "cold_ms", "setup_ms", "rank_ms", "kuno_sample_ms", "million_edges_s",
                     "best_pyg", "speedup", "batch_min", "batch_max", "cold_speedup",
                     "ten_call_speedup", "break_even_calls", "cpp_over_kuno", "numpy_over_kuno"])
    for key in batches[0]:
        name, task, k = key
        g = info["tables"][name]
        count, n = g["eligible"], g["vertices"]
        method, scratch = info["plans"][f"{count}/{k}"]
        pairs = [p for b in batches for p in b[key]]
        train_run = task == "train10"

        def med(arm, field="total_ns", group=pairs):
            return median(p[arm][field] for p in group)

        def ms(val):
            return round(val/1e6, 6) if val is not None else ""

        pyg = [a for a in ("sparse", "dense") if a in pairs[0]]
        best = min(pyg, key=med)
        base, kuno = med(best), med("kuno")
        ratios = [med(best, group=b[key])/med("kuno", group=b[key]) for b in batches]
        short = {a: sum(p[a]["returned"] < k for p in pairs) for a in pyg}
        # At saturation PyG proposes the ordered universe, then truncates it.
        universe = n*(n-1)
        saturated = int(1.1*k/(1. - (universe-count)/universe)) >= universe and k < count
        status = "short" if any(short.values()) else "prefix" if saturated else "complete"
        cold = None if train_run else med("cold")
        setup = med("kuno" if train_run else "cold", "setup_ns")
        first = ""
        if not train_run and base > kuno:
            first = 1 if cold < base else int((cold-base)//(base-kuno)) + 2
        writer.writerow([name, task, k, count, g["layout"], g["index_bytes"], method, scratch,
                         "" if train_run else med("kuno", "words"), len(pairs), status,
                         short["sparse"], short.get("dense", ""), ms(med("sparse")),
                         ms(med("dense")) if "dense" in pyg else "", ms(med("cpp")), ms(med("numpy")),
                         ms(kuno), ms(cold), ms(setup), "" if train_run else ms(med("kuno", "rank_ns")),
                         "" if train_run else ms(med("kuno", "sample_ns")),
                         round(1000*k/kuno, 5) if task == "sample" else "", best,
                         round(base/kuno, 5), round(min(ratios), 5), round(max(ratios), 5),
                         "" if train_run else round(base/cold, 5),
                         "" if train_run else round(10*base/(cold+9*kuno), 5), first,
                         round(med("cpp")/kuno, 5), round(med("numpy")/kuno, 5)])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--memory", action="store_true", help="profile complement index allocations")
    mode.add_argument("--report", type=Path)
    parser.add_argument("--output", type=Path, default=WORK/"results")
    parser.add_argument("--inputs", type=Path, default=WORK)
    parser.add_argument("--rounds", type=int, default=9)
    parser.add_argument("--batches", type=int, default=3)
    parser.add_argument("--cpu", default=platform.machine())
    args = parser.parse_args()
    if args.report:
        report(args.report)
    elif args.memory:
        memory(args.inputs, args.output)
    else:
        collect(args)


if __name__ == "__main__":
    main()
