#!/usr/bin/env python3
"""DistributedSampler comparison on one CPU host with one process per rank."""

import argparse
import csv
import ctypes as ct
import gzip
import hashlib
import json
import multiprocessing as mp
from multiprocessing.connection import wait
from pathlib import Path
import platform
import random
from statistics import median
import subprocess
import sys
from time import perf_counter_ns as clock

from paths import BUILD, HERE, ROOT

WORK = BUILD / "distributed"
SEED = 180300
KEY_SIZE = 6
BATCH_SIZE = 1024
DBLP = 1049866
DATA_HASH = "9eb0bd30312ddd04e2624f7c36c0983a2e99b116f0385be5a7fce6d6170f4cb3"
RANKS = (1, 2, 4, 8)
ARMS = ("stock", "torch_local", "torch_shared", "kuno_local", "kuno_shared", "cpp_shared")
CASES = (("sampler", 4096, False), ("sampler", 100003, False), ("sampler", 100003, True),
         ("sampler", DBLP, False), ("loader", 100003, True), ("bulk", DBLP, False))
FIELDS = ("group", "world", "rank", "task", "n", "drop", "round", "epoch", "order", "arm",
          "start_ns", "elapsed_ns", "sync_ns", "words", "length", "digest")


def build():
    import epochs
    from upstream import digest
    WORK.mkdir(parents=True, exist_ok=True)
    epochs.WORK.mkdir(parents=True, exist_ok=True)
    objects, recipes = epochs.kernels()
    flags = ["-O3", "-Wall", "-Wextra", "-Werror", "-std=c++17", "-fPIC",
             "-dynamiclib" if sys.platform == "darwin" else "-shared"]
    subprocess.run(["clang++", *flags, "-iquote", ROOT/"clients", HERE/"distributed.cpp",
                    *objects, "-o", WORK/"epoch.so"], check=True)
    return dict(schedule=recipes[0]["name"], flags=flags, objects=[digest(p) for p in objects],
                compiler=subprocess.check_output(["clang++", "--version"], text=True).splitlines()[0])


def native():
    fn = ct.CDLL(str(WORK/"epoch.so")).draw_epoch
    w = ct.c_uint64
    fn.argtypes = [ct.c_void_p, w, w, ct.c_int]
    fn.restype = w
    return fn


def width(n, world, drop):
    return n // world if drop else (n + world - 1) // world


def shard(ids, rank, world, drop):
    """Read a stride directly. At most the final ordinal needs wrapping."""
    m = width(len(ids), world, drop)
    result = ids[rank:m*world:world].tolist()
    if len(result) < m:
        result.append(int(ids[(rank + (m-1)*world) % len(ids)]))
    return result


def shared_state(ctx, n, world):
    """Allocate once in the parent and pass the result to all local ranks."""
    if not 0 <= n < 2**32 or world < 1:
        raise ValueError("Invalid dataset or group size")
    return ctx.RawArray("q", n), (ctx.Barrier(world), ctx.RawArray("Q", world * KEY_SIZE))


class EpochSampler:
    """PyTorch sampler for a fixed data set. Shared ranks rendezvous twice.

    Rank zero publishes a complete permutation. Each rank copies its own
    slice before the buffer is released for the next epoch.
    """

    @classmethod
    def shared(cls, state, rank, *, seed=0, drop_last=False, shuffle=True):
        """Create a sampler inside a rank process from the parent's shared_state."""
        import numpy as np
        buffer, sync = state
        world = sync[0].parties
        return cls(len(buffer), world, rank, drop_last, "kuno", native(),
                   np.frombuffer(buffer, dtype=np.int64), sync if world > 1 else None,
                   seed=seed, shuffle=shuffle)

    def __init__(self, n, world, rank, drop, engine, fn, ids, sync=None, seed=SEED, shuffle=True):
        import numpy as np
        if (not isinstance(ids, np.ndarray) or ids.dtype != np.int64 or ids.ndim != 1
                or not ids.flags.c_contiguous or not ids.flags.writeable or not ids.flags.aligned):
            raise ValueError("Expected a writable contiguous int64 ID array")
        if sync is not None and (sync[0].parties != world or len(sync[1]) != world * KEY_SIZE):
            raise ValueError("Inconsistent process group")
        if not 0 <= rank < world or not 0 <= n < 2**32 or n > len(ids):
            raise ValueError("Invalid rank or permutation size")
        if engine not in ("torch", "kuno", "cpp"):
            raise ValueError("Unknown permutation engine")
        if not 0 <= seed < 2**64:
            raise ValueError("Seed must fit one unsigned word")
        self.world, self.rank, self.drop = world, rank, drop
        self.engine, self.fn, self.ids, self.sync = engine, fn, ids[:n], sync
        self.seed, self.epoch, self.shuffle = seed, 0, shuffle
        self.words = self.sync_ns = 0

    def set_epoch(self, epoch):
        if not 0 <= epoch < 2**64 - self.seed:
            raise ValueError("Invalid epoch for this seed")
        self.epoch = epoch

    def __len__(self):
        return width(len(self.ids), self.world, self.drop)

    def generate(self):
        import torch
        seed = self.seed + self.epoch
        n = len(self.ids)
        if not self.shuffle:
            torch.arange(n, out=torch.from_numpy(self.ids))
        elif self.engine == "torch":
            torch.randperm(n, generator=torch.Generator().manual_seed(seed),
                           out=torch.from_numpy(self.ids))
        else:
            self.words = self.fn(self.ids.ctypes.data, n, seed, self.engine == "cpp")
            if self.words == 2**64 - 1:
                raise RuntimeError("Invalid shuffle checkpoint")

    def __iter__(self):
        self.words = self.sync_ns = 0
        if self.sync is None:
            self.generate()
            return iter(shard(self.ids, self.rank, self.world, self.drop))
        gate, publication = self.sync
        key = (self.epoch, self.seed, len(self.ids), int(self.drop), int(self.shuffle),
               ("torch", "kuno", "cpp").index(self.engine))
        offset = self.rank * KEY_SIZE
        publication[offset:offset+KEY_SIZE] = key
        if self.rank == 0:
            self.generate()
        start = clock()
        gate.wait()
        matches = tuple(publication) == key * self.world
        self.sync_ns = clock() - start
        data = shard(self.ids, self.rank, self.world, self.drop) if matches else []
        start = clock()
        gate.wait()
        self.sync_ns += clock() - start
        if not matches:
            raise ValueError("Ranks requested different epochs or sampler settings")
        return iter(data)


def check(fn):
    """Compare against the installed sampler and an independent materialized epoch."""
    import numpy as np
    import torch
    from torch.utils.data import DistributedSampler
    replayed = 0
    for n in [*range(18), 31, 2049, 4098, 100003]:
        ids = np.empty(n, dtype=np.int64)
        for epoch in (0, 1, 17):
            for world in (1, 2, 3, 4, 8):
                for drop in (False, True):
                    for shuffle in (False, True):
                        for rank in range(world):
                            ref = DistributedSampler(range(n), world, rank, shuffle=shuffle,
                                                     seed=SEED, drop_last=drop)
                            local = EpochSampler(n, world, rank, drop, "torch", fn, ids,
                                                 shuffle=shuffle)
                            ref.set_epoch(epoch)
                            local.set_epoch(epoch)
                            if list(local) != list(ref) or len(ref) != len(local):
                                raise ValueError("Rank slice differs from PyTorch")
                            replayed += 1
                    length = width(n, world, drop) * world
                    generator = EpochSampler(n, world, 0, drop, "kuno", fn, ids)
                    generator.set_epoch(epoch)
                    generator.generate()
                    expected = np.resize(ids, length).tolist()
                    workers = [shard(ids, r, world, drop) for r in range(world)]
                    if (any(len(x) != length//world for x in workers)
                            or [i for row in zip(*workers) for i in row] != expected):
                        raise ValueError("Padding, truncation or rank order mismatch")
                    if n and not np.all(np.bincount(ids, minlength=n) == 1):
                        raise ValueError("Invalid generated permutation")
                    saved = ids.copy()
                    words = fn(ids.ctypes.data, n, SEED+epoch, 1)
                    if words != generator.words or not np.array_equal(saved, ids):
                        raise ValueError("Generated shuffle differs from C++")
    print(f"Checked {replayed} rank streams against PyTorch and all Kuno permutations against C++")


def audit(path):
    """Hold rank zero fixed and change only rank one's epoch."""
    from torch.utils.data import DistributedSampler
    with path.open("w", newline="") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(("n", "seed", "epoch0", "epoch1", "distinct", "duplicates", "missing"))
        for n in (2, 1024):
            for seed in range(512):
                pair = [DistributedSampler(range(n), 2, r, seed=seed) for r in range(2)]
                left = list(pair[0])
                for other in (0, 1):
                    pair[1].set_epoch(other)
                    right = list(pair[1])
                    distinct = len(set(left + right))
                    if not other and distinct != n:
                        raise ValueError("Aligned ranks lost coverage")
                    writer.writerow((n, seed, 0, other, distinct, n-distinct, n-distinct))


def threads():
    import torch
    torch.set_num_threads(1)
    torch.set_num_interop_threads(1)


class EdgeBatches:
    """Map-style data set with PyTorch's optional batch lookup interface."""

    def __init__(self, rows):
        self.rows = rows

    def __len__(self):
        return len(self.rows)

    def __getitem__(self, i):
        return self.rows[i]

    def __getitems__(self, indices):
        import torch
        return self.rows.index_select(0, torch.tensor(indices, dtype=torch.long))


def schedule(group, rounds):
    """Identical schedule in every process, with disjoint epoch IDs for each group."""
    rng = random.Random(SEED + group)
    jobs = list(CASES)
    rng.shuffle(jobs)
    for i, job in enumerate(jobs):
        for r in range(-1, rounds):
            epoch = ((group * len(jobs) + i) * (rounds + 1)) + r + 1
            order = list(ARMS)
            rng.shuffle(order)
            for slot, arm in enumerate(order):
                yield (*job, r, epoch, slot, arm)


def verify_sync(fn, scratch, world, rank, sync):
    import numpy as np
    if world == 1:
        return
    private = np.empty_like(scratch)
    for n in (0, 1, world-1, world+1):
        for drop in (False, True):
            s = EpochSampler(n, world, rank, drop, "kuno", fn, scratch, sync)
            s.set_epoch(int(rank == 1))
            try:
                list(s)
            except ValueError as e:
                if "different epochs" not in str(e):
                    raise
            else:
                raise ValueError("Conflicting epochs accepted")
            s.set_epoch(3)
            got = list(s)
            ref = EpochSampler(n, world, rank, drop, "cpp", fn, private)
            ref.set_epoch(3)
            if got != list(ref):
                raise ValueError("Synchronized replay failed")


def make_sampler(arm, n, world, rank, drop, fn, private, shared, sync):
    from torch.utils.data import DistributedSampler
    if arm == "stock":
        return DistributedSampler(range(n), world, rank, seed=SEED, drop_last=drop)
    engine, mode = arm.split("_")
    once = mode == "shared"
    return EpochSampler(n, world, rank, drop, engine, fn, shared if once else private,
                        sync if once and world > 1 else None)


def run_rank(world, rank, buffer, sync, fence, pipe, group, rounds, payload):
    import numpy as np
    import torch
    from torch.utils.data import DataLoader
    threads()
    fn = native()
    data = torch.from_numpy(np.frombuffer(payload, dtype=np.int64).reshape(-1, 3))
    shared = np.frombuffer(buffer, dtype=np.int64)
    private = np.empty_like(shared)
    verify_sync(fn, shared[:world+1], world, rank, sync)
    records, runners = [], {}
    for task, n, drop, r, epoch, slot, arm in schedule(group, rounds):
        key = (task, n, drop, arm)
        if key not in runners:
            sampler = make_sampler(arm, n, world, rank, drop, fn, private, shared, sync)
            if task == "sampler":
                runner = sampler
            elif task == "loader":
                runner = DataLoader(data[:n], sampler=sampler, batch_size=BATCH_SIZE)
            else:
                runner = DataLoader(EdgeBatches(data[:n]), sampler=sampler, batch_size=BATCH_SIZE,
                                    collate_fn=lambda t: t)
            runners[key] = sampler, runner
        sampler, runner = runners[key]
        sampler.set_epoch(epoch)
        fence.wait()
        start = clock()
        result = list(runner)
        elapsed = clock() - start
        fence.wait()

        # Validate after all ranks stop. The following start fence protects the
        # shared array while rank zero checks the candidate permutation.
        if task == "sampler":
            ids = np.asarray(result, dtype=np.int64)
        else:
            batch = torch.cat(result)
            if not torch.equal(batch, data.index_select(0, batch[:, 0])):
                raise ValueError("DataLoader returned an invalid record")
            ids = batch[:, 0].contiguous().numpy()
            del batch
        if len(ids) != width(n, world, drop):
            raise ValueError("Unbalanced rank")
        if rank == 0 and arm.endswith("_shared"):
            if not np.all(np.bincount(shared[:n], minlength=n) == 1):
                raise ValueError("Not a permutation")
        if r >= 0:
            records.append([group, world, rank, task, n, int(drop), r, epoch, slot, arm, start,
                            elapsed, getattr(sampler, "sync_ns", 0), getattr(sampler, "words", 0),
                            len(ids), hashlib.sha256(ids).hexdigest()])
        del result, ids
    pipe.send(records)
    pipe.close()


def spawn_group(ctx, world, target, *inputs):
    buffer, sync = shared_state(ctx, DBLP, world)
    fence = ctx.Barrier(world)
    jobs = []
    try:
        for rank in range(world):
            receive, send = ctx.Pipe(duplex=False)
            args = (world, rank, buffer, sync, fence, send, *inputs)
            proc = ctx.Process(target=target, args=args)
            proc.start()
            send.close()
            jobs.append((proc, receive))
        trials = []
        # Keep the watchdog outside the timed barriers. On macOS, timed
        # semaphore waits can introduce a millisecond-scale polling delay.
        pending = {pipe for _, pipe in jobs}
        while pending:
            ready = wait(pending, timeout=300)
            if not ready:
                raise TimeoutError("Ranks failed to complete the trial group")
            for pipe in ready:
                trials.extend(pipe.recv())
                pending.remove(pipe)
        for proc, _ in jobs:
            proc.join()
            if proc.exitcode:
                raise RuntimeError("Rank failed")
        return trials
    finally:
        for proc, pipe in jobs:
            pipe.close()
            if proc.is_alive():
                proc.terminate()
            proc.join()


def collect(args):
    import numpy as np
    import torch
    from upstream import digest
    threads()
    target = args.output
    target.mkdir(parents=True, exist_ok=True)
    info = build()
    fn = native()
    check(fn)
    audit(target/"audit.csv")
    ctx = mp.get_context("spawn")
    if args.check:
        # Exercise actual processes, including recovery from a rejected epoch.
        sample = ctx.RawArray("q", DBLP * 3)
        np.frombuffer(sample, dtype=np.int64)[::3] = np.arange(DBLP)
        spawn_group(ctx, 2, run_rank, 0, 0, sample)
        print("Two-process sampler and loader checks passed")
        return
    if args.groups <= 0 or args.rounds <= 0 or digest(args.input) != DATA_HASH:
        raise ValueError("Check group count, rounds and DBLP hash")
    payload = ctx.RawArray("q", DBLP * 3)
    data = np.frombuffer(payload, dtype=np.int64).reshape(-1, 3)
    data[:, 0] = np.arange(DBLP)
    data[:, 1:] = np.loadtxt(args.input, dtype=np.int64)
    source = Path(torch.__file__).parent / "utils/data/distributed.py"
    info.update(torch=torch.__version__, numpy=np.__version__, cpu=args.cpu, threads=1,
                python=platform.python_version(), system=platform.platform(), torch_source=digest(source),
                input_sha256=DATA_HASH, groups=args.groups, rounds=args.rounds, seed=SEED,
                ranks=RANKS, batch_size=BATCH_SIZE, dataset_rows=DBLP)
    (target/"run.json").write_text(json.dumps(info, indent=2) + "\n")
    with gzip.open(target/"ranks.csv.gz", "wt", newline="") as stream:
        writer = csv.writer(stream)
        writer.writerow(FIELDS)
        for group in range(args.groups):
            order = list(RANKS)
            random.Random(SEED + group).shuffle(order)
            for world in order:
                start = clock()
                records = spawn_group(ctx, world, run_rank, group, args.rounds, payload)
                writer.writerows(records)
                stream.flush()
                print(f"Group {group+1}, {world} ranks, {len(records)} observations, "
                      f"{(clock()-start)/1e9:.1f} s", flush=True)


def profile_rank(world, rank, buffer, sync, fence, pipe):
    """Trace only rank zero while its peers run the same sampler in other processes."""
    import tracemalloc
    import numpy as np
    threads()
    fn = native()
    shared = np.frombuffer(buffer, dtype=np.int64)
    private = np.empty_like(shared)
    records = []
    for arm in ("stock", "kuno_local", "kuno_shared"):
        sample = make_sampler(arm, DBLP, world, rank, False, fn, private, shared, sync)
        peaks = []
        for epoch in range(3):
            sample.set_epoch(epoch)
            fence.wait()
            if rank == 0:
                tracemalloc.start()
            try:
                ids = list(sample)
                if rank == 0:
                    peaks.append(tracemalloc.get_traced_memory()[1])
                del ids
            finally:
                if rank == 0:
                    tracemalloc.stop()
        if rank == 0:
            arrays = 1 if arm == "kuno_shared" else world
            records.append((world, arm, median(peaks), DBLP * 8 * arrays))
    pipe.send(records)
    pipe.close()


def memory(path):
    ctx = mp.get_context("spawn")
    with path.open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(("world", "arm", "rank0_python_peak_bytes", "global_id_bytes"))
        for world in RANKS:
            writer.writerows(spawn_group(ctx, world, profile_rank))
            out.flush()


def check_profiles(folder):
    with (folder/"audit.csv").open() as f:
        audit = list(csv.DictReader(f))
    expected = {(n, seed, e) for n in (2, 1024) for seed in range(512) for e in (0, 1)}
    for row in audit:
        n, seed, first, second, distinct, duplicates, missing = map(int, row.values())
        expected.remove((n, seed, second))
        if (first or not n//2 <= distinct <= n or duplicates != n-distinct or
                missing != duplicates or (second == 0 and missing)):
            raise ValueError("Invalid coverage probe")
    if expected:
        raise ValueError("Missing coverage probes")
    if (folder/"memory.csv").exists():
        shapes = {(w, a) for w in RANKS for a in ("stock", "kuno_local", "kuno_shared")}
        with (folder/"memory.csv").open() as f:
            for row in csv.DictReader(f):
                w, arm = int(row["world"]), row["arm"]
                shapes.remove((w, arm))
                arrays = 1 if arm == "kuno_shared" else w
                if (int(row["global_id_bytes"]) != DBLP * 8 * arrays
                        or int(row["rank0_python_peak_bytes"]) <= 0):
                    raise ValueError("Invalid allocation record")
        if shapes:
            raise ValueError("Missing allocation records")


def reference_hashes(n, w, drop, epoch, fn):
    """Materialize full reference orders independently of the strided adapter."""
    import numpy as np
    import torch
    cpp = np.empty(n, dtype=np.int64)
    seed = SEED + epoch
    words = fn(cpp.ctypes.data, n, seed, 1)
    stock = torch.randperm(n, generator=torch.Generator().manual_seed(seed)).numpy()
    length = n - n % w if drop else n + (-n) % w
    hashes = {"words": words}
    for generated, order in ((False, stock), (True, cpp)):
        ranks = np.resize(order, length).reshape(-1, w).T.copy()
        for rank, ids in enumerate(ranks):
            hashes[generated, rank] = hashlib.sha256(ids).hexdigest()
    return hashes


def read_trials(folder, info, replay=None):
    """Check every rank, including epoch identity and same-engine replay."""
    rows = {}
    with gzip.open(folder/"ranks.csv.gz", "rt", newline="") as f:
        reader = csv.DictReader(f)
        if reader.fieldnames != list(FIELDS):
            raise ValueError("Unexpected trial columns")
        for rec in reader:
            item = {k: v if k in ("arm", "task", "digest") else int(v) for k, v in rec.items()}
            key = tuple(item[k] for k in ("group", "world", "epoch", "arm", "rank"))
            if key in rows:
                raise ValueError(f"Duplicate observation {key}")
            rows[key] = item
    output = {}
    for g in range(info["groups"]):
        for w in RANKS:
            for task, n, drop, r, epoch, slot, arm in schedule(g, info["rounds"]):
                if r < 0:
                    continue
                if not slot:
                    hashes = reference_hashes(n, w, drop, epoch, replay) if replay else {}
                key = (task, n, drop, w)
                group = output.setdefault(key, {}).setdefault((g, r), {})
                ranks = [rows.pop((g, w, epoch, arm, rank)) for rank in range(w)]
                generated = arm.startswith(("kuno", "cpp"))
                shared = arm.endswith("_shared")
                for x in ranks:
                    rank = x["rank"]
                    if ((x["task"], x["n"], x["drop"], x["round"], x["order"])
                            != (task, n, int(drop), r, slot)
                            or x["length"] != width(n, w, drop)
                            or not 0 <= x["sync_ns"] < x["elapsed_ns"]
                            or bool(x["sync_ns"]) != (shared and w > 1)):
                        raise ValueError(f"Malformed rank result {x}")
                    produced = generated and (rank == 0 or not shared)
                    if (produced and x["words"] < n//2) or (not produced and x["words"] != 0):
                        raise ValueError(f"Invalid tape length for {arm}")
                    if len(bytes.fromhex(x["digest"])) != 32:
                        raise ValueError("Malformed rank hash")
                    stream = (generated, rank)
                    if hashes.setdefault(stream, x["digest"]) != x["digest"]:
                        raise ValueError(f"Rank stream disagrees at {key}, epoch {epoch}, {arm}")
                if generated:
                    for x in ranks:
                        if x["words"] and hashes.setdefault("words", x["words"]) != x["words"]:
                            raise ValueError("Inconsistent tape usage")
                elapsed = (max(x["start_ns"] + x["elapsed_ns"] for x in ranks)
                           - min(x["start_ns"] for x in ranks))
                group[arm] = (elapsed, sum(x["sync_ns"] for x in ranks)/w,
                              sum(x["words"] for x in ranks))
    if rows:
        raise ValueError("Unexpected rank observations")
    return output


def report(folder, replay=None):
    info = json.loads((folder/"run.json").read_text())
    if (info["input_sha256"] != DATA_HASH or info["seed"] != SEED
            or info["batch_size"] != BATCH_SIZE or tuple(info["ranks"]) != RANKS
            or min(info["groups"], info["rounds"]) <= 0):
        raise ValueError("Unexpected run configuration")
    check_profiles(folder)
    trials = read_trials(folder, info, replay)
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(["task", "rows", "policy", "ranks", "per_rank", "pairs", *[a+"_ms" for a in ARMS],
                  "stock_over_local", "stock_over_shared", "group_min", "group_max",
                  "local_over_shared", "torch_shared_over_kuno", "cpp_over_kuno",
                  "shared_wait_ms", "local_words", "shared_words", "million_rows_s"])
    for task, n, drop in CASES:
        for w in RANKS:
            pairs = trials[task, n, drop, w]

            def med(arm, field=0, group=None):
                return median(x[arm][field] for (g, _), x in pairs.items() if group in (None, g))

            def ratio(a, b="kuno_shared", group=None):
                return round(med(a, group=group)/med(b, group=group), 5)

            size = width(n, w, drop)
            groups = [ratio("stock", group=g) for g in range(info["groups"])]
            out.writerow([task, n, "drop" if drop else "pad", w, size, len(pairs),
                          *[round(med(a)/1e6, 6) for a in ARMS], ratio("stock", "kuno_local"),
                          ratio("stock"), min(groups), max(groups), ratio("kuno_local"),
                          ratio("torch_shared"), ratio("cpp_shared"),
                          round(med("kuno_shared", 1)/1e6, 6), med("kuno_local", 2),
                          med("kuno_shared", 2), round(1000*size*w/med("kuno_shared"), 5)])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--report", type=Path)
    mode.add_argument("--replay", type=Path, help="regenerate rank hashes after --check")
    mode.add_argument("--memory", action="store_true")
    parser.add_argument("--input", type=Path, default=WORK/"dblp.gz")
    parser.add_argument("--output", type=Path, default=WORK/"results")
    parser.add_argument("--cpu", default=platform.machine())
    parser.add_argument("--rounds", type=int, default=7)
    parser.add_argument("--groups", type=int, default=3)
    args = parser.parse_args()
    if args.report:
        report(args.report)
    elif args.replay:
        threads()
        report(args.replay, native())
    elif args.memory:
        args.output.mkdir(parents=True, exist_ok=True)
        memory(args.output/"memory.csv")
    else:
        collect(args)


if __name__ == "__main__":
    main()
