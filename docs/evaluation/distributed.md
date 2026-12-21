# Phase 18c · Distributed sampling in PyTorch

Two ranks can each see a uniform first row and still read the same row. What matters is the **joint order across ranks**. Kuno shuffles the dataset IDs once. The host checks epoch agreement and publishes the shared array. Each rank reads a stride. The proof assumes successful publication.

On one Apple M4 with eight CPU processes, a full PyTorch data-loader epoch over 1,049,866 DBLP edges took **18.26 ms with Kuno and 56.28 ms with stock PyTorch**. The same sharing strategy took 18.54 ms with PyTorch's shuffle and 17.15 ms with C++. The [matched controls](audit.md#applications) show how much time sharing saves. Sharing helped on large inputs and cost more than repeating the shuffle on small ones.

[Example](#one-permutation-for-all-ranks) · [Proof](#what-lean-verifies) · [Epoch timings](#full-data-loader-epochs) · [Sampling alone](#sampling-alone) · [Memory](#memory-and-synchronization) · [Reproduction](#reproduction)

## One permutation for all ranks

Suppose a shuffle of five rows gives `[4, 0, 2, 1, 3]`. Three ranks need equal lengths. The sampler's `drop_last` setting determines whether to fill or discard the last incomplete round.

| Policy | Global order | Rank 0 | Rank 1 | Rank 2 |
|---|---|---|---|---|
| Pad | 4, 0, 2, 1, 3, **4** | 4, 1 | 0, 3 | 2, **4** |
| Drop | 4, 0, 2 | 4 | 0 | 2 |

Padding repeats the first shuffled ID. Each of the five IDs has probability 1/5 of being repeated. Dropping keeps three IDs. Each of the ten possible triples, ignoring order, has probability 1/10 under a uniform shuffle.

[PyTorch 2.8.0](https://github.com/pytorch/pytorch/blob/v2.8.0/torch/utils/data/distributed.py#L100-L126) seeds a generator from the seed and epoch in every rank, calls `torch.randperm`, converts the entire permutation to a Python list, adjusts its length and extracts a stride. The ranks must agree on the dataset and order.

The [shared adapter](../../bench/performance/distributed.py) uses one reusable array of 64-bit IDs on a single host.

1. Each rank writes its epoch, seed, dataset size, drop policy, shuffle flag and engine. Rank zero generates the permutation. All ranks wait for publication.
2. Each rank checks the complete request table. On agreement, rank `r` reads positions `r, r + w, r + 2w, …` for `w` ranks. At most the last position wraps around. Only the rank's own IDs become Python integers.
3. A second barrier prevents overwriting the buffer during a read. A mismatch causes every rank to reject the request. A caller can retry with matching settings.

<details>
<summary>Use the shared sampler in a two-process PyTorch loader</summary>

Run the [setup commands](#reproduction) through `--check`. Save the following as a Python script and run it from the repository root using the same environment. Both ranks must enter each epoch with matching settings and the same dataset ordering.

```python
import sys
sys.path.insert(0, "bench/performance")

import torch.multiprocessing as mp
from torch.utils.data import DataLoader
from distributed import EpochSampler, shared_state

def run(rank, state):
    sampler = EpochSampler.shared(state, rank, seed=42, drop_last=False)
    loader = DataLoader(range(5), sampler=sampler, batch_size=3)
    for epoch in range(2):
        sampler.set_epoch(epoch)
        print(epoch, rank, next(iter(loader)).tolist())

if __name__ == "__main__":
    state = shared_state(mp.get_context("spawn"), n=5, world=2)
    mp.spawn(run, args=(state,), nprocs=2)
```

Each rank prints three IDs per epoch. Interleaving the two lists gives five distinct IDs followed by a copy of the first.

</details>

### Why epoch agreement matters

On two rows, rank zero reading `[0, 1]` and rank one reading `[1, 0]` both receive ID 0. The following example uses the real PyTorch sampler.

```python
from torch.utils.data import DistributedSampler

def rows(rank, epoch):
    sampler = DistributedSampler(range(2), num_replicas=2, rank=rank, seed=0)
    sampler.set_epoch(epoch)
    return list(sampler)

assert rows(0, 0) + rows(1, 0) == [0, 1]
assert rows(0, 0) + rows(1, 1) == [0, 0]
```

In the [audit](../../bench/results/distributed-m4/audit.csv), rank zero always requested epoch 0. We varied the seed over 0 through 511 and changed only rank one's epoch.

| Rows | Aligned epochs with missing IDs | Mismatched epochs with missing IDs | Mean missing when mismatched |
|---:|---:|---:|---:|
| 2 | 0/512 | 255/512 | 0.50 |
| 1,024 | 0/512 | 512/512 | 256.12 |

**We found no bug in PyTorch's DistributedSampler in these tests.** Both dataset sizes divide evenly across the two ranks, so padding and dropping cannot explain the missing IDs. Every missing ID corresponded to a duplicate. Only the deliberately mismatched epochs lost coverage.

PyTorch [requires the caller to set the epoch](https://github.com/pytorch/pytorch/blob/v2.8.0/torch/utils/data/distributed.py#L24-L51). We classify this as a **caller error** and exclude it from the [library bug count](README.md#sampling-bugs-and-caller-errors). Kuno's shared adapter rejects conflicting requests on every rank before returning IDs. Agreement alone cannot detect every rank repeating the same old epoch, a changed dataset of the same length or a process that never arrives.

## What Lean verifies

For a dataset of `n` rows and `w > 0` ranks, let `T` be the global number of delivered positions. Dropping rounds `n` down to a multiple of `w`. Padding rounds it up. Every rank receives `T / w` positions.

For `n > 0`, write `T = q × n + k` with `0 ≤ k < n`. Every original ID occurs `q` times, with one extra copy for each of the first `k` shuffled IDs. Those IDs form a uniform subset. This covers two rows padded to five ranks, where one row occurs three times and the other twice. An empty dataset returns empty streams.

| [Theorem in Kuno.Distributed](../../Kuno/Applications/Distributed.lean) | Guarantee |
|---|---|
| `balanced`, `wrap_last` | Equal lengths and at most one wrapped lookup per rank. |
| `share`, `synchronized` | Given one immutable snapshot, ranks reject disagreement or recover exactly the ordered streams of identical local replays. |
| `coverage`, `locate`, `multiplicity` | Each slot has a unique source position, rank and ordinal. The formula counts all copies. |
| `pad_coverage`, `drop_unique` | Padding covers every ID. Dropping introduces no duplicate ID. |
| `subsetTickets`, `drop_probability`, `pad_probability` | Each retained set or set receiving extra copies has probability one over the corresponding binomial coefficient. |
| `compiled` | The scheduled shuffle returns the specified result on each admissible tape. With independent uniform 64-bit refill, mathematical rank lookup gives the entire joint law. |

The proof of `subsetTickets` factors a permutation into the selected set and a permutation that only rearranges positions inside the selection and its complement. Every selection has the same number of such rearrangements. Kuno's [ticket rule](../proofs.md) discards that second coordinate.

```lean
import Kuno.Applications.Distributed
open Kuno.Distributed

example : materialize 3 false #[4, 0, 2, 1, 3] = #[4, 0, 2, 1, 3, 4] := by decide
example : materialize 3 true #[4, 0, 2, 1, 3] = #[4, 0, 2] := by decide
example : materialize 5 false #[7, 3] = #[7, 3, 7, 3, 7] := by decide
```

**Proof boundary.** Lean covers the shuffle under [Kraken's x86-64 semantics](../compiler.md#preconditions-and-trust), the rank arithmetic and the agreement decision on a fixed snapshot. All ranks must use the same stable dataset and rank numbering. The barriers, memory visibility, Python adapter, pseudorandom generators, C++ bridge and experimental ARM64 translation are outside the proof. Different engines can return different permutations for the same seed.

### Verification effort

[Distributed.lean](../../Kuno/Applications/Distributed.lean) adds **342 lines**, or 261 excluding comments and blank lines, with 15 public theorems and 10 private lemmas. It reuses the [compiled shuffle](../samplers/shuffle.md) without changing the core. The [regression tests](../../tests/DerivationGate.lean) check boundary cases and proof dependencies. The [application comparison](README.md#verification-effort-per-application) counts verification code separately from the host adapter and experiments.

## Full data-loader epochs

Each process iterated a real PyTorch `DataLoader` to completion, including index generation, synchronization, fetching records and forming batches of up to 1,024. Elapsed time spans the earliest rank start to the latest finish. Times are median milliseconds across 21 trials. Speedup divides stock PyTorch time by shared Kuno time.

**Batched lookup** reads all 1,049,866 [SNAP DBLP](https://snap.stanford.edu/data/com-DBLP.html) collaboration records. The dataset supplies `__getitems__` using `torch.index_select`. The sampler pads the last round. Every implementation uses the same dataset and batching code.

| Ranks | Stock PyTorch | Shared PyTorch | Local Kuno | Shared Kuno | Shared C++ | Speedup | Range across groups |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 67.17 | 64.35 | 64.41 | 63.88 | 63.09 | 1.05× | 1.05–1.05× |
| 2 | 44.72 | 34.66 | 34.72 | 34.40 | 33.44 | 1.30× | 1.28–1.31× |
| 4 | 41.60 | 20.70 | 23.17 | 20.85 | 19.46 | 2.00× | 1.95–2.11× |
| 8 | 56.28 | 18.54 | 26.44 | **18.26** | 17.15 | **3.08×** | 3.06–3.23× |

Stock PyTorch was fastest at four ranks. If each implementation can choose its best measured rank count, the comparison is **41.60 ms versus 18.26 ms**, or **2.28×**. At eight ranks, shared Kuno delivered 57.49 million rows per second including padding.

**Default collation** uses a tensor dataset with the first 100,003 DBLP records. Each item is fetched individually. The sampler drops the incomplete round. The loader keeps partial final batches.

| Ranks | Stock PyTorch | Shared PyTorch | Local Kuno | Shared Kuno | Shared C++ | Speedup |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 49.03 | 48.51 | 49.95 | 49.42 | 48.00 | 0.99× |
| 2 | 25.45 | 24.60 | 24.53 | 24.49 | 24.62 | 1.04× |
| 4 | 16.52 | 13.97 | 15.01 | 14.03 | 14.33 | 1.18× |
| 8 | 15.17 | 11.59 | 11.77 | 11.86 | 11.94 | 1.28× |

Shared Kuno beat stock PyTorch in **seven of eight** loader workloads. The two tables differ in dataset size, lookup and tail policy. Compare implementations within a row. The results quantify CPU data loading on one machine. They give no measure of training time, inter-host communication, GPU execution or native x86-64 speed.

## Sampling alone

These runs materialize the rank lists without reading any records. Each comparison holds the process count and requested size fixed. Local Kuno beat stock PyTorch on all [16 sampling workloads](../../bench/results/distributed-m4/summary.csv). Shared Kuno beat stock PyTorch on 13 of 16. All three losses for sharing occurred at 4,096 rows.

| Rows | Policy | Ranks | Stock ms | Local Kuno ms | Shared Kuno ms | Stock / shared |
|---:|---|---:|---:|---:|---:|---:|
| 4,096 | Pad | 8 | 0.164 | **0.079** | 0.246 | 0.66× |
| 100,003 | Pad | 8 | 2.866 | 0.647 | 0.630 | 4.55× |
| 100,003 | Drop | 8 | 3.338 | 0.659 | 0.647 | 5.16× |
| 1,049,866 | Pad | 1 | 14.100 | 11.027 | 11.029 | 1.28× |
| 1,049,866 | Pad | 2 | 17.902 | 8.233 | 7.837 | 2.28× |
| 1,049,866 | Pad | 4 | 26.221 | 8.782 | 6.327 | 4.14× |
| 1,049,866 | Pad | 8 | 42.936 | 13.358 | **5.815** | **7.38×** |

**Where the speedup comes from.** At eight ranks and 1,049,866 rows, the following comparisons isolate the slicing strategy, sharing and the shuffle implementation. The [full CSV](../../bench/results/distributed-m4/summary.csv) includes all 24 workloads.

| Sampler | Median ms | How it generates IDs |
|---|---:|---|
| Stock PyTorch | 42.936 | Each rank calls `torch.randperm` and builds the full Python list. |
| Local PyTorch | 15.418 | Each rank calls `torch.randperm` into a reusable array and converts just its stride. |
| Shared PyTorch | 6.205 | One rank calls `torch.randperm`. All ranks check the request and copy their strides. |
| Local Kuno | 13.358 | Each rank replays the generated paired shuffle and converts just its stride. |
| Shared Kuno | 5.815 | Rank zero runs the generated shuffle once. |
| Shared C++ | 4.713 | Rank zero runs the handwritten paired shuffle with the same random stream. |

Sharing improved Kuno's own time by **2.30×** on this workload. The handwritten C++ shuffle remained faster. In the full batched loader, replacing shared PyTorch's shuffle with Kuno's changed the median by 0.28 ms. Most of the advantage over stock PyTorch came from avoiding duplicate work and large Python lists.

## Memory and synchronization

At eight ranks, sharing reduced the active 64-bit permutation storage from **64.08 MiB to 8.01 MiB** and aggregate Kuno random-word consumption from **4,199,464 to 524,933** at the median. All numbers below use 1,049,866 input rows.

| Ranks | Local ID arrays | Shared ID array | Stock Python peak | Shared Kuno Python peak | Mean time at shared checks and barriers |
|---:|---:|---:|---:|---:|---:|
| 1 | 8.01 MiB | 8.01 MiB | 48.05 MiB | 48.05 MiB | 0 ms |
| 2 | 16.02 MiB | 8.01 MiB | 44.05 MiB | 24.03 MiB | 1.31 ms |
| 4 | 32.04 MiB | 8.01 MiB | 43.05 MiB | 12.01 MiB | 2.17 ms |
| 8 | 64.08 MiB | 8.01 MiB | 42.04 MiB | 6.01 MiB | 2.81 ms |

ID storage is calculated as eight bytes per position per active copy. [Python peaks](../../bench/results/distributed-m4/memory.csv) are median rank-zero `tracemalloc` measurements from three separate sampler iterations while the other processes participate. They exclude native tensor storage, data and process overhead. These numbers describe distinct allocations and do not estimate total resident memory.

The last column reports the median of each trial's mean across ranks. It includes time peers wait for rank zero to finish generating IDs and overlaps that work. At 4,096 rows with eight ranks, the mean wait was 0.184 ms out of 0.246 ms wall time. **Use local replay for small arrays** when ranks already agree on the epoch. The measured crossover depends on process and hardware costs.

## Reproduction

[Runner](../../bench/performance/distributed.py) · [Generated and direct C++ paths](../../bench/performance/distributed.cpp) · [Raw rank timings](../../bench/results/distributed-m4/ranks.csv.gz) · [Run metadata](../../bench/results/distributed-m4/run.json)

The experiment used PyTorch 2.8.0 on macOS ARM64. Each rank was a separate spawned process with one CPU thread and no extra loader workers. The processes shared the input records in memory. Three fresh process groups per rank count each ran one warmup and seven measured rounds per workload, randomizing implementation order within a round. The archive contains **3,024 timed epochs and 11,340 rank observations**. Group ranges report the minimum and maximum ratios of group medians.

Process startup, compilation, dataset loading, allocation of reusable ID buffers, validation and the outer timing barriers were excluded. Both synchronization barriers inside the shared sampler were timed. The one-rank case needs neither. The stock sampler allocates its permutation during iteration. The local and shared adapters reuse storage.

Every timed rank contributed a digest of its ordered IDs. The archive checker compares both PyTorch variants to stock and compares local and shared Kuno to matched C++. It checks tape consumption, group membership, trial pairing and stream lengths. The live checks also verify complete permutations, fetched payloads, 4,752 rank streams against PyTorch and recovery after deliberate epoch disagreements.

### Check the archive with the Python standard library

```sh
mkdir -p .lake/build
python3 bench/performance/distributed.py --report bench/results/distributed-m4 > .lake/build/check-distributed.csv
cmp bench/results/distributed-m4/summary.csv .lake/build/check-distributed.csv
```

<details>
<summary>Run from the repository root on macOS ARM64 with Lean, Clang and uv</summary>

The first block compiles and tests the samplers without downloading a dataset.

```sh
lake build Kuno CompilerTests
lake env lean --run tests/CompilerGate.lean --epochs
D=.lake/build/distributed
mkdir -p "$D"
uv venv --python 3.12 "$D/env"
PY="$D/env/bin/python"
uv pip install --python "$PY" torch==2.8.0 numpy==2.5.5
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
"$PY" bench/performance/distributed.py --check
"$PY" bench/performance/distributed.py --replay bench/results/distributed-m4 > "$D/replayed.csv"
cmp bench/results/distributed-m4/summary.csv "$D/replayed.csv"
```

The replay independently generates PyTorch and C++ permutations, materializes the adjusted global orders and verifies all 11,340 archived rank digests.

Continue in the same shell for timing and memory profiles. Adjust the CPU label for other hardware.

```sh
curl -fsSL https://snap.stanford.edu/data/bigdata/communities/com-dblp.ungraph.txt.gz -o "$D/dblp.gz"
"$PY" bench/performance/distributed.py --cpu 'Apple M4'
"$PY" bench/performance/distributed.py --memory
python3 bench/performance/distributed.py --report "$D/results" > "$D/summary.csv"
```

</details>
