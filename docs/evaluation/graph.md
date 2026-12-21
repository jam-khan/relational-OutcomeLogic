# Phase 18b · Verified negative sampling for PyTorch Geometric

A graph autoencoder learns from observed edges and from *negatives*, ordered pairs of distinct vertices where the directed edge is absent. **A sampler can return ten valid negatives every time and still make ten of the eleven possible samples unreachable.** We reproduced this on four vertices with both PyTorch Geometric (PyG) sampling methods.

The host builds an index of missing edges. Kuno samples positions without replacement and Lean proves that the resulting sets are uniform. Reusing the index over ten epochs, including construction, gave **2.42× on Email-Eu-core** and **2.61× on Wiki-Vote** over the faster PyG method. The same index with a C++ sampler was slightly faster still, taking 39.48 and 169.61 ms against Kuno's 39.88 and 169.82 ms. [Matched controls](audit.md#applications) separate the gain from index reuse.

[Counterexample](#a-four-vertex-counterexample) · [Kuno integration](#sampling-by-rank) · [Proof](#what-lean-verifies) · [Verification effort](#verification-effort) · [Training](#training-results) · [Sampler timings](#sampler-performance) · [Reproduction](#reproduction)

## A four-vertex counterexample

Take vertices 0 through 3 and a single directed edge `0 → 1`. Exclude self-loops. Of the 12 possible directed pairs, 11 are now eligible. Number them in row order, starting at zero.

| From ↓ / To → | 0 | 1 | 2 | 3 |
|---|---:|---:|---:|---:|
| **0** | — | existing | 0 | 1 |
| **1** | 2 | — | 3 | 4 |
| **2** | 5 | 6 | — | 7 |
| **3** | 8 | 9 | **10** | — |

Ask for ten negatives. Each possible answer is identified by the one edge it leaves out. Under uniform sampling, each edge must be omitted with probability **1/11**.

| Sampler | Distinct sets observed in 512 trials | Trials omitting `3 → 2` |
|---|---:|---:|
| PyG sparse | 1 | 512 |
| PyG dense | 1 | 512 |
| Kuno | 11 | 41 |

**Why it happens.** The [PyG implementation](https://pytorch-geometric.readthedocs.io/en/latest/_modules/torch_geometric/utils/_negative_sampling.html) estimates how many pairs to try before filtering. Here it computes `int(1.1 × 10 / (11/12)) = 12`. That covers the entire population, so the helper enumerates pairs in order. After removing `0 → 1`, both methods keep ranks 0 through 9. Rank 10, the edge `3 → 2`, can never appear.

**Why it matters.** PyG's [reconstruction loss](https://pytorch-geometric.readthedocs.io/en/latest/generated/torch_geometric.nn.models.GAE.html) averages the negative examples. With fixed embeddings, a uniform draw gives each eligible directed edge expected weight `(10/11) × (1/10) = 1/11` in that average. The fixed prefix gives the first ten edges weight `1/10` each and the last edge zero. A test that checks only the count, uniqueness and absence of positives passes every time.

<details>
<summary>Reproduce the omission with PyTorch and PyG alone</summary>

```python
import itertools
import random
from collections import Counter

import torch
from torch_geometric.utils import negative_sampling

positive = torch.tensor([[0], [1]])
eligible = set(itertools.permutations(range(4), 2)) - {(0, 1)}
for method in ("sparse", "dense"):
    omitted = Counter()
    for seed in range(512):
        random.seed(seed)
        sample = negative_sampling(positive, 4, 10, method=method)
        omitted.update(eligible - set(map(tuple, sample.T.tolist())))
    print(method, omitted)
```

Both lines print `Counter({(3, 2): 512})` after the method name. The [audit](../../bench/results/graph-m4/audit.csv) also records the Kuno trials. Each of the eleven edges was omitted between 39 and 58 times. The [proof](#what-lean-verifies) establishes uniformity independently of these frequencies.

</details>

### Count and validity are separate questions

PyG [documents an approximate count](https://pytorch-geometric.readthedocs.io/en/2.6.1/_modules/torch_geometric/utils/_negative_sampling.html) and gives no explicit guarantee of uniform subsets. Kuno uses a stronger contract. Two further probes show when the distinction affects the number of negatives a caller receives.

| Input and request | PyG sparse and dense, each over 512 seeds | Kuno |
|---|---|---|
| Four vertices, `0 → 1` repeated 12 times, request two | The input count triggers an early exit. All 512 calls return zero. | Two every time |
| 216 of 240 directed pairs occupied, request one | All three attempts fail in 16 calls. Those calls return zero. | One every time |

PyG 2.6.1 and 2.8.1 gave identical results on all three probes. Timings use 2.8.1. The [run metadata](../../bench/results/graph-m4/run.json) records the tested source hash. Every returned edge in the probes passed the validity checks.

## Sampling by rank

The [DuckDB application](database.md#what-kuno-proves) draws row IDs and looks up their values. Here the same [subset sampler](../samplers/subsets.md) draws positions, or *ranks*, in a table of absent edges. On DBLP that table would have over 100 billion entries. Kuno can look up any rank using just the existing edges.

1. **Index the fixed graph once.** Number the off-diagonal pairs in row order. Ignore input loops and deduplicate the existing edges. With `N` eligible pairs, the valid ranks are 0 through `N − 1`.
2. **Draw fresh ranks each epoch.** Sample `k` distinct ranks uniformly without replacement. Only the index is reused.
3. **Decode the ranks.** Convert each rank to its directed pair and pass the resulting `[2, k]` tensor to `GAE.recon_loss` as `neg_edge_index`.

On a sparse graph, store the sorted codes of existing edges. For code `b[i]`, exactly `b[i] − i` eligible codes precede it. To decode rank `r`, add the number of adjusted entries at most `r`. In the example, the only blocked code is 0, so rank 10 maps to code 11 and hence `3 → 2`. On a dense graph with a small enough mask, the adapter stores the eligible codes directly.

<details>
<summary>Run one reconstruction loss using the generated Kuno sampler</summary>

Run the [setup commands](#reproduction) through `graph.py --check` to build the kernels. From the repository root, use the same Python environment for this example. It needs no graph download.

```python
import sys
sys.path.insert(0, "bench/performance")

import torch
from torch_geometric.nn import GAE
from graph import Complement, strategies
import positions

positive = torch.tensor([[0], [1]])
index = Complement(4, positive)
k = 10
plan = strategies([(index.count, k)])[index.count, k]
draw = positions.native()

# Repeat this draw with a fresh seed for each epoch on the same graph.
negative, words = index.draw(draw, k, seed=42, plan=plan)
assert negative.shape == (2, k)
z = torch.tensor([[0.], [0.], [1.], [1.]], requires_grad=True)
model = GAE(torch.nn.Identity())
loss = model.recon_loss(z, positive, neg_edge_index=negative)
loss.backward()
assert torch.isfinite(loss) and torch.isfinite(z.grad).all()
```

The adapter expects a CPU `torch.long` edge tensor and vertex IDs in `0 … n−1`. It rejects out-of-range IDs and infeasible sample sizes. Rebuild the index when the graph changes and select a plan for the new `(N, k)` whenever either size changes.

</details>

## What Lean verifies

For a fixed directed graph with `N` eligible pairs and `0 ≤ k ≤ N`, every reply contains exactly `k` distinct missing edges. Every legal unordered set has probability **1 / choose(N, k)**. The two orientations are separate candidates.

The central argument is a bijection. Each eligible edge has exactly one rank, so every legal set of edges has exactly one set of ranks that produces it. The [graph proof](../../Kuno/Applications/Graph.lean) transports the uniform law on ranks through this bijection.

| Theorem in `Kuno.Graph` | Guarantee |
|---|---|
| `skip_rank`, `edge_position`, `position_edge` | Lookup and ranking are inverses, including consecutive blocked codes with equal adjusted offsets. |
| `valid`, `uniform` | The full reply satisfies the count, validity and joint distribution guarantees. |
| `prefix_ne` | Taking a fixed nonempty proper prefix rules out a legal reply. |
| `compiled` | For each checked schedule and admissible tape, the compiled rank sampler returns the specified buffer under Kraken. Decoding completed buffers and looking up edges gives the uniform law under independent uniform 64-bit refill. |

The first Lean example identifies the omitted edge. The second proves that always returning the first ten ranks gives a different distribution from uniform sampling.

```lean
import Kuno.Applications.Graph
open RelOL Kuno.Graph

example : edgeAt 4 {(0, 1)} 10 = (3, 2) := by decide
example : Weight.pure ((Finset.range 10).val.map (edgeAt 4 {(0, 1)})) ≠
    law 4 {(0, 1)} 10 := prefix_ne (by decide) (by decide)
```

**Proof boundary.** Lean verifies mathematical lookup and the rank sampler under [Kraken's x86-64 semantics](../compiler.md#preconditions-and-trust), reusing the [buffer proof](../../Kuno/Applications/Database.lean). The PyG diagnosis comes from source inspection and replay. Python, NumPy, PyG, the random engine, the C++ bridge and the experimental ARM64 translation remain outside the proof.

**Scope.** The caller observes an unordered set on one fixed, homogeneous directed graph. Output order, seed replay, per-source quotas, undirected pairs, bipartite graphs and temporal exclusions require different contracts. The [Lean tests](../../tests/DerivationGate.lean) cover the prefix example, tied offsets, loops, repeated edges and complete graphs. The host test compares every rank with enumeration on **4,166 directed graphs** with zero through four vertices.

### Verification effort

The application added **302 lines of Lean** in [Graph.lean](../../Kuno/Applications/Graph.lean), or 238 excluding comments and blank lines. It contains eight public theorems and ten private lemmas. The only change to existing Lean library files was one import and a comment in [`Kuno.lean`](../../Kuno.lean). All four sampler implementations, the logic and the compiler stayed unchanged.

| Part of the graph proof | Source lines | Count |
|---|---:|---:|
| Graph representation and eligible edges | [1–94](../../Kuno/Applications/Graph.lean#L1-L94) | 94 |
| Ranking, lookup and their inverse laws | [95–179](../../Kuno/Applications/Graph.lean#L95-L179) | 85 |
| Output distribution, validity and uniformity | [180–249](../../Kuno/Applications/Graph.lean#L180-L249) | 70 |
| Counterexample for a fixed prefix | [250–275](../../Kuno/Applications/Graph.lean#L250-L275) | 26 |
| Connection to the compiled rank sampler | [276–302](../../Kuno/Applications/Graph.lean#L276-L302) | 27 |

The [proof body of `compiled`](../../Kuno/Applications/Graph.lean#L288-L300) takes **13 lines** within the last group. It applies the [DuckDB application's](database.md#what-kuno-proves) `Database.query_law` with `edgeAt` as the row lookup. The graph-specific work proves that each missing edge corresponds to exactly one sampled ID.

Outside the library, [the regression tests](../../tests/DerivationGate.lean) grew by 21 lines net. The [610-line Python runner](../../bench/performance/graph.py) covers integration, auditing, training and reporting. Both applications now share the [Python bindings](../../bench/performance/positions.py) and the [C++ bridge](../../bench/performance/positions.cpp). The C++ implementation moved unchanged apart from comments.

See [verification effort per application](README.md#verification-effort-per-application) for the DuckDB comparison and counting method.

## Training results

We timed **ten full training epochs** on one Apple M4 CPU thread. In each epoch a PyG graph autoencoder encoded the full graph, drew one negative per input edge, computed the reconstruction loss, backpropagated and applied an SGD update. Each indexed method built its index once inside the timer. Speedup compares Kuno with the faster of the two PyG methods.

| Ten epochs, median ms | PyG sparse | PyG dense | C++ | NumPy | Kuno | Speedup | Range across processes |
|---|---:|---:|---:|---:|---:|---:|---:|
| Email-Eu-core | 124.56 | 96.56 | 39.48 | 41.33 | **39.88** | **2.42×** | 2.35–2.45× |
| Wiki-Vote | 547.48 | 444.05 | 169.61 | 173.20 | **169.82** | **2.61×** | 2.60–2.63× |

**Where the speedup comes from.** The C++ and NumPy controls use the same index and conversion to PyTorch tensors. Changing only the rank sampler from generated Kuno to handwritten C++ reduced total time by 0.40 ms on Email and 0.21 ms on Wiki. The reusable index and sampling strategy account for most of the gain over PyG. Kuno adds a proof of the sampling law at roughly the same training cost as the matched C++ implementation.

The inputs were real graph edges and synthetic 32-dimensional node features. We used a cached graph convolution, 16-dimensional embeddings, an inner-product decoder, matched initialization and a learning rate of 0.01. Model and optimizer construction were outside the timer. We measured CPU training cost only. Accuracy, convergence, GPU throughput and native x86-64 speed remain unmeasured.

<details>
<summary>Isolate negative sampling, reconstruction loss and backpropagation</summary>

These trials use 32-dimensional embeddings and omit the graph convolution and optimizer.

| One loss and backward pass, median ms | Faster PyG | Kuno with build | Kuno with reuse | Speedup with build | Speedup with reuse |
|---|---:|---:|---:|---:|---:|
| Email-Eu-core | 9.91 | 4.42 | 4.01 | 2.24× | 2.48× |
| Wiki-Vote | 45.24 | 20.16 | 17.95 | 2.24× | 2.52× |

</details>

## Sampler performance

Across 12 real-graph workloads Kuno beat the faster available PyG method **11 times with a fresh index** and **all 12 with reuse**. Median speedups were **5.35×** and **27.95×**, respectively. Email at 128 negatives recovered its build cost on the second call at the measured medians.

Each method receives the same input edge tensor. DBLP uses sparse PyG alone because a dense mask would require 93.63 GiB. Both Kuno columns include random generation, array allocation, lookup and conversion to a `[2, k]` PyTorch tensor. The first includes a new index. The second reuses it. All times are medians in milliseconds.

| Graph | Negatives | Faster PyG | Kuno with build | Kuno with reuse | Speedup with build | Speedup with reuse |
|---|---:|---:|---:|---:|---:|---:|
| Email | 128 | 0.399 | 0.487 | 0.011 | 0.82× | 36.18× |
| Email | 1,024 | 0.591 | 0.502 | 0.024 | 1.18× | 24.86× |
| Email | 10,000 | 2.551 | 0.635 | 0.150 | 4.02× | 17.06× |
| Email | 25,571 | 6.170 | 0.845 | 0.366 | 7.31× | 16.88× |
| Wiki | 128 | 2.742 | 2.195 | 0.070 | 1.25× | 39.12× |
| Wiki | 1,024 | 2.901 | 2.207 | 0.093 | 1.31× | 31.04× |
| Wiki | 10,000 | 5.061 | 2.443 | 0.324 | 2.07× | 15.62× |
| Wiki | 103,689 | 29.473 | 4.414 | 2.281 | 6.68× | 12.92× |
| DBLP | 128 | 515.543 | 48.992 | 0.030 | 10.52× | 16,972.61× |
| DBLP | 1,024 | 516.189 | 49.476 | 0.392 | 10.43× | 1,317.09× |
| DBLP | 4,096 | 520.662 | 54.819 | 5.961 | 9.50× | 87.34× |
| DBLP | 8,192 | 520.311 | 71.761 | 23.127 | 7.25× | 22.50× |

**Reuse dominates the largest ratios.** PyG processes the input edges on every call. DBLP has 2,099,732 directed input entries, even when the request is for 128 edges. A cached lookup can skip the scan. The largest ratios therefore apply to repeated requests on an unchanged graph.

**Where Kuno falls behind.** At 8,192 negatives on DBLP the cached Kuno path took 23.127 ms, compared with 5.297 ms for the same algorithm in C++ and 0.386 ms for NumPy sharing the index. Kuno uses linear Floyd on DBLP to avoid a population-sized bitmap. Membership checks grow quadratically in the sample size. A verified sparse membership structure is a concrete optimization target.

### Synthetic density sweep

We sampled 512-vertex graphs with occupancies of 0%, 1%, 50%, 90%, 99%, 99.9% and 99.99%, rounded down to whole edges. The [complete CSV](../../bench/results/graph-m4/summary.csv) contains 39 sampling workloads, two loss workloads and two training workloads. The table shows one request size per density.

| Occupancy | Negatives | PyG ms | Kuno ms with build | Kuno ms with reuse | Speedup with build |
|---|---:|---:|---:|---:|---:|
| 0% | 1,024 | 0.232 | 0.023 | 0.016 | 10.09× |
| 1% | 1,024 | 0.274 | 0.070 | 0.021 | 3.91× |
| 50% | 1,024 | 2.236 | 0.419 | 0.016 | 5.34× |
| 90% | 1,024 | 5.386 | 0.660 | 0.016 | 8.16× |
| 99% | 1,024 | 28.542 | 0.743 | 0.021 | 38.44× |
| 99.9% | 128 | 33.657 | 0.742 | 0.018 | 45.38× |
| 99.99% | 13 | 33.371 | 0.735 | 0.008 | 45.38× |

Of the 39 sampling workloads, four hit the ordered-prefix branch in PyG (`prefix`) and two sometimes returned too few negatives (`short`). We excluded these six from the win counts. On the remaining 33 workloads (`complete`), Kuno won **32 with setup** and **33 with reuse**. A complete count alone cannot establish uniformity.

### Index memory

| Graph | Eligible edges | Retained index | Peak during build | Dense PyG mask alone |
|---|---:|---:|---:|---:|
| Email | 984,091 | 0.19 MiB | 0.48 MiB | 0.96 MiB |
| Wiki | 50,512,421 | 0.79 MiB | 1.58 MiB | 48.27 MiB |
| DBLP | 100,537,309,588 | 16.02 MiB | 32.04 MiB | 93.63 GiB |

[Build peaks](../../bench/results/graph-m4/memory.csv) are median Python and NumPy allocations traced over three isolated builds. They exclude the input tensor, kernel, model and other process memory. Mask size is calculated at one byte per possible directed pair. We capped dense masks at 64 MiB, so only sparse PyG ran on DBLP. For smaller populations the [selector](../../Kuno/Samplers/Selection.lean) chooses a kernel before timing. The CSV records scratch words, consumed words and throughput separately.

## Reproduction

[Runner](../../bench/performance/graph.py) · [Position kernels](../../bench/performance/positions.py) · [C++ comparison](../../bench/performance/positions.cpp) · [Raw trials](../../bench/results/graph-m4)

We used [Email-Eu-core](https://snap.stanford.edu/data/email-Eu-core.html) and [Wiki-Vote](https://snap.stanford.edu/data/wiki-Vote.html) as directed graphs and expanded each [DBLP](https://snap.stanford.edu/data/com-DBLP.html) collaboration into both directions. Vertex labels were remapped to a contiguous range. Input loading and remapping were outside the timer for every implementation.

The archive contains **6,624 timed runs across 43 workloads**. Three fresh processes randomized the order of methods. Per workload and process we discarded one warmup, then measured nine paired rounds for sampling and loss, or three paired ten-epoch runs for training. Speedups divide the lower PyG median by the Kuno median. Process ranges use that same baseline. The CSV's ten-call estimate uses one measured first call plus nine cached calls. The training table reports actual ten-epoch measurements.

The C++ and NumPy controls share Kuno's index and edge conversion. C++ uses the same algorithm and random stream. For sampling and loss trials, the runner compares the decoded outputs and word counts of Kuno and C++. Across all trials it checks that the edges within each sample are distinct, in bounds, absent from the input and off the diagonal. NumPy uses `choice` without replacement. The one-time Lean plan selection and compiler invocation are outside the timer.

### Check the archive without PyTorch

From the repository root, regenerate all 43 rows using the Python standard library and compare them byte for byte with the archive.

```sh
mkdir -p .lake/build
python3 bench/performance/graph.py --report bench/results/graph-m4 > .lake/build/check-graph.csv
cmp bench/results/graph-m4/summary.csv .lake/build/check-graph.csv
```

<details>
<summary>Build the sampler and repeat the measurements on macOS ARM64</summary>

Run from the repository root with Lean, Clang and uv installed. The first block builds the sampler, checks small graphs and reproduces the three probes. It needs no SNAP data.

```sh
lake build Kuno CompilerTests
lake env lean --run tests/CompilerGate.lean --subsets
D=.lake/build/graph
mkdir -p "$D"
uv venv --python 3.12 "$D/env"
PY="$D/env/bin/python"
uv pip install --python "$PY" torch==2.8.0 torch-geometric==2.8.1 numpy==2.5.5 xxhash==4.1.0
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
"$PY" bench/performance/graph.py --check
```

To time all workloads, continue in the same shell. Adjust the CPU label if needed.

```sh
curl -fsSL https://snap.stanford.edu/data/email-Eu-core.txt.gz -o "$D/email.gz"
curl -fsSL https://snap.stanford.edu/data/wiki-Vote.txt.gz -o "$D/wiki.gz"
curl -fsSL https://snap.stanford.edu/data/bigdata/communities/com-dblp.ungraph.txt.gz -o "$D/dblp.gz"
"$PY" bench/performance/graph.py --cpu 'Apple M4'
"$PY" bench/performance/graph.py --memory
python3 bench/performance/graph.py --report "$D/results" > "$D/summary.csv"
```

</details>
