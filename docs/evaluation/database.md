# Phase 18a · Verified row sampling in DuckDB

We tested a simple rewrite. **Sample distinct row IDs uniformly, then join them back to the table.** Kuno verifies the distribution of the rows returned by this plan. DuckDB executes the join.

Across all 69 workloads the join won 34 times, or 25 with one snapshot check charged. Generating IDs took a median 0.70% of the call for `k ≥ 100`. The [matched comparison](audit.md#applications) attributes most of the saving to the query plan.

- **Correctness.** In DuckDB 2.0.1, all 324 reservoir samples of ten rows came from the first 40,960 positions, even on a table with 100 million rows. A second test exposed a bias that survives a check of the average row counts.
- **Performance.** For 100,000 or one million rows drawn from a larger table, the join won **14 of 15** workloads with a **4.71×** median speedup. For 100 or 1,000 rows it won **8 of 24**. The same strategy in optimized C++ ran within 1% of Kuno at the median across the 57 workloads with `k ≥ 100`.

[Reproduce the bias](#reproduce-the-bias) · [Read the proof](#what-kuno-proves) · [Compare timings](#query-performance) · [Rerun the experiment](#reproduction)

## Reproduce the bias

Run this [reservoir query](https://duckdb.org/docs/stable/sql/samples) on DuckDB 2.0.1, revision `8d78114e90`.

```sql
SET threads = 1;

SELECT min(i), max(i), count(*) FILTER (WHERE i >= 40960) AS outside_prefix
FROM (
    SELECT i FROM range(100000000) t(i)
    USING SAMPLE reservoir(10 ROWS) REPEATABLE (1801)
) sampled;
```

The result was `(11288, 39950, 0)`. Reducing the population to 100,000 returned the same ten IDs. The behavior also appeared without a fixed seed and with late materialization disabled.

We replayed the [original benchmark seeds](../../bench/results/database-m4/coverage.csv) on all 12 tables. Each implementation returned 3,240 IDs across 324 samples of ten.

| Where the selected IDs fell | DuckDB | Kuno |
|---|---:|---:|
| First 40,960 positions | 3,240 | 354 |
| Upper half of each table | 0 | 1,664 |

For **one** uniform sample of ten from 100 million rows, the probability that all ten fall in that prefix is `choose(40960, 10) / choose(100000000, 10)`, about **1.33 × 10⁻³⁴**. We identified the cutoff during diagnosis.

### Why sampling stops after 40,960 rows

DuckDB's [fast reservoir routine](https://github.com/duckdb/duckdb/blob/8d78114e90/src/execution/sample/reservoir_sample.cpp#L599-L637) rounds the expected number of replacements for each incoming chunk. For equal chunks, the count for chunk `j` is `round(k / j)`. With `k = 10`, this becomes zero at chunk 21. The first 20 chunks contain 20 × 2,048 = 40,960 rows.

The routine [returns early when the count is zero](https://github.com/duckdb/duckdb/blob/8d78114e90/src/execution/sample/reservoir_sample.cpp#L751-L774). It therefore skips the switch to the second sampling algorithm at the [60-chunk threshold](https://github.com/duckdb/duckdb/blob/8d78114e90/src/include/duckdb/execution/reservoir_sample.hpp#L173-L180).

### Why equal averages can hide the error

We split 4,096 rows into two equal chunks and [tested 100 seeds](../../bench/results/database-m4/split.csv). A uniform sample of ten should contain exactly five rows from each half about **24.64%** of the time.

| Test | DuckDB | Kuno |
|---|---:|---:|
| Samples of ten with a 5/5 split | 100 of 100 | 30 of 100 |
| Rows from the second half in samples of 100 | Always 50 | 38–62 |
| Mean count from the second half at size 100 | 50.00 | 49.98 |

Both means look right. The fixed split makes outcomes such as 49 rows from one half and 51 from the other impossible. This is why the proof needs to cover the distribution of the whole sample.

## What Kuno proves

The specification chooses `k` distinct positions uniformly among `n` rows and returns their values in any order. Equal values retain their multiplicities. For a table containing A, A and B, a sample of two must return AA with probability 1/3 and AB with probability 2/3.

Kuno fills `picks.idx` with the sampled positions. The benchmark returns the physical ID alongside every payload so it can check membership.

```sql
SELECT d.rowid AS rid, d.*
FROM data d JOIN picks p ON d.rowid = p.idx;
```

The [Lean development](../../Kuno/Applications/Database.lean) adds 255 lines including comments, with 11 public theorems and two private lemmas. It reuses the existing [four samplers and selector](../samplers/subsets.md#choosing-with-a-memory-budget), probability rules and compiler. The [application comparison](README.md#verification-effort-per-application) shows which proofs carried over to graph sampling.

| Theorem | Guarantee |
|---|---|
| `prefix_probability` | Computes the exact probability that all sampled IDs lie in a given prefix. |
| `fixed_quota_ne` | A fixed count from the remaining rows violates uniformity whenever a nonempty sample fits in a proper prefix. |
| `certify`, `fetch_snapshot` | Each requested ID retrieves its row once per occurrence on a dense, stable snapshot. |
| `keys_valid` | The actual output buffer exposes exactly the selected IDs once each. Scratch words stay private. |
| `equivalent` | The mathematical reservoir scan and the ID join give the same distribution of unordered rows, including duplicates. |
| `compiled` | Each checked schedule returns the specified result on valid machine inputs under Kraken. Independent uniform 64-bit refill gives the required distribution. |

**Assumptions.** The caller knows `n`, requests `0 ≤ k ≤ n` and uses one immutable snapshot with unique physical IDs from 0 through `n−1`. Count, minimum and maximum alone would accept keys 0, 0, 2. The [Lean tests](../../tests/DerivationGate.lean) cover duplicate values, missing or repeated keys, stale payloads and fixed quotas. Filtered views, user-defined keys and concurrent mutations require separate justification. The caller cannot rely on output order, seed replay or the random cursor.

**Proof boundary.** Lean verifies the sampling rule, mathematical join and compiled sampler under [Kraken's x86-64 semantics](../compiler.md#preconditions-and-trust). The DuckDB diagnosis comes from code inspection and replay. DuckDB itself, the host bridge, the pseudorandom generators and the [experimental ARM64 translation](../../bench/performance/arm64.py) remain outside the proof.

## Query performance

We timed **7,452 calls** on an Apple M4 across 69 workloads, four implementations and 27 paired rounds. Times below are median milliseconds through result retrieval. Speedup divides DuckDB's reservoir time by the Kuno join time, so values above 1× favor Kuno.

**These ratios compare runtime.** The correctness target is uniform sampling without replacement. The DuckDB implementation can deviate from that target, including at larger sample sizes.

| Table | Rows requested | DuckDB (ms) | Kuno (ms) | Speedup |
|---|---:|---:|---:|---:|
| DBLP | 1,000 | 0.92 | 1.72 | 0.54× |
| DBLP | 10,000 | 4.61 | 2.28 | 2.02× |
| DBLP | 100,000 | 43.47 | 5.28 | **8.23×** |
| DBLP | 1,000,000 | 153.35 | 32.58 | 4.71× |
| TPC-H lineitem | 100,000 | 80.30 | 17.38 | 4.62× |
| TPC-H lineitem | 1,000,000 | 791.91 | 66.10 | **11.98×** |
| Synthetic, 10M rows, 256 B | 1,000,000 | 2,822.35 | 208.80 | **13.52×** |
| Synthetic, 100M rows, 8 B | 100 | 18.00 | 300.49 | **0.06×** |

### When to use the join

On this grid the join first won consistently at 10,000 rows for DBLP and 100,000 for TPC-H. The selector chooses how to sample IDs. The caller still has to decide whether the database can retrieve them cheaply.

| Workload group | Kuno wins | Median speedup | Wins with snapshot check | Median with check |
|---|---:|---:|---:|---:|
| All 69 workloads | 34/69 | 0.99× | 25/69 | 0.67× |
| Excluding the 12 size-10 diagnostics | 29/57 | 1.03× | 25/57 | 0.79× |
| 100 or 1,000 rows | 8/24 | 0.82× | 4/24 | 0.50× |
| 100,000 or 1M rows from a larger table | 14/15 | 4.71× | 14/15 | 4.59× |

The groups overlap and were chosen after inspecting the data. The last two columns estimate a single query by adding the median cost of checking the snapshot to the median Kuno time. A caller can reuse this check while the snapshot stays unchanged.

**Where the gains came from.** Across the 57 workloads with `k ≥ 100`, the median C++/Kuno and NumPy/Kuno time ratios for the same join were 0.995× and 1.023×. Generating IDs accounted for a median 0.70% of Kuno's full call time. The query strategy explains most of the speedup. Kuno's contribution is a proof of that strategy with performance close to handwritten C++.

**Why the worst case lost.** For 100 of 100 million rows, generating IDs took 0.128 ms and retrieving them took 300.36 ms. [Query profiles](../../bench/results/database-m4/operators.csv) showed the join scanning 793–810 of 814 row groups for 100 IDs, up from ten groups for ten IDs. C++ and NumPy took about 300 ms with the same join. Checking the snapshot cost another 57.19 ms. At one million sampled rows, the join reached 3.56×.

<details>
<summary>DBLP and TPC-H timings, matched implementations and variation across processes</summary>

All times are in milliseconds. The range covers the three process speedups. Checking the snapshot took 0.82 ms on DBLP and 3.66 ms on TPC-H. Of the 29 wins at `k ≥ 100`, 28 held in all three processes.

| Table | Rows requested | DuckDB | NumPy join | C++ join | Kuno join | Speedup | Process range | With check |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| DBLP | 100 | 0.74 | 0.78 | 0.76 | 0.77 | 0.97× | 0.96–0.98 | 0.47× |
| DBLP | 1,000 | 0.92 | 1.77 | 1.75 | 1.72 | 0.54× | 0.53–0.54 | 0.36× |
| DBLP | 10,000 | 4.61 | 2.38 | 2.30 | 2.28 | 2.02× | 2.02–2.04 | 1.49× |
| DBLP | 100,000 | 43.47 | 5.71 | 5.12 | 5.28 | **8.23×** | 8.19–8.37 | 7.13× |
| DBLP | 1,000,000 | 153.35 | 41.08 | 32.12 | 32.58 | 4.71× | 4.60–4.99 | 4.59× |
| TPC-H | 100 | 3.72 | 2.29 | 2.27 | 2.32 | 1.60× | 1.54–1.63 | 0.62× |
| TPC-H | 1,000 | 4.38 | 5.01 | 4.92 | 4.94 | 0.89× | 0.86–0.90 | 0.51× |
| TPC-H | 10,000 | 11.43 | 12.71 | 12.64 | 12.59 | 0.91× | 0.91–0.91 | 0.70× |
| TPC-H | 100,000 | 80.30 | 17.75 | 17.14 | 17.38 | **4.62×** | 4.61–4.63 | 3.82× |
| TPC-H | 1,000,000 | 791.91 | 65.41 | 66.43 | 66.10 | **11.98×** | 11.83–12.12 | 11.35× |

</details>

<details>
<summary>All 69 speedups by table, payload width and sample size</summary>

Each cell is DuckDB time divided by Kuno time. The size-10 column is diagnostic only. A dash marks a request larger than the table. The [full CSV](../../bench/results/database-m4/summary.csv) also gives per-workload timing, workspace and memory measurements.

| Population | Payload bytes | 10 | 100 | 1,000 | 10,000 | 100,000 | 1,000,000 |
|---|---:|---:|---:|---:|---:|---:|---:|
| DBLP | 16 | 0.63 | 0.97 | 0.54 | 2.02 | 8.23 | 4.71 |
| TPC-H | 32 | 0.95 | 1.60 | 0.89 | 0.91 | 4.62 | 11.98 |
| 100k | 8 | 0.86 | 0.50 | 0.46 | 0.88 | 0.36 | — |
| 100k | 64 | 0.96 | 0.75 | 0.61 | 0.99 | 0.71 | — |
| 100k | 256 | 1.18 | 1.03 | 0.86 | 1.19 | 1.11 | — |
| 1M | 8 | 0.57 | 0.80 | 0.51 | 2.26 | 10.88 | 0.29 |
| 1M | 64 | 0.64 | 1.63 | 0.64 | 1.75 | 6.59 | 0.62 |
| 1M | 256 | 0.79 | 2.53 | 0.78 | 1.35 | 4.26 | 1.03 |
| 10M | 8 | 1.19 | 0.85 | 0.61 | 0.76 | 4.28 | 13.36 |
| 10M | 64 | 1.11 | 2.98 | 1.33 | 0.82 | 3.07 | 13.49 |
| 10M | 256 | 1.01 | 6.19 | 2.05 | 0.87 | 2.29 | 13.52 |
| 100M | 8 | 7.97 | 0.06 | 0.06 | 0.11 | 0.43 | 3.56 |

</details>

<details>
<summary>Cost of generating IDs, retrieving rows and storing temporary data</summary>

| Measurement | DBLP, 100,000 rows | TPC-H, 1M rows |
|---|---:|---:|
| Sampler | Bitmap Floyd | Partial Fisher–Yates |
| ID generation | 0.51 ms | 9.88 ms |
| Registration, join and retrieval | 4.76 ms | 56.33 ms |
| Random 64-bit words consumed | 100,000 | 1,000,000 |
| Scratch words | 16,469 | 5,001,215 |
| Peak DuckDB buffers, reservoir | 22.56 MiB | 259.52 MiB |
| Peak DuckDB buffers, Kuno join | 26.00 MiB | 257.47 MiB |

Component medians need not sum to the median total. DuckDB's profiler measured buffer use in separate warmups. It includes the resident table and excludes client allocations such as the random tape. All profiled warmups reported zero temporary directory bytes.

</details>

## Reproduction

[Benchmark runner](../../bench/performance/database.py) · [C++ control](../../bench/performance/positions.cpp) · [Run metadata](../../bench/results/database-m4/batch-1.json) · [Raw data](../../bench/results/database-m4)

<details>
<summary>Workloads, controls and timing protocol</summary>

The runner used one DuckDB thread and a 4 GB memory limit. The 12 in-memory tables included the following data.

- [SNAP DBLP](https://snap.stanford.edu/data/com-DBLP.html) supplied 1,049,866 edges with two 64-bit vertex IDs.
- [DuckDB's TPC-H generator](https://duckdb.org/docs/stable/core_extensions/tpch.html) supplied 6,001,215 SF1 line items. We projected order, part, supplier and line numbers to 64-bit integers. This sampling experiment falls outside the TPC-H benchmark protocol.
- Ten synthetic tables held hashed integers with payload widths of 8, 64 or 256 bytes. A 4 GiB raw payload cap excluded the 64- and 256-byte variants at 100 million rows. Every result also contained the 8-byte ID.

Each of three fresh processes randomized sample sizes within each table and implementation order within each round. Each workload had one profiled warmup per implementation followed by nine timed rounds.

| Implementation | How it samples |
|---|---|
| DuckDB | Reservoir query with a per-round `REPEATABLE` seed |
| NumPy | `Generator.choice(n, k, replace=False, shuffle=False)` followed by the join |
| C++ | Handwritten version of the selected algorithm compiled with Clang `-O3`, drawing bounded integers on demand |
| Kuno | Generated kernel using the `p913_r4_plain_scratch` schedule and a tape from the same C++ random engine |

The runner compared C++ and Kuno IDs in order and counted words every round. On exhaustion the bridge retained the tape prefix and retried from the initial state. DuckDB and NumPy expose no comparable word counts.

The Lean selector ran once per static size before timing with enough space for a bitmap or a partial shuffle. Timings covered random generation, array allocation, ID selection, registration, SQL execution and fetching every column into NumPy. They excluded table construction, compilation, the separate snapshot check, validation and unregistering the array.

</details>

### Check the archived results

Regenerate the [summary](../../bench/results/database-m4/summary.csv) using only Python's standard library. The repository checks compare it byte for byte with the archive.

```sh
mkdir -p .lake/build
python3 bench/performance/database.py --report bench/results/database-m4 > .lake/build/check-database.csv
cmp bench/results/database-m4/summary.csv .lake/build/check-database.csv
```

### Run the experiment on macOS ARM64

The commands reproduce the M4 setup. Adjust the CPU label on other hardware. Linux also requires the DuckDB extension for the host platform.

```sh
lake build Kuno CompilerTests
lake env lean --run tests/CompilerGate.lean --subsets
D=.lake/build/database
mkdir -p "$D"
uv venv --python 3.12 "$D/env"
PY="$D/env/bin/python"
uv pip install --python "$PY" duckdb==2.0.1 numpy==2.5.5
"$PY" bench/performance/database.py --check
curl -fsSL https://snap.stanford.edu/data/bigdata/communities/com-dblp.ungraph.txt.gz -o "$D/dblp.gz"
curl -fsSL https://extensions.duckdb.org/v2.0.1/osx_arm64/tpch.duckdb_extension.gz -o "$D/tpch.gz"
gzip -dc "$D/tpch.gz" > "$D/tpch.duckdb_extension"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
for batch in 1 2 3; do
  "$PY" bench/performance/database.py --cpu 'Apple M4' --batch "$batch"
done
"$PY" bench/performance/database.py --audit "$D/results"
"$PY" bench/performance/database.py --diagnose
python3 bench/performance/database.py --report "$D/results" > "$D/summary.csv"
```
