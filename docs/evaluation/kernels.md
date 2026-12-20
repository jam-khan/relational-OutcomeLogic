# Hand optimization study

**The largest gains came from changing the data structure.** For a fixed 256-entry weight table the generated inverse lookup saved about 54 ns per draw and cost about 445 ns to build. With hand-written C the same table saved about 4 ns per draw. Whether to build it depends on how long the distribution stays fixed and which code runs the search.

These measurements use the compiler at `576b990`. The [compiler study](plans.md) keeps each algorithm fixed and changes how Kuno emits its instructions. The [six hand-written Kuno candidates](../../Kuno/Samplers/Programs.lean) use the same ABI as before. The [Phase 6 programs](../samplers/library-ports.md) remain the reference. This run used an Apple M4 with Apple Clang 17. **All timings are native ARM64.** The Kuno columns use an experimental [ARM64 translation](../../bench/performance/arm64.py) of the emitted instructions. The separate x86-64 results cover code size and execution tests. There are no native x86-64 timings in this run.

## Hot calls with prefilled words

Median ns per completed call over 36 rounds. For shuffle, a call permutes the entire array. Setup is outside these timings. Ratios are medians of paired reference time divided by tuned time, so values below 1 indicate regressions. Brackets give exploratory 95% sign intervals across rounds.

| Input | Kuno | Tuned | Paired ratio | Registers | C | Hand C | Words |
|---|---:|---:|---:|---:|---:|---:|---:|
| Bound 10 | 1.97 | 1.90 | 1.03 [1.02, 1.04] | 1.61 | 1.71 | 1.28 | 1 |
| Bound 2⁶³ + 1 | 11.44 | 10.37 | 1.12 [1.09, 1.14] | 7.69 | 7.26 | 6.49 | ≈2 |
| Pair 1000 × 999 | 3.85 | 3.53 | 1.10 [1.08, 1.11] | 2.30 | 2.05 | 1.62 | 1 |
| Pair (2³¹ + 1) × (2³² − 1) | 14.40 | 14.54 | 0.99 [0.97, 1.00] | 9.69 | 7.72 | 9.03 | ≈2 |
| Shuffle 31 | 131 | 114 | 1.15 [1.13, 1.16] | 56 | 21 | 17 | 15 |
| Shuffle 1,024 | 4,453 | 3,839 | 1.17 [1.15, 1.18] | 1,867 | 560 | 461 | 512 |
| Shuffle 32,768 | 152,245 | 128,526 | 1.18 [1.17, 1.20] | 59,370 | 19,630 | 17,031 | 16,384 |
| Weighted 8 | 17.84 | 1.93 | 9.30 [8.85, 10.13] | 1.95 | 1.97 | 1.37 | 1 |
| Weighted 256 | 56.35 | 1.93 | 28.96 [28.36, 32.50] | 1.97 | 5.17 | 1.43 | 1 |
| Weighted 16,384 | 112.15 | 1.95 | 57.25 [55.59, 58.29] | 1.98 | 12.10 | 1.42 | 1 |
| Speculative 8 | 15.10 | 16.61 | 0.91 [0.90, 0.94] | 11.73 | 7.74 | 5.73 | 2 |
| Speculative 256 | 202.54 | 38.80 | 5.24 [5.16, 5.28] | 23.86 | 31.00 | 5.83 | 2 |
| Speculative 4,096 | 3,111.38 | 57.15 | 55.45 [53.07, 57.54] | 27.75 | 380.92 | 7.17 | 2 |

- `kuno` and `tuned` use the same frame-based lowering. `regs` changes only the ARM64 translation of the tuned entry. It assigns scratch cells then private slots to nine caller-saved registers. The 1,024-row shuffle was another 2.05× faster with registers and still took about four times as long as hand C.
- `c` and `hand` are independent [C implementations](../../bench/performance/kernels.c) of the original and tuned algorithms compiled with `-O3` under the same ABI. They include the cost of the call and driver. Phase 6 uses the actual C++ and Rust libraries for differential tests. These timings do not measure the upstream libraries.
- The weighted cases repeat weights `[0,2,5,9]`. The inverse table stores a 64-bit index per unit of mass. For 16,384 weights this costs 512 KiB and about 28.5 µs to construct. Estimated payback is 260 draws for Kuno and 2,667 for C. The original CDF takes space proportional to the number of labels even with a huge total.
- The speculative cases use integer tables of length `n` with `q[0] = 2n` and `p[0] = n`. The remaining target counts are one except for two at the last token. Half the decisions reject. A prepared recovery CDF costs an extra `8n` bytes. At 4,096 tokens the build alone cost 1,246 ns, more than the entire original C call. The hot C speedup requires reuse of the table. These synthetic tables give no GPU or end-to-end inference timing.

## When fewer words matter

An independent decision and recovery each cost a full word in this caller. The Kuno kernel receives tickets as arguments and consumes zero words internally. With the proposal fixed and both ranges powers of two, the caller masks one word per ticket. On rejection `u - p[x]` is uniform over the remaining `q[x] - p[x]` possible values. Reuse requires that width to equal the **entire** recovery width. The candidate checks it and returns `Invalid` on a mismatch. A general caller can choose the independent kernel instead.

| 4,096-token case | Words per call | Prefilled ns | One mix ns | Eight mixes ns |
|---|---:|---:|---:|---:|
| Tuned Kuno with independent recovery | 2 | 57.15 | 54.30 | 66.10 |
| Kuno with offset reuse | 1 | 50.25 | 48.38 | 54.70 |
| Hand C with independent recovery | 2 | 7.17 | 7.95 | 16.44 |
| Hand C drawing only after rejection | ≈1.5 | 7.06 | 7.68 | 13.13 |
| Hand C with offset reuse | 1 | 7.04 | 7.44 | 10.92 |

At the highest modeled word cost, hand C reuse was 1.41× faster than eager recovery and 1.20× faster than delayed recovery. At 256 tokens with prefilled words, delayed recovery beat reuse. [`reuse_count`](../../Kuno/Samplers/Recovery.lean) proves the target multiplicities for the offset transformation on mathematical tickets. The [compiled law](../../Kuno/Samplers/Recovery.lean) covers the original independent version. [Phase 12](../rewrites.md) proves a different recovery algorithm for multiple rejecting rows and the weighted inverse replacement.

Batching two independent draws is a distinct change from replacing the division in an existing batch. With prefilled input, hand C batching at `(1000,999)` used one word instead of two and gave a paired ratio of 1.72 [1.68, 1.81] against separate C draws. At the near-limit product, retries raised the average to about two words and the ratio fell to 0.29 [0.28, 0.29]. Even eight mixes gave 0.64. [The finite-buffer counterexample](../samplers/bounded.md) explains why this change needs an explicit observation contract.

## What must be preserved

The [gate](../../tests/CompilerGate.lean) checks 344 tuned executions against the source and corresponding reference results, including 650 shuffle splits. The reuse comparison supplies the corresponding offset to the reference. The [native stress test](../../bench/performance/stress.py) checks 500 randomized cases per family and enumerates all equal-positive-total pairs of three-token tables with counts from 0 to 3. It recovered the required counts for all 489 eligible table pairs and blocked all 216 unsafe decision tickets.

The following first failures use unsigned inputs in increasing order for the specified small cases. Sizes are [actual x86-64 text bytes](../../bench/results/m4/sizes.csv) for each routine, excluding setup.

| Optimization | Bytes before → after | First failure of a tempting shortcut |
|---|---:|---|
| Cache the bound’s threshold | 306 → 212 | Bound 3, tape `[0]`. A stale zero threshold accepts 0. The correct threshold 1 requests a refill. |
| Two products with a joint retry | 426 → 427 | Bounds 2 and 3, word `3074457345618258604`. The first accepted rank 1 gives `(0,1)`. Scaling the original word again gives `(0,0)`. |
| Hoist parity and fuse paired draws | 1,354 → 1,434 | Rows `[0,1,2]`, tape `[1]`. Both swaps touch row 0. Reversing them changes `[2,0,1]` to `[1,2,0]`. |
| Inverse weight table | 357 → 207 | Weights `[0,2,1]`, ticket 0. Using `≥` at the boundary selects the zero-weight label. |
| Recovery CDF and offset reuse | 449 → 417 → 554 | Draft `[4,0,0]`, target `[2,1,1]`, decision 2. Its high bit selects token 2. Its offset selects token 1. With two rejecting proposals the local offset may cover only part of the target surplus. |

## Reproduce

Use revision `576b990` for the original emitter. On the current branch these commands time the current default lowering. The archived results remain available to the report script.

```sh
./scripts/check.sh
python3 bench/performance/run.py --rounds 36
python3 bench/performance/report.py --cost 0
python3 bench/performance/report.py --base separate --other hand
python3 bench/performance/report.py bench/results/m4 --base lazy --other hand_reuse
```

The [driver](../../bench/performance/run.py) requires Clang, Python 3.9+ and `objdump`. It replays the Lean vectors before timing. On x86-64 Linux it assembles the emitted instructions directly. On ARM64 it translates the supported subset and also tests register caching. Both ARM paths are experimental and outside the Kraken proof. The independent [x86-64 object check](../compiler.md) uses Unicorn.

[Measurements](../../bench/performance/measure.c) use a monotonic clock, rotate the first variant, reverse order every cycle and vary the deterministic seed by round. Each round measures prefilled words and timed generation with one or eight rounds of integer mixing per word. The preflight determines the exact number of words to generate, including retries. Changing the mix count can change the stream. This is a synthetic cost sweep. Tables are prepared outside each hot loop and timed separately by repeated builds. Estimated payback divides median build time by median paired savings. No allocation cost is included. Each timed shuffle batch starts from identity, then permutes the previous result.

The [raw run](../../bench/results/m4/rounds.csv.gz) includes all 8,856 samples, order, calls, words, setup times and checksums. The [manifest](../../bench/results/m4/run.json) records the host, compiler and source hashes. The [report](../../bench/performance/report.py) pairs rounds within each workload and cost. Its order-statistic intervals describe this run under independent rounds. Scheduling, cache state and clock changes can correlate consecutive observations.
