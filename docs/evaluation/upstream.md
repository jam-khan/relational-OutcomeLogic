# Kuno against upstream C and Rust samplers

Kuno was fastest on four of eleven inputs on an Apple M4. The wins were both shuffles and both compact weighted tables. A large subset and a large hypergeometric draw exposed much cheaper algorithms in Rust and NumPy.

The [research roadmap](../roadmap.md) follows this pilot with a [data-loader shuffle](../samplers/shuffle.md) and a [verified replacement for the streaming reservoir](../samplers/subsets.md).

## With random generation included

The [driver](../../bench/upstream/main.rs) links [GSL 2.8](https://ftp.gnu.org/gnu/gsl/gsl-2.8.tar.gz), [NumPy 2.0.2’s C library](https://numpy.org/doc/2.0/reference/random/c-api.html), [rand 0.9.2](https://docs.rs/crate/rand/0.9.2) and [rand_distr 0.5.1](https://docs.rs/crate/rand_distr/0.5.1). Each cell gives median nanoseconds per result, including a complete array for shuffle or subset. The last column gives the median of paired library time divided by Kuno time for the fastest upstream method in the row. Higher than one favors Kuno.

| Input | Kuno | GSL | NumPy C | Rust | Kuno vs fastest |
|---|---:|---:|---:|---:|---:|
| Weighted, exact scaling | 2.75 | 8.03 | — | 3.30 | **1.20×** |
| Weighted, retry-heavy | 2.74 | 8.08 | — | 3.32 | **1.21×** |
| Weighted, wide | 7.24 | 7.46 | — | 3.08 | 0.43× |
| Bound 1,000 | 2.54 | 2.34 | 2.28 | 0.78 | 0.30× |
| Bound 2⁶³ + 1 | 9.15 | 11.05 | 9.64 | 5.83 | 0.64× |
| Shuffle 64 | 56.13 | 289.34 | — | 91.03 | **1.62×** |
| Shuffle 4,096 | 3,407 | 15,644 | — | 5,091 | **1.50×** |
| Subset 16 of 64 | 166.19 | 319.74 | — | 38.21 | 0.23× |
| Subset 32 of 4,096 | 7,131 | 9,504 | — | 182.62 | 0.025× |
| Hypergeometric 32 of 64 | 128.38 | 216.96 | 47.23 | 31.26 | 0.24× |
| Hypergeometric 256 of 4,096 | 992.32 | 1,703 | 64.26 | 30.29 | 0.030× |

The table uses [standard Rust range sampling](../../bench/results/upstream-m4/standard/summary.json). The [second run](../../bench/results/upstream-m4/summary.json) enables rand’s [optional unbiased single-range algorithm](https://github.com/rust-random/rand/blob/98473ee6f9b44eb85154b59b67adade7f2a9b8a1/src/distr/uniform_int.rs). The same four inputs won. The shuffle speedups over Rust grew to 1.82× and 1.63×. Each archive contains both generator-inclusive and prefilled timings, all alternatives, setup measurements for weighted tables and 95% paired bootstrap intervals.

## What changes the result

- **Weighted choice.** GSL uses `gsl_ran_discrete`. Rust uses [`WeightedIndex<u64>`](https://github.com/rust-random/rand/blob/98473ee6f9b44eb85154b59b67adade7f2a9b8a1/src/distr/weighted/weighted_index.rs) and [`WeightedAliasIndex<u64>`](https://github.com/rust-random/rand_distr/blob/c5de6c776b9d7fed87138c5d1f70f5f8368aebca/src/weighted/weighted_alias.rs). The latter is a production example of the alias method discussed in [Alerus §5.2](https://arxiv.org/abs/2607.12282). These runs use the released crates, independently of the paper’s implementations and proofs.
- **Compact weights.** The [two weighted inputs](../rewrites.md#measurement) have 256 labels and repeat `[0,2,5,9]` times a known common factor. Kuno builds an 8 KiB inverse table. GSL and Rust alias receive reduced weights, which also avoid the alias constructor’s integer limit. Rust `WeightedIndex` gets both the original and the reduced counts. Reducing the retry-heavy counts changes Rust from 8.06 to 3.32 ns and Kuno’s advantage from 2.97× to 1.21×. Rust alias took 4.20 and 4.18 ns. Building and dropping a table for exact scaling took 387 ns for Kuno and 123 ns for `WeightedIndex`. Dividing the extra setup by the unrounded per-draw savings gives roughly **475 draws** to break even. This estimate assumes the scale is known.
- **Wide weights.** The four repeated weights are 1, 2²⁸ − 1, 2²⁶ and 3 × 2²⁶. A direct table would occupy 256 GiB. Kuno uses binary search. Rust alias is 2.34× faster.
- **Bounds and shuffles.** Compare Kuno’s cached threshold with `gsl_rng_uniform_int`, NumPy `random_bounded_uint64` and Rust `Uniform<u64>`. Shuffles permute 64-bit rows in place using Kuno’s paired multiply, GSL `gsl_ran_shuffle` or Rust `SliceRandom::shuffle`. GSL accepts arbitrary element sizes. Rust and Kuno specialize to the row type. Each batch starts at identity and permutes the previous result.
- **Subsets.** Only set membership is observed. GSL `gsl_ran_choose` reads an identity array and keeps order. Kuno and Rust `IteratorRandom::choose_multiple_fill` stream the index range. For 32 of 4,096, the Rust stream took 5,523 ns. With the population size known, Rust [`index::sample`](https://github.com/rust-random/rand/blob/98473ee6f9b44eb85154b59b67adade7f2a9b8a1/src/seq/index.rs) selects Floyd’s algorithm and took 183 ns including its result allocation. It used 32 random words against Kuno’s 4,064.
- **Hypergeometric counts.** Half the population is marked. GSL `gsl_ran_hypergeometric` and Kuno simulate individual draws. NumPy [`random_hypergeometric`](https://github.com/numpy/numpy/blob/v2.0.2/numpy/random/src/distributions/random_hypergeometric.c) and Rust [`Hypergeometric`](https://github.com/rust-random/rand_distr/blob/c5de6c776b9d7fed87138c5d1f70f5f8368aebca/src/hypergeometric.rs) use about three words per result on the larger input. These floating-point methods target the same law. This experiment provides no proof of exact agreement with integer sampling.

## Measurement boundary

The [runner](../../bench/performance/upstream.py) rechecks six previously selected [original](../../bench/results/phase914-m4/selected-schedules.json) and [transfer](../../bench/results/transfer-m4/selected-schedules.json) schedules in Lean and replays 323 calls against compiled code. The M4 timings use Kuno’s experimental ARM64 translation without extra register promotion. The Kraken proof applies to the emitted x86-64 semantics. The measurements cover synthetic inputs and public sampler calls, with no full application or native x86-64 timing.

Rust can inline library draws. GSL and NumPy receive callbacks through their native generator interfaces. Kuno calls external machine code with a finite tape. In generator-inclusive runs each method starts from the same `SmallRng` seed. Kuno pays for generating 16,384-word blocks, carrying forward unused words and any overfill. Prefilled runs read the corresponding stream. Reported word counts measure consumption. The timer excludes seeding, frame and buffer allocation, distribution setup and input initialization. Allocation inside a sampler call stays timed.

Four warmup rounds precede 120 measured rounds. Order rotates and reverses. Each round changes the seed. Preflight checks support, first moments, permutations and subset uniqueness. Both modes must agree on per-method checksums. Kuno and Rust also agree on checksums and consumed words for prepared uniform bounds and matching integer weights. Different algorithms may consume different words and return different results on a given seed. The checks are empirical and the bootstrap intervals describe variability within this run.

## Reproduce

Use Python with NumPy 2.0.2 including its static libraries, Rust with Cargo, Clang, Make and a built Lean project. GSL builds locally in `.lake/build/upstream` from a digest-checked archive. Cargo uses the checked-in lockfile. Only the first two Python commands below compile or time samplers.

```sh
lake env lean --run tests/CompilerGate.lean
lake env lean --run tests/CompilerGate.lean --transfer
python3 bench/performance/upstream.py --fetch --standard-ranges --output .lake/build/upstream/standard
python3 bench/performance/upstream.py --output .lake/build/upstream/unbiased
python3 bench/performance/upstream.py --report bench/results/upstream-m4/standard
python3 bench/performance/upstream.py --report bench/results/upstream-m4
```
