# Modeling two x86-64 workloads on an M4

**The shuffle looks promising across models. The subset result depends on memory ordering.** For 32 of 4,096 positions, Kuno has fewer instructions than Rust `index::sample`. Allowing loads to pass older stores favors Kuno on both CPUs. Making loads wait favors Rust on both. Physical x86-64 measurements are needed to settle this.

## Measurements and predictions

Each CPU column gives **modeled cycles per call** as *loads may bypass / loads must wait*. The M4 column gives **measured nanoseconds per call** from the earlier prefilled-tape studies. Each row uses the median of eight paths for the x86-64 model. The M4 and x86-64 runs have different seeds and call boundaries.

| Workload | Implementation | M4 ns | Skylake cycles | Zen 3 cycles | Instructions | Jumps | Reads / writes |
|---|---|---:|---:|---:|---:|---:|---:|
| Shuffle 64 | Kuno paired multiply | 35.0 | 253 / 797 | 312 / 851 | 1,151 | 135 | 171 / 131 |
| | Rust `SliceRandom` | 87.4 | 2,910 / 4,512.5 | 749 / 963.5 | 1,701 | 363 | 151.5 / 148.5 |
| | GSL shuffle | 296.1 | 6,162.5 / 16,880 | 2,747 / 12,541 | 7,290 | 867 | 2,217 / 1,169 |
| Subset 32 of 4,096 | Kuno bitmap Floyd | 114.5 | 494 / 1,703 | 427 / 1,406 | 2,447 | 325 | 592 / 131 |
| | Rust `index::sample` | 250.0 | 868 / 1,131 | 687 / 947 | 3,494 | 1,227 | 612 / 115 |
| | Rust `choose_multiple_fill` | 4,510.4 | 73,370 / 97,798.5 | 54,452 / 89,670.5 | 130,477 | 24,555.5 | 24,397 / 12,383.5 |
| | GSL choose | 5,174.2 | 110,704.5 / 525,554 | 91,726 / 521,659 | 178,359 | 19,831 | 79,088 / 15,864 |

The M4 columns come from [shuffle](../samplers/shuffle.md#measurements) and [subsets](../samplers/subsets.md#measurements) with experimental ARM64 translation. The GSL subset number is from the [upstream pilot](../../bench/results/upstream-m4/standard/summary.json), a separate run. Kuno’s M4 subset time includes clearing the bitmap. The modeled call enters with it already clear.

## What ran

The [harness](../../bench/performance/cross.py) checks the source assembly hashes from the M4 studies and rebuilds those schedules for `x86_64-unknown-linux-gnu`. It links the [Rust adapter](../../bench/upstream/trace.rs), [GSL adapter](../../bench/performance/trace_gsl.c) and Kuno routines into one freestanding ELF. [Recorded commands](../../bench/results/stage-x64/run.json) include rustc 1.94.0 with `-O`, panic abort and adapter LTO, `rand` 0.9.2 with `alloc` and `rand_core` 0.9.3, and Clang 17 at `-O3` for GSL 2.8. The M4 Cargo runs use `rand_core` 0.9.5.

- Every implementation starts with the same words for each seed from 1450 through 1457. Unicorn checks exact Kuno outputs, consumed words and checkpoints against independent algorithms. For the libraries it checks permutations or distinct in-range positions and GSL choose order. Uniformity of the library implementations is outside this test. Rust’s index sampler also promises shuffled order, a stronger contract than the subset client requires.
- Five extra Kuno paths force a rejected word and a short tape in each sampler and a collision in Floyd. The retry calls consume 33 words. The short calls stop after two words. The collision resolves the second attempt at zero to position 4,065. The [61 paths](../../bench/results/stage-x64/paths.csv) yield 244 CPU and memory configurations, with the five probes excluded from headline medians.
- The model includes RNG adapters and GSL callbacks. Rust’s index sampler allocates 32-bit indices from a fresh 64 KiB arena. Its result remains live, so general allocation and deallocation costs are missing. Caller buffer initialization, random generation and operating system costs are excluded. The code counts jumps and dynamic memory access events, including the stack.
- LLVM-MCA 17.0.6 receives one iteration of each executed path, with branch targets replaced by a common label and alignment NOPs normalized. The addresses, branch prediction, cache misses and real store forwarding are absent. Differences in call and division costs are especially sensitive to the CPU model. Neither configuration bounds native performance.

## Reproduce

The [archived summary](../../bench/results/stage-x64/summary.json) can be checked offline.

```sh
python3 bench/performance/cross.py --report bench/results/stage-x64
```

For new traces, run [the repository checks](../../scripts/check.sh) and the [weighted benchmark](../samplers/weighted-recovery.md#reproduce) with `--fetch` to prepare GSL. Install an x86-capable `objdump`, `bsdtar` and `llvm-mca`, then run the following from the repository root.

```sh
rustup target add x86_64-unknown-linux-gnu
python3 scripts/ports/build.py --fetch
uv run --no-project --python 3.12 --with unicorn==2.1.4 --with pyelftools==0.32 \
  python bench/performance/cross.py --mca llvm-mca --output .lake/build/model
```
