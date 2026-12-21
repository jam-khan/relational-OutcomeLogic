# A verified shuffle for data-loader epochs

The [PyTorch application](../evaluation/distributed.md) extends this shuffle to equal-length ranks, padding, dropping and a shared permutation across processes.

A worker permutes the row IDs, then reads every `workers`-th ID starting at its rank. The last batch can be short. There is no padding. Every rank must replay the **same permutation**. With two rows, rank 0 reading `[0, 1]` and rank 1 reading `[1, 0]` would both return row 0.

## What changes when we pair swaps

Forward Fisher–Yates starts at position 1. At position *i*, the single-draw version swaps *i* with an index chosen uniformly from 0 through *i*. If two swaps fit, the paired entry instead samples one rank *r* below *(i + 1)(i + 2)*. It performs the swaps in order.

1. Swap *i* with ⌊*r* / (*i* + 2)⌋.
2. Swap *i* + 1 with *r* mod (*i* + 2), reading the array written by step 1.

For example, rank 0 on `[a, b, c]` gives `[b, a, c]` and then `[c, a, b]`. Both swaps touch position 0. Reading the second source from the original array would duplicate *a* and lose *b*.

The quotient and remainder have the joint law of two independent bounded draws. This changes the finite-tape behavior. On three rows and tape `[1]`, the paired entry completes while the single entry requests the next word at position 2. A caller exposing the cursor can distinguish the algorithms.

The second optimization replaces division of the accepted rank with two wide products. It preserves the rejection decision and both indices **on each word**. A refill can switch between paired implementations even in the middle of the shuffle. A lazy rejection path can still compute a threshold by division. Pairing is enabled below 2³² rows when an even number of swaps remain. Larger arrays fall back to single draws.

## What Lean proves

Names below are in `Kuno.Shuffle` unless qualified.

| Result | Where to read the proof |
|---|---|
| A uniform permutation of **positions** induces the output law for any row array, including repeated payloads, zero rows or one row. The total completed mass is one. | [`uniformRows`, `uniformRows_probability`, `uniform_finish`](../../Kuno/Samplers/Shuffle.lean) |
| The pRelOL ticket rule pairs the indices. Rejection leaves the state unchanged until success. Inserting a new position by a swap extends a uniform prefix permutation by a bijection. | [`tickets`, `splitRank`, `finish_draw`, `one_swap`, `swap_arrange`](../../Kuno/Samplers/Shuffle.lean) |
| A single permutation induces the joint law of all ordered streams. Original position *i* occurs at output offset *p*⁻¹(*i*). Division by the number of workers determines the unique rank and ordinal. | [`shared`, `exactly_once`, `independent_not_partition`](../../Kuno/Samplers/Shuffle.lean) |
| A refill request consumes all supplied words. Concatenating chunks agrees with resuming from the returned array and index and adding local cursors. | [`exhausted`, `resume`, `short_tape`](../../Kuno/Samplers/Shuffle.lean) |
| Both paired bodies implement the same transition, down to retry, overlap and partial writes. The single-draw control implements its own transition under the same ABI. | [`Kuno.batch_products`](../../Kuno/Samplers/Primitives.lean), [`turn`, `execute`, `runs`](../../Kuno/Samplers/Shuffle.lean) |
| The source fresh-refill law observes completion and the row array. The compiler theorem supplies a Kraken call specification with decoded status, cursor, fields and memory on each finite tape, also for resumed calls. Taking the limit of completed returns gives the permutation law. | [`fresh`, `machine`, `compiled`](../../Kuno/Samplers/Shuffle.lean) |

Theorems assume representable lengths and indices, and machine calls require the compiler’s layout and input conditions. The law uses independent uniform 64-bit words. Its limit counts only completed calls and never renormalizes a short tape. A pseudorandom generator, the C caller, assembler and ARM64 translation are outside the proof.

## Client checks

[`epoch_feed`](../../clients/epoch.c) uses paired multiplication. `epoch_feed_rank` retains paired division. The benchmark build also exposes `epoch_feed_single`. The [compiler gate](../../tests/CompilerGate.lean) runs 70 cases per entry, including zero-length chunks, rejected words and odd and even sizes. The [linked x86-64 checks](../../scripts/check-ports.py) run 3,900 worker replays under emulation. Linking the benchmark’s scheduled x86-64 object to the C client passed a further 210 direct calls and 5,850 split-and-worker checks. The scheduled assembly matched the hashes from both timing runs.

The [native harness](../../bench/performance/epochs.py) replays the 210 scheduled vectors, then exercises every split in the C client with one, three and *n* + 2 workers. It checks both directions of switching paired entries, cursor totals, partial memory, checkpoints, order and no early batches. All 44,200 worker runs passed. Each of the 8,249 completed partitions covered every row exactly once.

## Measurements

On an **Apple M4** with the experimental ARM64 translation, paired multiplication was **2.32–2.64×** as fast as Rust for a prefilled shuffle. For complete row-index epochs the advantage fell to **1.05–1.33×** against Rust and **1.85–3.12×** against GSL. Within Kuno, substituting multiplication for paired division yielded **1.08–1.17×** across the same epochs with the schedule held fixed. These are development inputs at four sizes. Seven configurations vary worker count and refill size. Native x86-64 timing remains separate.

Times are median nanoseconds. The last column gives the median of paired Rust time divided by Kuno multiplication time with a 95% bootstrap interval. Each method uses its own algorithm. See the [run metadata](../../bench/results/phase13-m4/run.json), [raw rounds](../../bench/results/phase13-m4/rounds.csv.gz) and [full results](../../bench/results/phase13-m4/summary.json).

**One shuffle per worker.** The shuffle has no chunk boundary. For repeated sizes this table uses the run paired with the 64-word or 256-word epoch.

| Rows | Single | Division | Multiply | GSL | Rust | vs Rust (95% interval) |
|---:|---:|---:|---:|---:|---:|---:|
| 64 | 55.3 | 54.7 | 35.0 | 296.1 | 87.4 | 2.51× (2.49–2.54) |
| 4,096 | 2,947.3 | 2,904.3 | 1,860.0 | 16,102.2 | 4,319.0 | 2.32× (2.31–2.34) |
| 4,097 | 3,050.0 | 3,016.7 | 1,875.0 | 15,837.5 | 4,337.5 | 2.32× (2.30–2.33) |
| 65,536 | 49,583.5 | 50,083.0 | 39,520.5 | 277,041.5 | 104,604.0 | 2.64× (2.61–2.66) |

**One complete epoch across all ranks.** The times sum sequential work across ranks.

| Rows | Ranks | Words per chunk | Single | Division | Multiply | GSL | Rust | vs Rust (95% interval) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 64 | 1 | 32 | 222.1 | 211.5 | 191.8 | 448.7 | 213.3 | 1.11× (1.11–1.12) |
| 64 | 1 | 64 | 217.2 | 221.0 | 203.9 | 447.1 | 213.6 | 1.05× (1.04–1.06) |
| 4,096 | 1 | 8 | 15,291.7 | 13,628.9 | 12,526.7 | 25,559.2 | 14,705.1 | 1.18× (1.17–1.18) |
| 4,096 | 1 | 256 | 14,942.7 | 13,518.9 | 12,433.6 | 25,550.1 | 14,803.4 | 1.20× (1.19–1.21) |
| 4,096 | 1 | 4,096 | 15,302.8 | 14,883.5 | 13,795.6 | 25,506.5 | 14,685.5 | 1.07× (1.06–1.08) |
| 4,097 | 3 | 127 | 27,870.8 | 23,814.6 | 20,831.2 | 58,239.6 | 27,666.7 | 1.33× (1.32–1.35) |
| 65,536 | 4 | 1,024 | 564,666.5 | 461,854.5 | 422,125.0 | 1,316,187.5 | 553,270.5 | 1.31× (1.30–1.32) |

For 4,096 rows and 256-word refills, replacing single draws with paired division cut consumption from 4,095 to 2,048 words. Their prefilled times were close. Paired multiplication sped up the prefilled shuffle by **1.62×** over division. Across the complete epoch, division gained **1.11×** over single draws and multiplication gained another **1.09×** over division. The total measured gain over single draws was **1.21×**. Rust used about **1,904 words** per shuffle here, fewer than Kuno’s 2,048. Word count alone does not predict the fastest implementation.

Refill size determines whether saved words become saved work. With a 4,096-word chunk, paired multiplication generated twice the 2,048 words it consumed. Its epoch advantage over Rust dropped from 1.20× to 1.07×. With [rand’s optional unbiased ranges](../../bench/results/phase13-m4/unbiased/summary.json) that configuration was a tie within uncertainty, 0.991× (0.987–1.001). The other six configurations favored Kuno in that run.

### Method

The [driver](../../bench/upstream/epochs.rs) links GSL 2.8 `gsl_ran_shuffle` and rand 0.9.2 `SliceRandom::shuffle`. All three Kuno entries use the same [previously selected multiplication schedule](../../bench/results/phase914-m4/selected-schedules.json) with scratch storage. The ablation holds that recipe fixed. The multiplier also changes loop control by separating the initial single-draw phase from the paired loop.

- **Shuffle** times one worker’s permutation with initialized 64-bit row IDs and prefilled words. Kuno gets a single buffer. A zero-copy RNG adapter serves the same word stream to the libraries.
- **Epoch** times all ranks in sequence. Each reinitializes the IDs, seeds `SmallRng` with the same seed for that epoch, shuffles and extracts batches of up to 64 IDs with the same C function. Kuno pays for generating whole chunks and crossing the refill interface. GSL and Rust draw on demand. Storage is allocated before timing. These measurements cover the row-index pipeline, excluding data reads, training and parallel scheduling.
- The driver rotates and reverses the method order, discards four warmups and measures 120 paired rounds. It validates complete worker sequences before timing and hashes the final buffers outside the timed interval. The report checks prefilled versus live hashes for each method and equal hashes and word counts for both paired entries. Library word counts come from the matching prefilled replay. Intervals use 2,000 bootstrap resamples of the paired ratios.

## Reproduce

Use the repository Lean toolchain, Python 3, Clang and Cargo. Building GSL also requires Make. `--fetch` downloads the pinned GSL archive if missing. The standard [repository checks](../../scripts/check.sh) run the native client checks on supported hosts without needing GSL or Rust.

```sh
lake build Kuno CompilerTests
lake env lean --run tests/CompilerGate.lean --epochs
python3 bench/performance/epochs.py --check
python3 bench/performance/epochs.py --fetch --output .lake/build/epochs/standard
python3 bench/performance/epochs.py --unbiased --output .lake/build/epochs/unbiased
python3 bench/performance/epochs.py --report bench/results/phase13-m4
python3 bench/performance/epochs.py --report bench/results/phase13-m4/unbiased
```

For the [additional linked x86-64 checks](library-ports.md#reproduce), run `./scripts/check.sh` first to build both the general sampler catalog and the scheduled epoch object. Then use the port commands with `--epochs`.

```sh
python3 scripts/ports/build.py --fetch --epochs
uv run --no-project --python 3.12 --with unicorn==2.1.4 --with pyelftools==0.32 python scripts/check-ports.py --epochs
```
