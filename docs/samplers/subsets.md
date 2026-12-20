# Sampling without replacement

A validation job has a million rows of cached predictions. It draws 100 distinct row IDs and counts how many top predictions match their labels. The count depends on **which positions** were selected. The job knows the population size, can read any row by index, and can ignore the order of the IDs and how far the random source advanced.

That contract lets us replace the [streaming reservoir](../../Kuno/Samplers/Programs.lean) with [Floyd’s algorithm](../../Kuno/Samplers/Subset.lean). With independent uniform 64-bit words and unlimited refill, every size-*k* subset of the first *n* positions has probability **1 / binomial(*n*, *k*)**. Repeated row values still correspond to distinct positions. The law includes empty and full samples.

## What changes

| Method | Initial selection | One step at position *i* with a uniform draw *x* in 0 through *i* | Accepted draws |
|---|---|---|---:|
| Algorithm R | Positions 0 through *k* − 1 | If *x* < *k*, overwrite slot *x* with *i*. | *n* − *k* |
| Floyd | Empty, starting at *i* = *n* − *k* | Add *x* if absent. On collision add *i*, which is always fresh. | *k* |
| Partial Fisher–Yates | Identity array, starting at *i* = *n* − *k* | Swap positions *i* and *x*. Return the final *k* slots. | *k* |
| Complement | Floyd on *n* − *k* omissions | Enumerate the unmarked positions in increasing order. | *n* − *k* |

Each low-product rejection consumes another word. A collision costs no extra randomness. A full reservoir needs zero draws. For a zero-size output the original reservoir still walks the population. Floyd has the opposite costs at these endpoints.

**Order matters to some clients.** With three rows and two slots, replacing the first slot of `[0, 1]` gives `[2, 1]` with probability 1/3. Floyd’s first draw is below 2, so that order is impossible. On tape `[2^63 − 1, 1]` both algorithms give `[0, 2]`, but the reservoir consumes one word and Floyd consumes two. A caller that needs a random permutation, relies on a fixed seed producing the same subsequent draws, or exposes intermediate requests needs a stronger contract. An unknown-length stream cannot start at *n* − *k*.

## Proof map

The key counting argument remembers **which member the draw named**. Pair the previous set and the draw with the new set and a marked member *x*. To recover the previous set, remove *i* if present, otherwise remove *x*. This handles the collision case too. Every new set has exactly the same number of possible marks. The pRelOL ticket rule then discards the mark.

The reservoir follows by applying this argument to the omitted rows. One more step connects mathematical row names to physical array slots. The selected rows are distinct, so the map from slots to their current row names extends to a permutation of all possible draws. Renaming a uniform draw by that permutation preserves its law.

All names below live in `Kuno.Subset` except the shared retry rule.

| Guarantee | Lean source |
|---|---|
| The target law has total mass one and point mass 1 / binomial(*n*, *k*) on precisely the eligible sets. Growing and complementing the selected set preserve uniformity. | [`probability`, `point`, `floydTickets`, `complementTickets`, `grow`, `retain`](../../Kuno/Samplers/Subset.lean) |
| The reservoir’s slot transition implements the relabeling. Both algorithms produce the same uniform subset. The order witness distinguishes them. | [`slotTickets`, `ideal_uniform`, `order_distinguishes`](../../Kuno/Samplers/Subset.lean) |
| A rejected 64-bit draw retries in the same state. The limit of completed calls on increasingly long independent tapes recovers the ideal law. | [`Kuno.Logic.retry_limit`](../../Kuno/Rewrite.lean), [`limit`](../../Kuno/Samplers/Subset.lean) |
| The final cursor counts accepted draws plus rejections. An exhausted tape retains the exact partial writes and the caller’s untouched suffix. | [`cursor`, `cursor_example`, `execute`, `invalid`](../../Kuno/Samplers/Subset.lean) |
| Bitmap membership agrees with scanning the initialized prefix. Hiding the scratch suffix preserves the entire public result on **each** tape, including order and cursor. | [`Bits.MapOk.mark`, `Bits.execute`, `Bits.reject`](../../Kuno/Samplers/Bitmap.lean) |
| Every partial shuffle preserves a permutation. On the same tape, the suffix is the complement of an Algorithm R reservoir of size *n* − *k*. | [`Partial.execute`, `Partial.fresh`](../../Kuno/Samplers/Selection.lean) |
| The choice fits the budget. Any checked schedule of that entry returns its own per-tape answer and realizes the uniform set law under independent refill. | [`feasible`, `selected_compiled`, `invalid_selected`](../../Kuno/Samplers/Selection.lean) |
| The fresh laws agree for every function of the completed set. Independently scheduled Kraken code returns the specified result on each finite tape, under the [compiler preconditions](../compiler.md#preconditions-and-trust). | [`replacement`, `compiled`, `complement`](../../Kuno/Samplers/Subset.lean), [`Bits.client`, `Bits.compiled`](../../Kuno/Samplers/Bitmap.lean) |

The [bitmap entry](../../Kuno/Samplers/Bitmap.lean) takes one buffer containing *k* output words, 64 one-hot masks and ⌊*n*/64⌋ + 1 initially zero words. The extra space costs 1,032 bytes at 4,096 rows and 125,520 bytes at a million. Scan needs only the output. The population and total buffer length must fit in an unsigned 64-bit word. For *k* > *n*, the selector uses the reservoir’s rejection path, which consumes no words and leaves the output unchanged.

A short tape returns `More(i)`. The wrapper keeps the random prefix, appends a word, clears the bitmap and reruns the entry from the beginning. Each attempt starts with the same population and size. The law never conditions on finishing with a particular short tape.

The Lean proofs cover the sampler, the set-level complement law and a caller expressed as a function of the selected set. The Rust loop that enumerates the complement, the validation code and the pseudorandom generator are tested outside Lean. The distribution theorem assumes independent uniform words. The machine theorem concerns Kraken x86-64 semantics. The ARM64 translation is experimental.

## Choosing with a memory budget

[The selector](../../Kuno/Samplers/Selection.lean) accepts *n*, *k* and the number of additional 64-bit data words beyond the *k* output words. The random tape and fixed ABI frame are separate. It tries the following rules in order.

1. For *k* greater than half the population, use the reservoir.
2. Up to four positions, scan with Floyd.
3. At *k* ≥ ⌊*n*/8⌋, use partial Fisher–Yates if *n* − *k* extra words fit.
4. Use bitmap Floyd if 65 + ⌊*n*/64⌋ extra words fit and the total length fits in a word.
5. Scan if *k* ≤ 128 and *k*² ≤ *n*. Otherwise use the reservoir.

**Why the partial shuffle works.** Let *m* = *n* − *k*. At step *i* the untouched array slot *i* still contains *i*. If *x* < *m*, the swap places *i* in the prefix at *x*. Otherwise the prefix stays unchanged. These are exactly the two cases of Algorithm R on the first *m* slots. The array remains a permutation, so the suffix contains all and only the omitted positions. The argument tracks every rejection and partial array. Complementing the uniform prefix gives a uniform suffix set.

For this entry the argument is *m* and the caller initializes all *n* words to the identity permutation before each attempt. A retry restores that permutation and replays the extended tape. The caller reads the suffix directly. The [selection experiment](../evaluation/selection.md) charges this initialization, checks the timed Rust dispatcher against Lean, and separates compiler effects from algorithm choice.

## Measurements

The following earlier experiment used a fixed choice among three algorithms. The [four-algorithm comparison](../evaluation/selection.md) measures the workspace-aware selector separately.

On the Apple M4 with the experimental ARM64 translation, Kuno beat the faster Rust API on **four of 11 inputs** with random generation included. The same four sparse inputs won when the caller also counted correct predictions. Two retained a lead when allocating all buffers on each call. These are development workloads. Native x86-64 performance remains unmeasured.

**32 of 4,096.** With reusable buffers, the reservoir used 4,064 words and bitmap Floyd used 32. The paired speedup was **60.4×** within Kuno and **1.88×** against Rust indexed sampling, which also used 32 words. The new algorithm alone did not close the gap. A linear membership scan was slower than Rust. Switching to the bitmap preserved the answer on every tape and brought the median down to 125 ns.

**100 of a million.** With random generation included, the median fell from 1.69 ms for the reservoir to 1.31 µs for bitmap Floyd. Rust indexed sampling took 2.33 µs. Including validation gave a paired **1.48×** advantage. Charging fresh allocation and setup for every sample reversed the comparison, with 3.79 µs for bitmap Floyd against 2.15 µs for Rust.

**Larger sampling fractions.** At 2,048 of 4,096, both Kuno algorithms used 2,048 words. The reservoir took 5.63 µs, bitmap Floyd took 9.10 µs and Rust indexed sampling took 2.38 µs. The fixed rule chooses bitmap at half the population and loses even to the original reservoir there. At the three highest fractions the reservoir beat materializing a complement, and Rust’s streaming API led. Fewer random draws alone do not guarantee lower latency.

### With random generation included

Times are median nanoseconds per sample. Speedup is the median of paired Rust time divided by Kuno time. Ratios above one favor Kuno. Computing the ratio after taking medians can give a different number.

| n | k | Reservoir | Scan | Bitmap | Complement | Rust stream | Rust indexed | Kuno choice | Speedup (95% interval) |
|---:|---:|---:|---:|---:|---:|---:|---:|:---|---:|
| 64 | 1 | 141.9 | 11.9 | 13.3 | 269.6 | 103.8 | 24.1 | Scan | 1.99× (1.96–2.02) |
| 64 | 16 | 178.5 | 174.7 | 80.7 | 279.3 | 156.6 | 48.7 | Bitmap | 0.61× (0.60–0.62) |
| 64 | 63 | 31.6 | 1,225 | 265.5 | 53.1 | 10.0 | 116.0 | Reservoir | 0.31× (0.31–0.32) |
| 4,096 | 32 | 7,753 | 687.5 | 125.0 | 14,404 | 5,378 | 239.6 | Bitmap | 1.88× (1.84–1.92) |
| 4,096 | 512 | 10,194 | 93,333 | 2,076 | 17,694 | 9,694 | 777.7 | Bitmap | 0.38× (0.37–0.39) |
| 4,096 | 2,048 | 5,625 | 1,239,042 | 9,104 | 9,938 | 5,792 | 2,375 | Bitmap | 0.27× (0.26–0.28) |
| 4,096 | 4,064 | 1,334 | 3,072,812 | 16,084 | 3,042 | 417.0 | 4,521 | Reservoir | 0.31× (0.30–0.33) |
| 65,536 | 64 | 113,312 | 2,354 | 375.0 | 213,042 | 69,448 | 896.0 | Bitmap | 2.41× (2.36–2.47) |
| 65,536 | 32,768 | 113,208 | — | 162,646 | 183,792 | 92,292 | 36,083 | Bitmap | 0.22× (0.22–0.22) |
| 65,536 | 65,504 | 20,542 | — | 215,417 | 45,542 | 5,438 | 62,479 | Reservoir | 0.27× (0.26–0.27) |
| 1,000,000 | 100 | 1,687,531 | 5,344 | 1,312 | 3,623,927 | 998,448 | 2,334 | Bitmap | 1.78× (1.72–1.81) |

### Effect of the caller

Each column uses the faster Rust API for that mode. The same Kuno choice applies throughout a row. The last column comes from a second run with rand’s optional unbiased ranges enabled.

| n | k | Prefilled | Generated | One shot | Validation | Validation (95% interval) | Generated with unbiased ranges |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 64 | 1 | 2.59× | 1.99× | 0.46× | 1.46× | 1.45–1.48 | 2.16× |
| 64 | 16 | 0.64× | 0.61× | 0.41× | 0.86× | 0.85–0.87 | 0.60× |
| 64 | 63 | 0.34× | 0.31× | 0.41× | 0.97× | 0.96–0.99 | 0.34× |
| 4,096 | 32 | 2.22× | 1.88× | 1.09× | 1.28× | 1.20–1.29 | 1.98× |
| 4,096 | 512 | 0.40× | 0.38× | 0.35× | 0.83× | 0.80–0.84 | 0.38× |
| 4,096 | 2,048 | 0.27× | 0.27× | 0.27× | 0.75× | 0.73–0.77 | 0.24× |
| 4,096 | 4,064 | 0.33× | 0.31× | 0.50× | 0.98× | 0.96–0.98 | 0.32× |
| 65,536 | 64 | 3.03× | 2.41× | 1.41× | 1.64× | 1.54–1.68 | 2.39× |
| 65,536 | 32,768 | 0.24× | 0.22× | 0.23× | 0.72× | 0.71–0.72 | 0.22× |
| 65,536 | 65,504 | 0.26× | 0.27× | 0.38× | 0.97× | 0.97–0.98 | 0.26× |
| 1,000,000 | 100 | 2.02× | 1.78× | 0.57× | 1.48× | 1.29–1.58 | 1.75× |

The [standard run metadata](../../bench/results/phase14-m4/run.json), [paired rounds](../../bench/results/phase14-m4/rounds.csv.gz) and [full summary](../../bench/results/phase14-m4/summary.json) include both schedules. The [unbiased run metadata](../../bench/results/phase14-m4/unbiased/run.json), [paired rounds](../../bench/results/phase14-m4/unbiased/rounds.csv.gz) and [summary](../../bench/results/phase14-m4/unbiased/summary.json) use the same seeds and sizes.

## Measurement method

The [driver](../../bench/upstream/subsets.rs) uses the released [rand 0.9.2 iterator sampler](https://github.com/rust-random/rand/blob/98473ee6f9b44eb85154b59b67adade7f2a9b8a1/src/seq/iterator.rs) over a range of 64-bit row IDs and [`index::sample`](https://github.com/rust-random/rand/blob/98473ee6f9b44eb85154b59b67adade7f2a9b8a1/src/seq/index.rs). The indexed API chooses an algorithm based on the input sizes, allocates its own output, uses 32-bit indices here and promises fully shuffled order. The client can use the indices directly. Kuno promises the weaker unordered contract that this caller needs. Neither Rust implementation is verified here.

- **Kernel** uses a prefilled tape. **Generated** includes drawing words from `SmallRng`. Both reuse caller buffers. Kuno clears the bitmap on every attempt and materializes the complement when requested. Rust’s indexed allocation remains timed.
- **OneShot** adds fresh allocation, setup and release of caller buffers to the generated time. **Validation** uses reusable buffers and includes the generated sample and a top-1 correctness count on synthetic in-memory rows of 16 signed 16-bit scores and a target label. Ties select the lowest class index. No model execution, training or disk access is timed.
- The [harness](../../bench/performance/subsets.py) applies the frozen reservoir schedule `p913_r4_plain_scratch` to all Kuno entries. The `Alt` rows replay `p914_all_scratch` from the shuffle study. The input-size rule for reporting uses scan at *k* = 1, bitmap at 1 < *k* ≤ *n*/2 and reservoir above half. This is a fixed comparison rule, with no runtime search. The report retains individual measurements for each method. Quadratic scans are skipped above 4,096 selected rows.
- Each configuration runs four warmups and 80 paired rounds. The driver rotates and reverses the order of methods. Seeding and dataset creation happen before timing. A round gives each method the same initial random stream. Word counts come from the corresponding prefilled replay, counting one 64-bit generator step for a 32-bit request. Kuno initially generates one word per required ticket, then extends on rejection.
- Before timing, the driver checks complete arrays for bounds, uniqueness, prefilled versus live equality and the complement relation. Forced rejection tests exercise restart after partial writes. Per-round checks compare endpoint fingerprints across modes and compare words, fingerprints and validation counts for implementations with the same per-tape contract. Ratios use the Rust API with lower median time for that workload and mode. Intervals use 2,000 bootstrap resamples of the paired ratios with that choice fixed.

## Reproduce

Run from the repository root. The [compiler gate](../../tests/CompilerGate.lean) emits 312 source and Kraken vectors. The two schedules give 624 linked calls. An independent integer implementation checks a further 8,508 native calls, including repeated rejections, collisions, stale output cells and sizes straddling a bitmap word boundary.

```sh
lake build Kuno CompilerTests
lake env lean --run tests/CompilerGate.lean --subsets
python3 bench/performance/subsets.py --check
python3 bench/performance/subsets.py --fetch --cpu "Apple M4" --output .lake/build/subsets/standard
python3 bench/performance/subsets.py --unbiased --cpu "Apple M4" --output .lake/build/subsets/unbiased
python3 bench/performance/subsets.py --report bench/results/phase14-m4
python3 bench/performance/subsets.py --report bench/results/phase14-m4/unbiased
```

Supply the actual CPU name on another host. Cargo uses the locked dependencies offline unless `--fetch` is supplied. For the optional linked x86-64 replay, follow the [port setup](library-ports.md) and add `--subsets` to both `scripts/ports/build.py` and `scripts/check-ports.py`. Both schedules passed all 624 calls under Unicorn. Emulation supplies a correctness check only.
