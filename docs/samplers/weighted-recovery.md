# Choosing a sampler

**Reuse makes compact weighted tables worthwhile. For speculative recovery the time to prepare them matters more than the saved draw.** These are development results on an Apple M4 with the experimental ARM64 translation of scheduled Kuno kernels. The [x86-64 study](../evaluation/models.md) covers separate workloads.

## Weighted choice

With 4,096 draws per build the selected Kuno method beat the fastest tested library on **8 of 20** inputs. All eight wins used the compact inverse at 64–4,096 labels, with paired speedups of **1.42–2.19×**. Rust led on every wide and skewed case at this reuse level. Across all 20 inputs the median ratio was **0.75×**. For one draw per fresh build Rust generally led.

The second workload swaps the two middle adjacent weights before each batch. It leaves the total and all but one cumulative boundary unchanged. [`patch_eq`](../../Kuno/Samplers/Alias.lean) proves that changing that boundary gives exactly the rebuilt array for any redistribution within the pair that preserves its mass. The Rust host performs the patch and calls the scheduled search. `WeightedIndex` uses its general `update_weights` API. The inverse adjusts the two runs, and the other implementations rebuild. All receive the updated weights and position. The timing excludes producing the new weights.

**One adjacent update and one draw** favored Kuno on all 20 inputs by median paired time. The median speedup was **4.75×**. In 19 cases Kuno won at least 10 of 15 validation rounds. The smallest margin was 1.005×, effectively a tie. This measures a specialized update against the available general library interfaces. Arbitrary updates can change every subsequent prefix.

| Draws between changes | Builds won out of 20 | Median library / Kuno | Updates won out of 20 | Median library / Kuno |
|---:|---:|---:|---:|---:|
| 1 | 1 | 0.83× | 20 | 4.75× |
| 4 | 1 | 0.80× | 16 | 2.37× |
| 16 | 0 | 0.74× | 12 | 1.43× |
| 64 | 1 | 0.66× | 10 | 1.10× |
| 256 | 5 | 0.66× | 8 | 0.81× |
| 1,024 | 7 | 0.72× | 8 | 0.75× |
| 4,096 | 8 | 0.75× | 8 | 0.75× |
| 8,192 | 8 | 0.74× | 8 | 0.74× |
| 16,384 | 8 | 0.74× | 8 | 0.74× |

### Where the time goes

The [20 input tables](../../bench/upstream/choices.rs) combine 8, 64, 256, 1,024 or 4,096 labels with four profiles. Compact repeats `[1,0,3,5,2,0,1,4]`. Factor multiplies those weights by $2^{20}$. Wide uses $1{,}000{,}003 + (7919i \bmod 100003)$. Skew raises the last compact weight to $2^{28}$. The inverse is unavailable on wide and skew at the chosen memory cap.

These are **all-round medians at 256 labels**, in nanoseconds except for bytes. Hot time is per draw. The last two columns include a fresh build. Each column has its own timed loop.

| Profile | Method | Bytes | Build | Update | Hot | One draw | 4,096 draws |
|---|---|---:|---:|---:|---:|---:|---:|
| Compact | Kuno CDF | 2,040 | 172 | 3.74 | 6.73 | 178 | 28,083 |
| | Kuno inverse | 4,096 | 363 | 22.30 | 1.77 | 319 | 7,943 |
| | Kuno alias | 6,152 | 3,467 | 3,465 | 7.64 | 3,476 | 33,542 |
| | Rust `WeightedIndex` | 2,040 | 143 | 57.46 | 3.42 | 147 | 14,490 |
| | Rust `WeightedAliasIndex` | 3,072 | 1,010 | 1,001 | 4.02 | 1,005 | 16,453 |
| | GSL discrete | 4,096 | 1,297 | 1,302 | 9.62 | 1,305 | 33,339 |
| Wide | Kuno CDF | 2,040 | 170 | 3.58 | 6.74 | 178 | 28,063 |
| | Kuno alias | 6,152 | 3,536 | 3,547 | 3.92 | 3,541 | 19,766 |
| | Rust `WeightedIndex` | 2,040 | 143 | 57.46 | 3.43 | 147 | 14,500 |
| | Rust `WeightedAliasIndex` | 3,072 | 977 | 988 | 1.85 | 984 | 8,776 |
| | GSL discrete | 4,096 | 1,768 | 1,773 | 3.33 | 1,764 | 15,240 |

**Choose by expected reuse.** On the compact 256-label case the inverse recovered its extra cost over Kuno CDF at about 40 draws by the linear estimate and won from 64 draws on the tested grid. After an adjacent swap it won from four. With 4,096 factor-scaled weights the estimated crossover was 718 draws, and the first sustained measured win was at 1,024. For 256 wide weights the new integer alias table beat Kuno CDF from 4,096 draws. At 4,096 wide weights that took 8,192 draws. Rust alias was still faster on both.

## Speculative recovery

**Use delayed independent recovery by default for these inputs.** The policy selected it on all 45 distribution pairs at each of 1, 16, 256 and 4,096 draws per build. When tables were already prepared, ranked recovery qualified on eight low-rejection inputs with private proposals. A caller that values random words more highly can use packed recovery where the product fits, or ranked recovery with a private proposal. A bounded draw can still retry.

### Recorded distributions

The [recorder](../../bench/performance/record.py) runs the [15M and 42M TinyStories checkpoints](https://huggingface.co/karpathy/tinyllamas/tree/0bd21da7698eaf29a0d7de3992de8a46ef624add) in the [llama2.c format](https://github.com/karpathy/llama2.c/blob/master/run.c) as draft and target. Both see the same prefix, starting with token 1 and continuing with target samples. Three trajectories use seeds 1601–1603 and temperatures 0.7, 1.0 and 1.3 respectively. They are separate examples, so comparisons across temperatures also change the prefix.

- **Fixed prefixes** use lengths 4, 8, 16 and 32. For each trajectory a separate **stress prefix** maximizes total variation over lengths 33–96. These occur at lengths 53, 89 and 95, with unquantized rejection probabilities 45.9%, 71.4% and 66.6%. The stress cases deliberately overrepresent disagreement.
- The forward pass uses float32 with a float64 final softmax over all 32,000 tokens. Quantization floors each probability times $T$ and assigns the remaining units to the largest remainders in ascending token order for ties. Both histograms sum exactly to $T$. The proof targets these integers. The checkpoint evaluation, numerical approximation and total variation calculations are empirical.
- [Inputs and quantization errors](../../bench/results/recovery-data/inputs.json) accompany the [replayable counts](../../bench/results/recovery-data/counts.bin.gz). Across 45 table pairs, 43 have several rejecting rows. One pair has identical quantized histograms. The packed product fits on 31 pairs, including one at 40 bits.

| Total | Worst draft TV error | Worst target TV error | Rejecting rows |
|---|---:|---:|---:|
| $2^{16}$ | 0.02719 | 0.01887 | 0–3,952 |
| $2^{24}$ | 0.000362 | 0.000292 | 3–28,767 |
| $2^{40}$ | 5.66e−9 | 5.52e−9 | 319–30,271 |

### Integer sampling time

The table uses all 24 fixed and six stress pairs at **16 and 24 bits**, where all three algorithms fit. Entries are medians across the per-input medians. Hot samples include draft selection by binary search, decision and recovery, call overhead and live random generation. Building includes the proposal CDF and recovery prefixes. Ranked needs another 256,000 bytes for the rejection offsets, increasing auxiliary storage from 512,000 to 768,000 bytes.

| Prefixes | Method | Build µs | Hot ns per draw | Hot words per draw | Build + 1 draw (µs) | Build + 4,096 draws (µs) |
|---|---|---:|---:|---:|---:|---:|
| Fixed | Delayed | 32.84 | 12.95 | 1.003 | 32.89 | 85.76 |
| | Packed | 32.83 | 13.01 | 1.000 | 32.91 | 86.28 |
| | Ranked | 46.02 | 12.60 | 1.000 | 45.95 | 98.86 |
| Stress | Delayed | 32.46 | 31.38 | 1.667 | 32.92 | 162.95 |
| | Packed | 32.83 | 32.26 | 1.000 | 32.91 | 166.63 |
| | Ranked | 47.04 | 43.15 | 1.000 | 47.23 | 226.18 |

The stress cases show the tradeoff most clearly. Ranking removes about 0.67 generator steps per sample while increasing hot time by about 12 ns. The model forward pass and conversion to counts run offline. **Decoder throughput was not measured.**

## What the proof covers

For nonnegative integer weights $w_0,\ldots,w_{n-1}$ with total $T$, [the alias builder](../../Kuno/Samplers/Alias.lean) starts with mass $n w_i$ per label. Each column pairs a deficit with a donor and removes exactly $T$ mass. The proof tracks each label through every transfer and proves that all remaining rows are full. A uniform ticket below $Tn$ splits by quotient and remainder into a threshold rank and a column. Exactly $nw_i$ tickets return label $i$, including zero for an empty row.

[`prepare`](../../Kuno/Samplers/Alias.lean) refuses empty or all-zero weights, a product $Tn$ outside the positive 64-bit range, or a table length $3n+1$ that cannot be represented. The total alone can fit when the product overflows. Keep the CDF in that case. The alias lookup expects a prepared table. Its per-tape theorem includes rejection and the exact restart cursor. `compiled` and `alternatives` connect the scheduled Kraken program to the exact index law and show agreement with cumulative search and a checked compact inverse. This equivalence assumes fresh independent refill and a private cursor. Buffered callers must check [rejection thresholds](../rewrites.md#weighted-sampling-with-a-common-factor) separately.

For integer proposal counts $q$ and target counts $p$ of equal total $T$, the caller uses one draft rank to select $x$ and its position $u$ within the row. It accepts if $u < p_x$. Otherwise it searches the CDF of positive target surplus. Let $W=\max(1,\sum_i (p_i-q_i)_+)$.

| Method | Recovery ticket | When it is legal |
|---|---|---|
| Delayed | Draw independently below $W$ only on rejection. | Also works with an externally supplied proposal and decision, using fresh recovery randomness. |
| Packed | Split a uniform rank below $TW$ into draft rank and independent recovery ticket. | The caller owns both draws and $TW < 2^{64}$. The proposal can be public. |
| Ranked | Add $u-p_x$ to the sum of earlier rejected row widths. | The caller generates the whole draft rank and hides the rejected proposal and random consumption. |

[`recovery`](../../Kuno/Samplers/Recovery.lean) gives the same joint law of acceptance and output for all three. `recovery_compiled` connects the independent CDF and ranked entries to the decoded replies under Kraken. The [four-token counterexample](../../tests/DerivationGate.lean) changes the probability of proposal 0 and output 3 from 1/4 to zero under ranked reuse. If a client can observe that pair, exclude ranked reuse regardless of time.

## How to read the measurements

The [runner](../../bench/performance/choices.py) assembles checked schedules and replays 229 Kraken vectors. Another 6,762 calls enumerate all tickets of positive four-row histograms with counts 0–3 and probe decision boundaries in the recorded distributions. The [Rust driver](../../bench/upstream/choices.rs) compares six alias fixtures with Lean, checks reconstructed integer mass, compares updates with fresh rebuilds and checks 4,096 live recovery decisions per legal method and table against a separate lookup. The measured Rust table builders, adjacent patches, caller arithmetic, PRNG, ARM64 translation and physical execution sit outside the Lean proof.

The [run metadata](../../bench/results/choices-m4/run.json) pins inputs, machine code, plans and library versions. The driver uses `SmallRng` from `rand` 0.9.2, `rand_distr` 0.5.1 and GSL 2.8. Each group uses the same seed across methods, one warmup, then 31 paired rounds with shuffled method order. A 32-bit request counts as one 64-bit generator step. Timing includes bounds checks, output checksums and word generation. Seeding, loading the inputs and selecting a method happen outside the timer.

- [Raw rounds](../../bench/results/choices-m4/rounds.csv.gz) store nanoseconds per timed loop and the number of repetitions. The [summary](../../bench/results/choices-m4/summary.csv) divides by repetitions and reports the median and ordered observations 4 and 28 of 31. `Build` includes allocation, construction and release. `Hot` is a batch of 4,096 samples on an already built table. `Total` builds, samples and drops the table. `Update` patches or rebuilds an existing table before each batch. A zero-draw update measures the update alone.
- [Selection](../../bench/results/choices-m4/selection.csv) uses the 16 odd rounds for calibration. A replacement needs at least 3% lower median time and wins in at least two thirds of those rounds. The fastest qualifying method replaces CDF or delayed recovery. The 15 even rounds evaluate the choice on the same development inputs. For weights, `speedup` is the median paired ratio of the fastest upstream method by validation median to the selected Kuno method. For recovery the comparator is the fastest legal Kuno method. These are repeated measurements on familiar workloads.
- [Break-even points](../../bench/results/choices-m4/break-even.csv) divide extra setup time by per-draw savings over CDF and round up. The measured column gives the first tested draw count where the alternative wins and keeps winning at larger tested counts. A blank signals no such crossing. The selector uses direct total times at the tested counts.
- Memory is the logical table payload in bytes. It excludes allocator slack, temporary build vectors, scalar fields and the caller's input arrays. The inverse cap is 32,768 entries, or 256 KiB. GSL converts integer weights to doubles in the timed build. Its floating-point law and the Rust library implementations have no Kuno proof.

## Reproduce

From the repository root, verify both archived reports without fetching checkpoints, installing GSL or running the models.

```sh
python3 bench/performance/cross.py --report bench/results/stage-x64
python3 bench/performance/choices.py --report bench/results/choices-m4
```

To compile and replay the Kuno entries, run the commands below. The final line also builds GSL, links the Rust libraries and times the full experiment. Use the actual host's CPU name. Omit `--fetch` when the pinned dependencies are cached. For new measurements, use an otherwise idle machine.

```sh
lake build
lake env lean --run tests/CompilerGate.lean --choices
python3 bench/performance/choices.py --check
python3 bench/performance/choices.py --fetch --cpu "Apple M4" --rounds 31 --output .lake/build/choices/report
```

To regenerate the model inputs separately, use NumPy 2.0.2 and `python3 bench/performance/record.py --fetch --output .lake/build/new-counts`. The recorder verifies both checkpoint hashes. Only the integer counts and provenance are stored in the repository. Floating-point libraries can change rounding near a boundary. Replay uses the archived counts directly.
