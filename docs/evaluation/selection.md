# Choosing a subset sampler

**The scheduled selector was 6.86× faster than Kuno’s plain reservoir at the median across 20 workloads with reusable buffers and random generation.** Against the faster of two Rust APIs it won six workloads. Rust led on the other fourteen. These are Apple M4 development measurements with experimental ARM64 translation.

## What paid off

The first four ratios use Kuno’s reservoir with an empty schedule as the reference. The fifth uses the faster Rust API on each workload with `rand/unbiased` enabled. All entries are medians across the 20 workload ratios. Dispatch includes the runtime decision on each call.

| Cost included | Schedule only | Algorithm only | Both, preselected | Both, dispatch | Dispatch vs Rust | Rust comparisons won |
|---|---:|---:|---:|---:|---:|---:|
| Prefilled tape | 1.54× | 4.36× | 7.54× | 7.45× | 0.67× | 6/20 |
| Generation, reusable buffers | 1.40× | 4.66× | 7.02× | 6.86× | 0.54× | 6/20 |
| Generation, one shot | 1.39× | 3.31× | 4.20× | 3.99× | 0.44× | 3/20 |

With reusable buffers the selector still gave **4.82×** against the *scheduled* reservoir. It beat Rust in four of eleven earlier cases and two of nine additional cases. All six wins held across the three processes. The schedule sped up the selected kernel on 19 inputs. For one of 64 positions, linear Floyd with the schedule achieved 0.97× its empty-schedule speed.

**Sparse samples.** Drawing 1,024 of 131,072 positions took 3.68 µs with Kuno and 9.74 µs with Rust indexed sampling. Bitmap Floyd used 1,024 words against the reservoir’s 130,048. The paired speedup against Rust was 2.64× with reuse and 2.48× one shot. The other one-shot wins were 32 of 4,096 and 64 of 65,536.

**Dense samples.** Partial Fisher–Yates was fastest among the measured Kuno kernels on all seven workloads where the selector chose it. For 32,768 of 65,536 positions, the preselected shuffle took 76.1 µs, the reservoir 108.7 µs and bitmap Floyd 167.7 µs. The shuffle and bitmap used the same 32,768 random words. The dispatched shuffle took 78.7 µs against Rust’s 32.5 µs. Further work on dense sampling has to address the kernel and its memory traffic. The dispatch decision accounts for very little of the gap.

**Budget and selection.** Restricting workspace to the output alone reduced reusable-buffer wins to two. Allowing a bitmap restored six wins. The full budget preserved those six and substantially improved several dense cases. The heuristic picked the fastest measured scheduled method on 18 of 20 workloads, using median time with reuse. It missed a faster shuffle at 96 of 1,024 and a faster scan at 8 of 32,768. The isolated fixed-shape decision cost a median **0.93 ns** across workloads, ranging from 0.55 to 1.17 ns. Whole-call differences between direct and dispatched runs can be negative due to timing noise.

**Sensitivity.** The standard rand build gave seven wins with reuse and three one shot. At 100 of one million, Kuno took 2.19 µs against 2.01 µs with unbiased Rust ranges (0.92×) and 2.16 µs against 3.20 µs in the standard build (1.49×). The earlier [three-algorithm comparison](../samplers/subsets.md#measurements) and a short-block pilot also favored Kuno here. This input is sensitive to the comparison setup. A speed advantage on it is not robust. At 16 of 64 the standard-build interval also crosses parity.

## All 20 workloads

The first eleven rows repeat the earlier workload sizes. The last nine add new sizes. Schedule, Algorithm, Both and Dispatch use the plain Kuno reservoir as reference and include generation with reuse. The last two ratios compare runtime dispatch to the faster Rust API in the corresponding mode. The API column names the reusable-buffer reference. Shuffle means partial Fisher–Yates. Ratios above one favor Kuno. The [full summary](../../bench/results/selection-m4/summary.json) includes absolute times, batch ratios, both Rust comparisons, words consumed and restricted budgets.


| *n* | *k* | Method | Schedule | Algorithm | Both | Dispatch | Rust API | Reuse vs Rust (95%) | One shot vs Rust |
|---:|---:|---|---:|---:|---:|---:|---|---:|---:|
| 64 | 1 | Scan | 1.20× | 13.06× | 12.57× | 12.35× | Index | 1.64× (1.592–1.674) | 0.47× |
| 64 | 16 | Shuffle | 1.40× | 3.93× | 5.52× | 5.39× | Index | 1.03× (1.025–1.053) | 0.56× |
| 64 | 63 | Reservoir | 1.71× | 1.00× | 1.71× | 1.72× | Stream | 0.33× (0.327–0.342) | 0.46× |
| 4,096 | 32 | Bitmap | 1.26× | 42.53× | 82.39× | 81.67× | Index | 1.87× (1.809–1.892) | 1.15× |
| 4,096 | 512 | Shuffle | 1.37× | 6.10× | 8.53× | 8.33× | Index | 0.45× (0.443–0.447) | 0.35× |
| 4,096 | 2,048 | Shuffle | 1.60× | 1.56× | 2.20× | 2.19× | Index | 0.47× (0.455–0.469) | 0.44× |
| 4,096 | 4,064 | Reservoir | 2.19× | 1.00× | 2.19× | 2.16× | Stream | 0.57× (0.559–0.575) | 0.53× |
| 65,536 | 64 | Bitmap | 1.29× | 293.97× | 472.02× | 473.85× | Index | 2.27× (2.199–2.296) | 1.56× |
| 65,536 | 32,768 | Shuffle | 1.65× | 1.52× | 2.32× | 2.30× | Index | 0.42× (0.410–0.436) | 0.41× |
| 65,536 | 65,504 | Reservoir | 4.67× | 1.00× | 4.67× | 4.76× | Stream | 0.30× (0.295–0.311) | 0.42× |
| 1,000,000 | 100 | Bitmap | 1.31× | 888.25× | 1,052.01× | 1,010.44× | Index | 0.92× (0.908–0.956) | 0.41× |
| 257 | 4 | Scan | 1.22× | 21.23× | 26.35× | 25.91× | Index | 1.07× (1.052–1.106) | 0.45× |
| 1,024 | 96 | Bitmap | 1.39× | 5.39× | 9.19× | 9.22× | Index | 0.46× (0.456–0.478) | 0.40× |
| 1,024 | 128 | Shuffle | 1.39× | 6.85× | 9.00× | 9.00× | Index | 0.51× (0.502–0.526) | 0.40× |
| 8,192 | 3,072 | Shuffle | 1.48× | 2.61× | 3.71× | 3.72× | Index | 0.48× (0.466–0.478) | 0.39× |
| 8,192 | 4,608 | Reservoir | 1.92× | 1.00× | 1.92× | 1.96× | Index | 0.54× (0.528–0.555) | 0.48× |
| 32,768 | 8 | Bitmap | 1.28× | 733.17× | 931.48× | 902.52× | Index | 0.54× (0.525–0.553) | 0.27× |
| 131,072 | 1,024 | Bitmap | 1.26× | 43.90× | 82.62× | 82.94× | Index | 2.64× (2.622–2.708) | 2.48× |
| 131,072 | 98,304 | Reservoir | 2.43× | 1.00× | 2.43× | 2.42× | Stream | 0.73× (0.711–0.746) | 0.75× |
| 1,000,000 | 500,000 | Shuffle | 1.60× | 1.38× | 2.23× | 2.21× | Index | 0.45× (0.441–0.459) | 0.37× |

## What the experiment measures

The client asks for an unordered set of *k* distinct positions among *n* known rows. The [Lean selector](../../Kuno/Samplers/Selection.lean) chooses a method using *n*, *k* and available workspace. Its proof covers the final distribution under unlimited independent refill and the scheduled Kraken result on each admissible tape. It makes no prediction about speed. See the [algorithm and proof guide](../samplers/subsets.md#choosing-with-a-memory-budget).

We measured the [eleven earlier cases](../samplers/subsets.md#measurements) and nine additional sizes. The policy and workloads were fixed before this run. These are development results on an Apple M4. The harness runs an experimental [ARM64 translation](../../bench/performance/arm64.py) of Kuno’s x86-64 listings and native Rust. The translator, Rust driver, allocator and random source are outside the Lean proof. Native x86-64 performance is unmeasured.

### Comparisons

The baseline is reservoir sampling with an empty schedule. All four combinations use the same scratch ABI. The scheduled version uses the [existing reservoir recipe](../../bench/results/transfer-m4/selected-schedules.json) `p913_r4_plain_scratch` across every method. The second historical schedule is replayed for correctness only. The driver also times each method directly, skipping quadratic scan above 512 outputs.

| Timed path | Algorithm | Compiler schedule | Selection |
|---|---|---|---|
| Baseline | Reservoir | Empty | Fixed |
| Schedule only | Reservoir | Frozen | Fixed |
| Algorithm only | Chosen | Empty | Before timing |
| Both | Chosen | Frozen | Before timing |
| Dispatch | Chosen | Frozen | Every call |

The dispatch path chooses among reservoir, linear Floyd, bitmap Floyd and partial Fisher–Yates. We time three budgets beyond the output. **Tight** supplies zero additional words. **Table** supplies 65 + ⌊*n*/64⌋ words. **Dispatch** supplies the larger of that amount and *n* − *k*. An implementation allocates only its required data. The paired difference from a preselected invocation measures dispatch in context, including timing noise. A second probe times 16,384 calls to the dispatcher on the same shape against returning the precomputed method, alternating the order. The probe includes the Rust optimizer barriers on the inputs. It estimates the cost of a predictable choice.

The [Rust harness](../../bench/upstream/subsets.rs) uses rand 0.9.2 with `SmallRng`. It calls `IteratorRandom::choose_multiple_fill` over a range of 64-bit row IDs and `seq::index::sample`. The indexed API allocates its result and can use 32-bit indices. Both upstream APIs have their own ordering behavior. The comparison accepts any order. The faster Rust API is selected by median time separately for each input and mode.

* **Kernel** uses a prefilled random tape and reusable data buffers.
* **Generated** uses fresh words from the same seeded generator and reuses allocations. Kuno fills a tape, while Rust draws directly.
* **OneShot** includes generation and fresh allocation and release of the output, scratch and Kuno tape for each call.

Every mode charges bitmap clearing and identity-array initialization on every attempt. Initialization of reusable one-hot masks is outside the repeated-call timing. A short tape extends the original prefix and restarts the call. Partial Fisher–Yates returns a slice of the initialized array. No result requires a sorting or copying pass.

### Measurement protocol

Each configuration runs three processes. Each process shuffles the workload order, rotates the methods and modes, discards four warm-up rounds and retains 20 rounds per input. Alternatives within a round start from the same seed and use the same call count. A pilot exposed timer quantization on sparse inputs. We increased the number of calls per timing block and reran both configurations with the original policy and workload list. Speedups are medians of paired reference time divided by measured time. Values above one favor the measured version. Intervals use 2,000 bootstrap resamples of paired rounds within each process, holding the chosen Rust reference fixed. They describe this run’s variability. Workloads receive equal weight in counts and medians.

The driver compares complete ID lists for live and prefilled calls before timing, checks range and uniqueness, and records rolling checksums of the endpoint IDs and tape consumption during timing. The [independent oracle](../../bench/performance/subsets.py) checks full buffers, rejected draws, interrupted calls and invalid sizes. The Rust dispatch policy is a separately tested mirror of Lean. The driver compares choices and memory costs against Lean before timing.

### Reproduce

The [primary archive](../../bench/results/selection-m4) enables `rand/unbiased`. The [standard archive](../../bench/results/selection-m4/standard) uses the historical rand settings. Each includes the raw paired rounds, summaries, seeds, choices, compiler schedules, tool versions and file hashes. Recompute the summaries without compiling or timing anything.

```sh
python3 bench/performance/selection.py --report bench/results/selection-m4
python3 bench/performance/selection.py --report bench/results/selection-m4/standard
```

Run new measurements from the repository root with Clang, Cargo and the locked crates. Supply `--fetch` on a first run if the crates are missing.

```sh
lake build CompilerTests
python3 bench/performance/selection.py --unbiased --check
python3 bench/performance/selection.py --unbiased --output .lake/build/selection-unbiased
python3 bench/performance/selection.py --output .lake/build/selection-standard
```
