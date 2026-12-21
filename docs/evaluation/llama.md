# Token sampling in llama.cpp

On an Apple M4, the top-40 sampler ran **2.64× faster** and generation after prefill ran **1.045× faster**. With temperature and top-p the ratios were **2.77×** and **1.047×**. Most of the saving came from eliminating low scores before ranking. The generated draw and a [matched C++ lookup](audit.md#applications) delivered nearly identical generation throughput. Without pruning, Kuno took 18.641 µs for top-40 sampling against 18.440 µs upstream.

We also found [a numerical counterexample](#a-change-of-order-can-remove-a-token). At top-p 0.95, rearranging the same 40 scores can exclude a token with about 5% probability. None of the 576 recorded nucleus decisions exhibited that problem.

## Live decoding

The [driver](../../bench/performance/tokens.cpp) loads [TinyStories 15M Q4_0](https://huggingface.co/ggml-org/models/tree/main/tinyllamas) with a 32,000-token vocabulary. Each sampled ID is fed back into the model. The baseline calls the pinned [llama_sampler_sample](https://github.com/ggml-org/llama.cpp/blob/18e1bd7e513971330432b4d0f5b217cf5237dbc1/src/llama-sampler.cpp#L896-L965) on the CPU, with reusable chain storage primed and the seed reset before timing. The other paths read the model's logits and return an ID to the same decode loop.

| Chain | llama.cpp tokens/s | Kuno tokens/s | Speedup | Range across processes |
|---|---:|---:|---:|---:|
| Top 40 → categorical | 3,770 | 3,941 | 1.045× | 1.042–1.058× |
| Top 40 → temperature 0.8 → top-p 0.95 → categorical | 3,776 | 3,955 | 1.047× | 1.045–1.050× |
| Full vocabulary → categorical | 3,158 | 3,192 | 1.011× | 1.011–1.022× |

Each timing includes 64 samples, 64 one-token evaluations and final synchronization, continuing even at an end token. It excludes loading, sampler and buffer construction, prompt evaluation and text output. These are steady-state rates on one small model, with a single CPU thread, Metal disabled and no batching across requests. Larger models can spend a much smaller fraction of time sampling.

## Where the time goes

The isolated sampler replays stock model logits captured separately for each configuration, prompt and process. It includes candidate preparation, filtering, random generation and fresh table construction on each step. The baseline materializes the vocabulary and calls upstream sampler stages. Live decoding uses the upstream chain directly.

| Work per token, µs | llama.cpp | Prune only | Kuno without pruning | C++ | Kuno | Stock / Kuno |
|---|---:|---:|---:|---:|---:|---:|
| Sample top 40 | 18.440 | 7.180 | 18.641 | 6.962 | 6.992 | 2.637× |
| Sample nucleus | 18.237 | 6.735 | 18.186 | 6.783 | 6.579 | 2.772× |
| Sample full vocabulary | 70.154 | — | — | 66.452 | 66.238 | 1.059× |
| Decode top 40 | 265.266 | 253.511 | 265.048 | 253.814 | 253.764 | 1.045× |
| Decode nucleus | 264.821 | 253.012 | 264.018 | 253.051 | 252.872 | 1.047× |
| Decode full vocabulary | 316.661 | — | — | 313.538 | 313.275 | 1.011× |

Pruning alone keeps the upstream temperature, nucleus and categorical stages. Kuno without pruning keeps full candidate materialization and upstream top-k. The last two paths share all preparation and differ only in the lookup, `std::upper_bound` versus the generated weighted entry. No pruning applies to the full-vocabulary rows. The token-only paths can omit writing normalized candidate probabilities back to the caller.

Pruning with the original draw already saves 11.26 µs per top-40 sample. Substituting just the Kuno path without pruning slightly slows that sampler. With the same preparation, Kuno and C++ differ by less than 0.1% in median live throughput on every chain. The evidence supports a competitive checked lookup and a useful application rewrite. It gives little reason to expect faster generation from replacing the lookup alone.

### Measurement and replay

The [archive](../../bench/results/llama-m4/run.json) uses three fresh processes, three prompts, two warmup rounds and nine measured rounds per prompt in each process. Methods run in shuffled order with matching seeds. Each cell is the median of 81 block averages. Rates are reciprocals of those medians, and ratios divide the two medians. The ranges are the smallest and largest per-process ratios. They are descriptive and can differ from a pooled ratio.

- All **15,552** paired live token IDs matched llama.cpp, as did 15,552 IDs in timed replay. The C++ and generated lookups agreed throughout. Paired agreement does not imply equal distributions.
- The separate [trace audit](../../bench/results/llama-m4/audit.csv.gz) checked 1,728 steps. The retained top-40 IDs matched upstream throughout. No tie fallback was needed in the trace audit. During timed live decoding each pruning path fell back on the same two nucleus steps, with seeds 1143 and 211144. Synthetic checks exercise partial blocks, ties, masks, one candidate and exact cut boundaries.
- For the 576 nucleus steps, the archive stores all 40 binary32 weights in hexadecimal. The [report](../../bench/performance/tokens.py) recomputes the shortest prefix with exact fractions and independently replays strict crossing from the word and the prepared binary64 sums. Both implementations agreed with the exact reference on every step. The retained count ranged from 1 to 33, including 134 singleton decisions.
- Each generated draw consumes one 64-bit word, formed from two successive 32-bit MT19937 outputs, low half first. The cursor check includes singleton rows. The pinned [dist sampler](https://github.com/ggml-org/llama.cpp/blob/18e1bd7e513971330432b4d0f5b217cf5237dbc1/src/llama-sampler.cpp#L1157-L1176) requests one uniform double even for a singleton. A counting replica of that standard-library draw used 8,192 engine calls for 4,096 doubles on this build. The library's private engine was not instrumented. There is no observed random-word saving.

## A change of order can remove a token

Consider the shortest descending prefix whose mass reaches top-p, with at least one token. Fix the weights to the actual binary32 exponentials produced on this host. Sum those stored numbers as exact fractions. This reference isolates accumulation and comparison error from any approximation in the exponential.

Use 40 scores, one at 0, one at −2.94445 and 38 at −17. Move the peak from slot 0 to slot 39, leaving the runner-up in slot 1. Call [llama.cpp top-p](https://github.com/ggml-org/llama.cpp/blob/18e1bd7e513971330432b4d0f5b217cf5237dbc1/src/llama-sampler.cpp#L1556-L1606) with `sorted=false` and `min_keep=1`. Both inputs represent the same scores up to permutation.

| Top-p | Other scores besides the peak | Peak first | Peak last | Exact reference | Double prefix, both orders |
|---|---|---:|---:|---:|---:|
| 0.95 | One −2.94445, 38 at −17 | 1 | 2 | 2 | 2 |
| 0.999999 | All 39 at −17 | 1 | 12 | 16 | 16 |

The [softmax normalizer](https://github.com/ggml-org/llama.cpp/blob/18e1bd7e513971330432b4d0f5b217cf5237dbc1/src/llama-sampler.cpp#L289-L319) accumulates in binary32 before sorting. Each tail weight is about 4.14 × 10⁻⁸. Adding a weight that small to a sum just over 1 can round back to the same sum. With the peak first, the computed peak probability is 0.950000525. With the peak last it is 0.949999094. The exact ratio on the stored weights is 0.949999098. The cutoff falls between these values. After renormalization the second token gets **about 5% versus zero**. The second example also stresses the accumulation of normalized probabilities.

These are [reproduced numerical discrepancies](../../bench/results/llama-m4/cases.csv) under the shortest-prefix specification. The first ordering is also descending, as it would be after top-k. This experiment makes no claim about the frequency of such inputs in normal generation or the behavior of other versions.

## What Lean verifies

The client asks for one token ID from a nonempty list. Scores are finite or masked by negative infinity, with at least one finite score. Equal scores use a fixed ranking. The [application module](../../Kuno/Applications/Tokens.lean) separates three obligations.

1. **Pruning.** Split the vocabulary into disjoint blocks of 128. Find the 40th largest block maximum. At least 40 distinct positions reach that score, one per qualifying block. `prune` proves that keeping all scores at or above such a threshold preserves the first 40 positions in ranked order. The host skips whole blocks, compacts survivors, then asks [llama.cpp for the best 41](https://github.com/ggml-org/llama.cpp/blob/18e1bd7e513971330432b4d0f5b217cf5237dbc1/src/llama-sampler.cpp#L194-L215). Ties within the winners or across the cutoff trigger a full upstream top-k call to preserve its tie policy.
2. **Nucleus selection.** For unnormalized prefix mass `s` and total `T > 0`, the first `s / T ≥ p` is the first `s ≥ pT`. With retained total `R`, renormalization gives `(s / T) / (R / T) = s / R`. `nucleus` proves these identities over the reals. The host computes each exponential once and reuses the binary64 sums for the final draw.
3. **Drawing a token.** Let `M = 2⁵³`. For each prepared cumulative probability `q` except the implicit final 1, store `ceil(Mq)`. For a uniform ticket `j`, the first cut strictly above `j` is the first `q > j/M`. A row with endpoints `p,q` gets exactly `[ceil(Mp), ceil(Mq))`. Equal endpoints give zero tickets. `error` bounds the absolute probability error of any such interval by **less than 2⁻⁵³** relative to the supplied endpoints. A tiny positive interval can still round to zero tickets.

`valid` discharges the weighted sampler's table obligations. `tickets` uses the relational division rule to group 2,048 consecutive words per ticket. `compiled` connects the scheduled weighted entry to the Kraken x86-64 semantics. With one input word the returned index uses the high 53 bits, the table is unchanged, and the cursor is 1. Looking up the token ID under a uniform word gives the grid law.

The proof assumes ordered cumulative probabilities in [0,1], valid machine inputs and a valid code layout. The host's block search, ranking implementation, floating-point operations, pseudorandom engine, token lookup code and experimental ARM64 translation are outside the machine theorem. The rounding bound excludes softmax, top-p and floating-point prefix errors. The proof gives no bit-for-bit equivalence with llama.cpp.

### What a caller can observe

- **Temperature.** The [positive-temperature path](https://github.com/ggml-org/llama.cpp/blob/18e1bd7e513971330432b4d0f5b217cf5237dbc1/src/llama-sampler.cpp#L266-L288) divides logits by temperature. A nonpositive value keeps the first maximum and masks the rest. The benchmark uses positive temperature **before** top-p. Moving it after top-p can change the support. This is an explicit sampler chain, independent of the defaults in any particular CLI.
- **Categorical draw.** [Upstream dist](https://github.com/ggml-org/llama.cpp/blob/18e1bd7e513971330432b4d0f5b217cf5237dbc1/src/llama-sampler.cpp#L1157-L1218) uses a binary64 target and the first running sum greater than or equal to it. The grid uses strict crossing. At a forced zero target, the inclusive test would admit a leading masked row. The regression checks the Kuno kernel at zero, repeated cuts, exact midpoints and the final ticket. We did not observe a llama.cpp RNG seed producing that masked outcome.
- **Speculation.** The [matching path](https://github.com/ggml-org/llama.cpp/blob/18e1bd7e513971330432b4d0f5b217cf5237dbc1/common/sampling.cpp#L704-L730) samples from the target and compares the ID with the draft. The [rejection path](https://github.com/ggml-org/llama.cpp/blob/18e1bd7e513971330432b4d0f5b217cf5237dbc1/common/sampling.cpp#L741-L847) also reads candidate probabilities, applies grammar masks and samples positive residual mass on rejection. Omitting the probability array would break that interface. This study covers ordinary token-only decoding. The [integer recovery study](../samplers/weighted-recovery.md) has a separate contract.

### Verification effort

Relative to `ee4c41a`, this application adds one [188-line Lean module](../../Kuno/Applications/Tokens.lean), 135 lines excluding blanks and comments, with eight public theorems and three private lemmas. It reuses the weighted sampler, relational rules, scheduler, language and compiler unchanged. The [C++ driver](../../bench/performance/tokens.cpp), [collection and replay script](../../bench/performance/tokens.py), import and tests are counted separately.

## Reproduction

The [summary](../../bench/results/llama-m4/summary.csv) can be regenerated from the [raw timings and token IDs](../../bench/results/llama-m4/trials.csv.gz), probes and trace audit using Python 3.9 or later. This command verifies the archive digests, matched trials, seeds, token comparisons and exact reference checks without loading a model.

```sh
python3 bench/performance/tokens.py --report bench/results/llama-m4
```

For fresh measurements, start from the repository root with Lean dependencies available, Clang, CMake and Ninja installed. The following commands use a new local asset directory. The [manifest](../../bench/results/llama-m4/run.json) pins the model digest and records compiler flags, library and object hashes. The measured binary uses Apple Clang 17 and the experimental [ARM64 translation](../../bench/performance/arm64.py) of schedule `p914_draw_scratch`.

```sh
export LEAN_NUM_THREADS=1
lake build Kuno CompilerTests
lake env lean --run tests/CompilerGate.lean --choices
A="$PWD/.lake/build/llama/assets"
mkdir -p "$A"
git init -q "$A/llama.cpp"
git -C "$A/llama.cpp" fetch --depth 1 https://github.com/ggml-org/llama.cpp 18e1bd7e513971330432b4d0f5b217cf5237dbc1
git -C "$A/llama.cpp" checkout --detach FETCH_HEAD
curl -fLSs https://huggingface.co/ggml-org/models/resolve/main/tinyllamas/stories15M-q4_0.gguf -o "$A/model.gguf"
cmake -S "$A/llama.cpp" -B "$A/llamabuild" -G Ninja -DCMAKE_BUILD_TYPE=Release \
  -DGGML_METAL=OFF -DGGML_OPENMP=OFF -DGGML_NATIVE=ON -DLLAMA_BUILD_COMMON=OFF \
  -DLLAMA_BUILD_TOOLS=OFF -DLLAMA_BUILD_EXAMPLES=OFF -DLLAMA_BUILD_TESTS=OFF -DLLAMA_BUILD_SERVER=OFF
cmake --build "$A/llamabuild" --target llama -j 1
python3 bench/performance/tokens.py --assets "$A" --cpu "Apple M4" --output .lake/build/llama/results
python3 bench/performance/tokens.py --report .lake/build/llama/results
```

The driver checks that the local standard library's double draws align with pairs of MT19937 words to within one grid step. Other random engine conventions or math libraries may change the comparisons. The full collection process rebuilds the scheduled kernel, runs the [weighted sampler tests](../../bench/performance/choices.py) and writes raw files under the requested output directory. Use `--groups 1 --rounds 1` for a quick functional run.
