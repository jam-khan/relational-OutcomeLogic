# CUDA multinomial sampling

**A positive probability can disappear when the cumulative table is stored.** In the arithmetic used by the PyTorch 2.8 CUDA path for multiple draws with replacement, weights `[2048, 1, 2047]` can give the middle outcome no interval at all in float16. The exact probability is 1/4096.

This is an offline source and arithmetic investigation on a Mac. We checked exact counts, rounded tables, a Lean probability rule and Kuno's CPU sampler. **No NVIDIA hardware was used.** The [reproduction program](../../bench/performance/multinomial.py) separates the portable model from an optional device test.

## Which operation?

The public [PyTorch 2.8 API](https://docs.pytorch.org/docs/2.8/generated/torch.multinomial.html) takes nonnegative, finite weights with positive row sums. For multiple draws with replacement, the target is an ordered sequence of independent categorical choices conditional on the row. The scope is important because [the dispatcher](https://github.com/pytorch/pytorch/blob/v2.8.0/aten/src/ATen/native/Distributions.cpp#L537-L575) selects different implementations.

| Call or library | Inspected path | Implication |
|---|---|---|
| PyTorch, one draw or no replacement | Divide weights by independent exponential variates, then take argmax or top-k. | The CDF example below does not apply to this path. |
| PyTorch 2.8, replacement and at least two draws | [Normalize rows and store prefixes in the input dtype](https://github.com/pytorch/pytorch/blob/v2.8.0/aten/src/ATen/native/cuda/MultinomialKernel.cu#L383-L449). [Search for the first prefix at least as large as the draw](https://github.com/pytorch/pytorch/blob/v2.8.0/aten/src/ATen/native/cuda/MultinomialKernel.cu#L104-L182). | A repeated interior prefix gives the second category no interval. Returning the last nonzero entry on overshoot cannot repair this. |
| FlashInfer v0.3.1, [sampling from probabilities](https://github.com/flashinfer-ai/flashinfer/blob/v0.3.1/include/flashinfer/sampling.cuh#L788-L832) | One draw shared by a block. [Reduce tiles, scan the crossing tile, check positive weights and select an index](https://github.com/flashinfer-ai/flashinfer/blob/v0.3.1/include/flashinfer/sampling.cuh#L598-L673). | This uses float intermediates, a strict comparison and a last-valid fallback. It has a different endpoint convention and parallel structure. No FlashInfer failure is inferred from the PyTorch example. |

The [PyTorch development source](https://github.com/pytorch/pytorch/blob/main/aten/src/ATen/native/cuda/MultinomialKernel.cu) inspected for comparison already promotes half and bfloat16 tables to at least float. The historical example is version-specific. We do not claim a new upstream discovery or a failure in a current release.

## A three-category test

For `b` significand bits including the leading bit, let `m = 2^b`. Use `[m, 1, m−1]`. All inputs are representable. Every reduction order of the three values gives total `2m` under round-to-nearest, ties-to-even. All three normalized values are also representable. The first two cumulative values are

$$
C_0 = 1/2, \qquad C_1 = 1/2+1/(2m).
$$

At this precision the next representable number above 1/2 is `1/2 + 1/m`. Rounding the midpoint to even stores 1/2 twice. Even an exact intermediate sum cannot prevent this final rounding. The interval `(C₀, C₁]` becomes empty. Moving the unit weight to the first slot restores a nonempty interval.

| Input | Weights | Intended unit mass | Stored first two prefixes | Wider table | Exact tickets out of 2⁵³ |
|---|---|---:|---|---|---:|
| bfloat16 | 256, 1, 255 | 1/512 | 0.5, 0.5 | float32 distinguishes | 2⁴⁴ |
| float16 | 2,048, 1, 2,047 | 1/4,096 | 0.5, 0.5 | float32 distinguishes | 2⁴¹ |
| float32 | 16,777,216, 1, 16,777,215 | 1/33,554,432 | 0.5, 0.5 | float64 distinguishes | 2²⁸ |

The [12 stored cases](../../bench/results/multinomial/precision.csv) vary order and precision. Reachability means that a representable threshold exists in the interval. The model makes no assumption that a given library RNG emits that particular threshold. Different rounding modes, GPU instructions or scans still need device validation.

For these dyadic inputs Kuno can build integer cuts **from the original weights** with no loss. Rounding an already collapsed prefix to a finer grid would preserve the failure. [`Tokens.interval`](../../Kuno/Applications/Tokens.lean) characterizes each ticket interval. The [test vectors](../../tests/CompilerTests.lean) enter the ordinary `weighted` sampler one word below and at each interior boundary. [CompilerGate](../../tests/CompilerGate.lean) compares source and Kraken execution. The Python check independently obtains the expected index from the weight ratio by integer cross multiplication and checks the cursor and memory. All 12 boundary calls passed.

## Reusing four random lanes

The pinned [PyTorch kernel](https://github.com/pytorch/pytorch/blob/v2.8.0/aten/src/ATen/native/cuda/MultinomialKernel.cu#L152-L181) takes only the first output of `curand_uniform4`. A candidate rewrite maps one vector to four distinct sample positions. For `s` draws from a row, it needs `ceil(s/4)` four-lane calls in place of `s` under this simple mapping. Elapsed time and the global generator offset require separate analysis. NVIDIA documents the [vector API and uniform endpoint conventions](https://docs.nvidia.com/cuda/curand/device-api-overview.html).

[`Pack.four_lanes`](../../Kuno/Samplers/Packing.lean) proves the **joint** law for independent uniform finite lanes. Transpose four vectors of four lanes. The first column becomes the first vector. The other twelve coordinates can be discarded by `Draws.of_equiv`. The decoder may observe order or ignore unused tail lanes. The offline checker enumerates all 65,536 binary input matrices. It also checks a negative control that copies lane zero four times. Every position remains fair, yet only two of the sixteen possible tuples remain.

The proof establishes a mathematical rewrite. It gives no seeded replay guarantee, proof of cuRAND independence or guarantee about a subsequent RNG call. PyTorch [reserves offsets per thread](https://github.com/pytorch/pytorch/blob/v2.8.0/aten/src/ATen/native/cuda/MultinomialKernel.cu#L421-L439). Any implementation must assign disjoint subsequences across rows, calls and partial groups, preserve the required generator state contract, and account for synchronization and memory visibility.

## What transfers to a GPU?

| Reusable now | Additional work for verified CUDA |
|---|---|
| Finite ticket distributions, grouping independent lanes, integer CDF search, endpoint and approximation arguments | Floating-point preparation, counter allocation, lane and block mapping, reductions and scans, barriers and races, GPU memory model, and a checked lowering to a device target |

A CPU proof cannot certify a CUDA kernel. For evaluation, compare the actual PyTorch path against the same search with a wider CDF, then independently vary one versus four lanes. Hold weights, endpoint convention and precision fixed for the lane comparison. Test tails of 1–3 outputs, multiple rows, repeat calls and zero weights. Separate table build, hot sampling and the combined call. Include RNG work, bytes, device synchronization and uncertainty. Timing and GPU claims remain open.

## Reproduction

```sh
python3 bench/performance/multinomial.py
lake build CompilerTests
lake env lean --run tests/CompilerGate.lean --choices
python3 bench/performance/multinomial.py --vectors .lake/build/kuno-choices.jsonl
```

On an NVIDIA host with a CUDA-enabled PyTorch install, `python3 bench/performance/multinomial.py --cuda` logs the revision, device, seed, dtype and counts for the two low-precision examples and float32 controls. With 262,144 draws the expected unit counts are 512 and 64. The float32 stress example would expect only 0.0078125 hits at this budget and is excluded. Frequency tests alone cannot prove impossibility. Device runs have not been performed here.

The inspected [PyTorch v2.8.0 file](https://github.com/pytorch/pytorch/blob/v2.8.0/aten/src/ATen/native/cuda/MultinomialKernel.cu) had SHA-256 `2b2c9b0f73c82d70e0e09e127835cbdc633ac9e9d11251c1cdd3fab6e11f23aa`. The [FlashInfer v0.3.1 file](https://github.com/flashinfer-ai/flashinfer/blob/v0.3.1/include/flashinfer/sampling.cuh) had SHA-256 `9a216f5ff3d9e80e2f5831fb85eae7bc33ff774071ba43c0541eb48da431aad0`.
