# What can we attribute to Kuno?

**Start with the paired shuffle and subset selection.** Both have distributional rewrites between executable Kuno programs, a correctness argument for the compiled result, and measurements that change the algorithm while keeping the implementation framework fixed. DuckDB and PyG are the strongest application candidates. Their present speedups include work performed outside the verified compiler.

The evidence was reviewed against the project at `36b423f` and the new [CUDA study](multinomial.md). The archived times are Apple M4 measurements of experimental ARM64 code. The [compiler theorem](../compiler.md#preconditions-and-trust) covers Kraken x86-64 under its input and layout assumptions. Neither the assembler nor the ARM64 translator follows from that theorem.

## Separate the three comparisons

| Question | Comparison | What it establishes |
|---|---|---|
| Does the transformation help? | Same setup, caller and schedule, original vs rewritten Kuno | Change in time or random words caused by the algorithm under this workload. |
| What does compilation cost? | Same algorithm with matching setup, Kuno vs handwritten implementation | Cost of the generated implementation, including any different tape handling. A schedule-only comparison further isolates compiler passes. |
| Does an application benefit? | Real upstream call vs integrated replacement, with a second replacement using matched C++ | User-visible effect of the whole strategy and how much remains when the generated routine is removed. |

Matching hand code can be a good verification result. A win over the upstream API alone cannot tell us whether compilation, a better sampler, caching, or restructuring the caller caused it.

## What does the logic contribute?

The common specification is an equality of observed exit laws. The [rewrite interface](../proofs.md) accepts a direct equality, a coupling or the conclusion of a relational derivation. The [compiler](../../Kuno/Compiler.lean) takes a concrete execution and has no dependency on the probabilistic calculus.

| Proof obligation | Evidence in this tree |
|---|---|
| Match loops or unequal numbers of reads | [Remainder vs multiply-high](../../Kuno/Samplers/Integers.lean) uses `Align.retry`. [Packing](../../Kuno/Samplers/Packing.lean) uses `inputs_pair` and `Align.fuse`. These proofs relate states, including the unread inputs. |
| Change the space of uniform tickets | [Shuffle](../../Kuno/Samplers/Shuffle.lean), [subsets](../../Kuno/Samplers/Subset.lean), [ranked recovery](../../Kuno/Samplers/Recovery.lean) and [token division](../../Kuno/Applications/Tokens.lean) use derived rules. Each still needs a problem-specific counting or bijection argument. |
| Preserve private randomness across calls | [Recycling](../proofs.md#what-the-two-proofs-cost) needs a joint invariant conditioned on public history. Direct and relational proofs share the mathematics. The loop proof takes eight lines directly, five with an existing rule or 29 including the new rule. |
| Check a caller's stronger claim | [The ticket study](proof-study.md) changes which fields are visible. Revealing the proposal in ranked recovery can invalidate an otherwise legal optimization. Across four examples pRelOL saved three proof lines given the shared mathematical lemmas. These counts do not measure author time. |

The [dependency check](../../tests/DerivationGate.lean) follows selected compiled results back to ticket proofs and checks the intended rule dependencies. It rejects appeals to relative completeness in these derivations. The [axiom check](../../tests/AxiomGate.lean) allows only propositional extensionality, classical choice and quotient soundness. Neither check verifies external RNGs, shared-memory protocols, host preprocessing or assembly encoding. The evidence supports keeping the relational rules optional.

## Applications

The table uses the median of per-workload time ratios, computed independently in each column from [archived measurements](README.md#recompute-archived-summaries). A ratio above one favors the denominator. The final column counts strict median wins, including tiny differences that may be timing noise. Cases have equal weight within each row. There is no pooled headline speedup.

| Workload | Cases | Stock / Kuno | Stock / C++ | C++ / Kuno | Kuno faster than C++ |
|---|---:|---:|---:|---:|---:|
| DuckDB, k = 10 | 12 | 0.9528× | 0.9529× | 1.0064× | 8/12 |
| DuckDB, k ≥ 100 | 57 | 1.0326× | 1.0366× | 0.9952× | 16/57 |
| PyG, real graphs | 12 | 27.9504× | 34.0457× | 0.9214× | 1/12 |
| PyG, loss and backward | 2 | 2.4979× | 2.5224× | 0.9903× | 1/2 |
| PyG, ten epochs | 2 | 2.5180× | 2.5320× | 0.9944× | 0/2 |
| PyG, synthetic | 21 | 318.8064× | 366.0944× | 0.9404× | 3/21 |
| Distributed, sampler | 16 | 2.0885× | 2.3967× | 0.8710× | 1/16 |
| Distributed, full loader | 8 | 1.2284× | 1.2116× | 0.9798× | 3/8 |
| llama.cpp, sampler | 3 | 2.6372× | 2.6488× | 1.0032× | 2/3 |
| llama.cpp, decode | 3 | 1.0453× | 1.0451× | 1.0007× | 3/3 |

These are 136 comparable workloads from 142 recorded. Six synthetic PyG cases returned a short sample or exhibited the fixed-prefix issue and are excluded here. The [graph report](graph.md#synthetic-density-sweep) keeps those diagnostics. Graph sampling and loss rows use the reused index, and training includes a build. DuckDB rows assume the snapshot check is amortized. The stock algorithms can differ from the target law, so this comparison concerns runtime. C++ here means replacing the generated routine inside the same application strategy. For the first two applications it uses the same method chosen by Kuno at planning time.

### Flagship candidates

**[DuckDB](database.md#what-kuno-proves).** Replace an ideal reservoir scan with uniform position sampling and a join. Under a stable dense snapshot, [`Database.compiled`](../../Kuno/Applications/Database.lean) preserves the unordered bag of values, including duplicates. Kuno compiles ID generation. DuckDB runs the SQL join, and the caller certifies the snapshot. For TPC-H at one million rows, the reservoir, C++ join and Kuno join took 791.91, 66.43 and 66.10 ms. Across the 57 larger requests ID generation took a median 0.70% of the call. Across all 69 workloads Kuno won 34 against stock and 25 with one snapshot check charged. The empirical reservoir bias is separate from the proof about an ideal scan. Compare two generated ID algorithms through the **same** join before crediting a particular sampler.

**[PyTorch Geometric](graph.md#training-results).** Sample a uniform subset of ranks and map them bijectively to missing edges. [`Graph.compiled`](../../Kuno/Applications/Graph.lean) covers the rank sampler and mathematical lookup for a fixed directed graph. NumPy builds the index and maps ranks to edges. Reusing the index avoids scanning the graph per draw. On Email, ten epochs took 96.56 ms with the faster PyG method, 39.48 with C++ and 39.88 with Kuno. At 8,192 DBLP negatives, Kuno's linear membership path took 23.13 ms against 5.30 for C++ and 0.39 for NumPy with the same index. The exact uniform-set contract is stronger than merely returning valid negatives. The next useful comparison would keep indexing fixed and change only the verified membership algorithm.

### Supporting integrations

**[DistributedSampler](distributed.md#sampling-alone).** Kuno compiles the shuffle and proves the joint rank streams from an agreed immutable permutation, including padding and dropping. The [rank proof](../../Kuno/Applications/Distributed.lean) assumes agreement. Python publication, barriers, slicing and the loader are external. With eight local ranks on DBLP, stock took 56.28 ms per batched epoch. Shared PyTorch took 18.54, shared C++ 17.15 and shared Kuno 18.26. Sharing and avoiding full Python lists explain most of the gain. The epoch mismatch is a caller error. No concurrent protocol theorem is claimed.

**[llama.cpp](llama.md#where-the-time-goes).** [`Tokens.compiled`](../../Kuno/Applications/Tokens.lean) covers the final draw from ordered cumulative probabilities. The pruning rule and exact-real nucleus identities have separate proofs. The host performs the SIMD filtering, ranking, floating-point preparation and ID lookup. Top-40 sampling took 18.440 µs upstream, 7.180 with pruning alone, 6.962 with pruning and C++, and 6.992 with pruning and Kuno. Kuno without pruning took 18.641 µs. The order-sensitive top-p example motivates checking the input table. Grid correctness cannot recover a token discarded earlier.

### Exploratory

**[CUDA multinomial](multinomial.md).** The source audit, precision probes, four-lane ticket proof and CPU-side Kraken tests answer different questions. No Kuno CUDA program, device measurement, generator proof or cross-thread verification is present. This study contributes no speedup to the table.

## All generated samplers

The first column uses the exact names exported by the [compiler checks](../../tests/CompilerTests.lean). The [audit script](../../bench/performance/audit.py) checks that each sampler occurs once. The compiler-only probes `stress` and `ctz` are excluded. Related variants share a row. Every entry has executable source and generated-code tests. A **law** below refers to the indicated distribution or semantic relation. **Tested** means that this inventory claims no application-specific distribution theorem for that entry. Generic per-tape compiler correctness alone cannot establish an intended distribution.

### Flagship candidates

<!-- entries -->
| Entries | Original, change and public contract | What is proved and what pays |
|---|---|---|
| `single_shuffle`, `gcc_shuffle`, `mul_shuffle` | Replace individual Fisher–Yates indices by a uniform joint rank, then replace rank division by two products. Retain the completed permutation under refill. | [Compiled law and checkpoint proof](../samplers/shuffle.md#what-lean-proves) for all three. At 4,096 rows prefilled, 2,947 / 2,904 / 1,860 ns. Most time saved here comes from the arithmetic change. Pairing also cuts accepted-word demand. Caller refill and initialization are external. |
| `reservoir`, `floyd`, `floyd_bits`, `partial_shuffle` | Replace streaming Algorithm R with known-size subset selection, change membership or read the complementary shuffle suffix. Hide order, cursor and scratch. | [Compiled uniform-set law](../samplers/subsets.md) and checked memory budget. [Twenty workloads](selection.md) with generation and reused buffers give 1.40× schedule alone, 4.66× algorithm alone and 6.86× combined with dispatch versus plain Kuno reservoir. Six wins over the faster Rust API. Allocation and external dispatch matter. |
| `weighted`, `inverse`, `integer_alias` | Replace a CDF search with an inverse table or an integer alias lookup. Preserve label mass. Finite callers can distinguish changed rejection rates. | [Weighted](../../Kuno/Samplers/Weighted.lean) and [alias](../../Kuno/Samplers/Alias.lean) laws and compiled lookups. The [27.13× compact hot case](../rewrites.md) mainly removes search. [Build-inclusive measurements](../samplers/weighted-recovery.md#weighted-choice) lose frequently. Host construction and update code remain outside the machine proof. |
| `speculative`, `spec_cdf`, `ranked` | Replace an independent recovery scan with prepared prefixes and then rank the rejected decision across all excess draft mass. Keep acceptance and token jointly, hide the proposal. | [Compiled laws](../../Kuno/Samplers/Recovery.lean) assume balanced integer tables and caller tickets. [Prepared delayed recovery](../rewrites.md) beat ranking on two synthetic cases despite consuming more words. [Recorded distributions](../samplers/weighted-recovery.md) expose quantization and table setup. No inference-loop speed claim. |

### Supporting examples

| Entries | Original, change and public contract | What is proved and what pays |
|---|---|---|
| `two_words`, `one_word` | Replace two low halves by splitting one word. Keep the joint pair with at least two buffered words and a hidden cursor. | [Compiled saving of one word](../../Kuno/Samplers/Packing.lean). Replay and short tapes distinguish the programs. No speed claim follows from the saving. |
| `mod`, `mul` | Change the accepted-ticket map from remainder to multiply-high. Keep the finite result, including exhaustion and cursor. | [Relational and compiled result](../../Kuno/Samplers/Integers.lean) under the valid threshold contract. A fixed tape can distinguish them. |
| `rank`, `fused` | Replace division of one joint rank with two multiplies under the valid product bound. | [Pointwise equivalence](../../Kuno/Samplers/Integers.lean) including retry and exhaustion. The arithmetic change itself needs no distributional relaxation. |
| `below`, `gcc_bound`, `cached_bound` | Compute a threshold eagerly, lazily or at setup. The bound and cached threshold must agree. | [Tested ports](../samplers/library-ports.md) with rejection theory for the primitive. [Time / Clang](schedules.md#results) 0.912× lazy and 1.085× cached. No universal speedup or proof of the upstream C++ library. |
| `separate`, `second`, `batch` | Two bounded draws with a resumable second checkpoint versus a single product draw. Observe only the eventual pair. | [Batch law under refill](../samplers/bounded.md), and a separate handwritten machine contract. Generated variants are tested. Changes to failure probability and consumption matter on finite buffers. |
| `gcc_pair`, `mul_pair` | Library-style paired index via division or wide products. Same caller-visible pair on valid inputs. | [Port and differential tests](../samplers/library-ports.md). The standalone rank theorem concerns `rank` and `fused`. [Time / Clang](schedules.md#results) 1.039× and 1.004×. |
| `recycle` | Return a residual uniform integer after revealing a quotient or rejection. Carry its size and public history. | [Conditional uniformity](../proofs.md) and [handwritten contract](../samplers/bounded.md). Tests connect the generated entry on concrete inputs. Refill and use of future residuals need an invariant. |
| `spec_reuse` | Use a local rejection offset only when that row covers the full surplus. | [Counting proof and negative cases](kernels.md) for the restricted transformation. Tested generated guard, no general compiled recovery claim for this entry. |

### Exploratory compiler workloads

The [transfer measurements](transfer.md#timing-results) below compare generated code with independent C compiled by Clang, on prefilled words. Smaller time ratios favor Kuno. These tests exercise compiler passes. The sampler-specific proof for reservoir is counted above.

| Entries | Source task and intended output | Evidence and limitation |
|---|---|---|
| `geo` | Count trailing zeros across words. | Tested count and exhaustion. Caller must avoid count overflow. |
| `cdf`, `search` | Linear subtraction or upper-bound search with a supplied ticket, including the residual. | Tested representations. The verified prepared weighted sampler has a separate interface. |
| `alias` | Choose using supplied masked columns and cutoffs. | Tested lookup. The integer alias construction theorem applies to `integer_alias`. |
| `dice` | Fast Dice Roller on one supplied word. | Tested bounded bit consumption. No refill-law comparison here. |
| `shuffle` | Descending active-prefix swaps. | Tested checkpoint path. The compiled permutation theorem above covers the other shuffle family. |
| `debias` | Fair bit from unequal biased flips. | Tested, 1.434× Clang time. |
| `disk` | Rejection of points outside a quarter disk. | Tested, 1.302×. |
| `ruin` | Stopped fair walk with absorbing boundaries. | Tested, 4.295×. |
| `dropout` | Compact indices retained by Bernoulli draws. | Tested, 1.425×. |
| `rounding` | Stochastic rounding of Q32.32 inputs. | Tested, 19.230×. This is a substantial regression. |
| `urn` | Count red balls drawn without replacement. | Tested simulation, 2.016×. [Faster library algorithms](upstream.md) avoid simulating every draw. |
| `walk` | Move through a sparse graph using bounded indices. | Tested, 1.031×. |
| `bootstrap` | Sum observations sampled with replacement. | Tested, 1.502×. |
| `systematic` | Select particle ancestors using one random offset. | Tested, 1.025×. |
<!-- /entries -->

The three independent [handwritten kernels](../samplers/bounded.md) have register-level probability contracts. The [SIMD experiment](../../Kuno/Samplers/Packing.lean) proves the unpacked fields and tests a fixed program. These are cross-checks outside the generated entry count. The adaptive [recycling argument](../proofs.md) is a separate mathematical example.

## Recheck

```sh
python3 bench/performance/audit.py
lake build CompilerTests
lake env lean --run tests/CompilerGate.lean
python3 bench/performance/audit.py --check .lake/build/kuno-samplers.txt
```

The first command replays the archived application reports without timing new code. The final command also verifies this table against the regenerated summaries and the entry names against the compiler catalog.
