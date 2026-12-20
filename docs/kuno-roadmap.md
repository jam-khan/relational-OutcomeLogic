# Kuno research roadmap after Phase 16

**Can a verified change in how a sampler uses randomness make a real caller faster?** For each case, specify what the caller observes, prove the replacement preserves that law, compile it to Kraken x86-64 and measure it against a released implementation.

**Phase 17b is complete. Next is Phase 17c.** Combine [checked distributional rewrites](kuno-proof-interface.md) with exact schedules and test an adaptive subset sampler. Physical x86-64 measurements remain in Phase 20.

## Starting point

[Phase 10](kuno-observations.md) defines the observation contracts. [Phase 11](kuno-logic.md) supplies the proof rules and cost reasoning. [Phase 12](kuno-rewrites.md) applies ticket compression to weighted choice and speculative recovery.

The [upstream pilot](kuno-upstream.md) and [Phase 14 study](kuno-subsets.md#measurements) cover 20 distinct inputs with random generation included. Count the two repeated subset sizes only in Phase 14. Kuno beat the fastest tested library on eight inputs. These are development results on the experimental M4 translation. Reserve unseen workloads for the final evaluation before tuning new methods.

## Phase 13 — Verified shuffle and data-loader epoch

[Phase 13 is complete](kuno-shuffle.md). The single and paired shuffles produce a uniform permutation of positions under independent refill. The two paired implementations also agree on partial arrays, resume positions and cursors for every tape. The [epoch client](../clients/epoch.c) now uses paired multiplication. A shared permutation gives each position to exactly one worker.

The [measurements](kuno-shuffle.md#measurements) include a fixed-schedule comparison of all three shuffles and complete epochs against GSL and Rust. They use the experimental ARM64 translation. Keep these workloads in the development set.

## Phase 14 — Sampling without replacement

[Phase 14 is complete](kuno-subsets.md). When the population size is known, reservoir sampling and Floyd’s algorithm give the same uniform subset of positions. The proof covers collisions, empty and full samples, and the stronger per-tape equivalence between scanning and bitmap membership. Counterexamples show why order and cursor visibility matter.

The [M4 study](kuno-subsets.md#measurements) compares both Rust APIs over 11 development inputs. For 32 of 4,096 positions the rewrite cuts the number of accepted draws from 4,064 to 32. The sparse cases benefit from reusable workspace. Rust leads on the middle and dense cases.

## Phase 14.5 — Model x86-64 performance on the M4

The [upstream comparison](kuno-cross.md) covers 61 executed paths across seven implementations. Both CPU models favor Kuno’s paired shuffle under either memory assumption. For 32 of 4,096 positions, changing that assumption reverses the order of Kuno bitmap Floyd and Rust index sampling. The [earlier Clang analysis](kuno-assembly.md) covers a separate pool of 21 kernels.

## Phase 15 — Weighted choice

[Weighted choice](kuno-choices.md#weighted-choice) now has an exact integer alias builder, a scheduled lookup and a common fresh-index law for cumulative search, compact inverse and alias tables. On the M4, Kuno won 8 of 20 inputs at 4,096 draws per build. All eight used the compact inverse. For one adjacent weight swap and one draw, the median speedup was 4.75× over the fastest tested library interface. This update preserves the pair’s combined weight and changes one boundary.

## Phase 16 — Speculative recovery

[Recorded recovery](kuno-choices.md#speculative-recovery) covers 45 quantized draft and target pairs, including deliberately high rejection. Delayed, packed and ranked recovery agree on acceptance and output for private proposals. Ranked reuse can change the joint law with a public proposal. When including the cost of building tables the selector kept delayed recovery at all four reuse levels. The measurements cover integer sampling with live randomness. Decoder throughput remains unmeasured.

## Phase 17 — Choose the proof interface and expose checked optimizations

### 17a — Compare proof approaches

The [Phase 17a study](kuno-proof-study.md) checks all 12 proofs under matching observation and machine contracts. The four local arguments total 39 lines in direct Lean, 36 with pRelOL and 38 with the equational prototype. All three methods rule out four stronger promises. For ranked recovery, each can expose the proposal if at most one proposal value can reject.

### 17b — Decide what to keep

The [stateful comparison and decision](kuno-proof-interface.md) make observed distribution equality the public contract. On a recycling loop, direct Lean took eight lines using an existing semantic theorem. The pRelOL proof took five lines plus a new 24-line derived rule. Both need the same conditional uniformity argument. [Kuno.Rewrite](../Kuno/Rewrite.lean) supports composition, couplings and expected savings. A pRelOL proof can export the same contract.

### 17c — Combine rewrites and schedules

Let a person or agent propose a sequence of transformations. Check the randomness supply, observable outputs, workspace and continuation conditions at each step. Preserve the per-tape compiler guarantee. Measure the probabilistic rewrite alone, scheduling alone and both together against the same starting program.

Test composition on an adaptive subset sampler. Choose among reservoir, Floyd and partial Fisher–Yates using population size, sample size and workspace. Prove a common unordered law and compare with Rust across densities, including one-shot allocation.

## Phases 18–20 — Applications and evaluation

| Phase | Question | Deliverable |
|---|---|---|
| **18. Applications and cleanup** | Do the gains survive a real caller? | Integrate a data-loading path and a second application selected from Phases 15–16. Measure full caller costs. Freeze interfaces, input splits, versions and proof boundaries. Simplify proofs and run the repository checks. |
| **19. Agent evaluation** | Does Kuno help an agent find and verify useful optimizations? | Compare direct Lean with Kuno under identical goals, models and budgets. Give each agent several related tasks in one session. Measure first-use and amortized tokens, elapsed time, retries, proof acceptance and speed of accepted programs. Keep held-out inputs private during search. |
| **20. Native evaluation and paper** | Which claims survive on physical x86-64 hardware? | Run held-out workloads with hardware counters, upstream libraries and matched algorithms. Compare the Phase 14.5 predictions with measurements. Publish setup, memory, words, code size, kernel and application time, uncertainty and regressions alongside the proofs and reproducible artifact. |

## Separate investigations

- **Hypergeometric sampling.** First investigate an exact integer alternative to simulating every draw. NumPy and Rust used roughly three words for the large input. A floating-point rejection algorithm needs an explicit numerical correctness argument before it can support an exact-law claim.
- **Fast loaded dice roller.** Compare random bits and wall time once the weighted study identifies cases where generating randomness dominates.
- **Compiler work.** Keep [branch lowering, counted loops and SIMD](kuno-compiler-backlog.md) available for measured bottlenecks. Native hardware timing remains in Phase 20. The existing per-tape compiler guarantee and the observation contract for each probabilistic rewrite stay separate.
