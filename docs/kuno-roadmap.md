# Kuno research roadmap after Phase 14

The central question is whether a verified change in how a sampler uses randomness makes a real caller faster. For each case, specify what the caller observes, derive the optimization with pRelOL, connect the result to scheduled Kraken code and compare it with a released implementation.

## Starting point

[Phase 10](kuno-observations.md) defines the observation contracts. [Phase 11](kuno-logic.md) supplies the proof rules and cost reasoning. [Phase 12](kuno-rewrites.md) applies ticket compression to weighted choice and speculative recovery.

The [upstream pilot](kuno-upstream.md) is the baseline for the next phases. Kuno won four of eleven inputs against the fastest tested library with random generation included. These are synthetic inputs on the experimental M4 translation. Keep them as development cases and reserve new inputs for evaluation.

## Phase 13 — Verified shuffle and data-loader epoch

[Phase 13 is complete](kuno-shuffle.md). The single and paired shuffles produce a uniform permutation of positions under independent refill. The two paired implementations also agree on partial arrays, resume positions and cursors for every tape. The [epoch client](../clients/epoch.c) now uses paired multiplication. A shared permutation gives each position to exactly one worker.

The [measurements](kuno-shuffle.md#measurements) include a fixed-schedule comparison of all three shuffles and complete epochs against GSL and Rust. They use the experimental ARM64 translation. Keep these workloads in the development set.

## Phase 14 — Sampling without replacement

[Phase 14 is complete](kuno-subsets.md). When the population size is known, reservoir sampling and Floyd’s algorithm give the same uniform subset of positions. The proof covers collisions, empty and full samples, and the stronger per-tape equivalence between scanning and bitmap membership. Counterexamples show why order and cursor visibility matter.

The [M4 study](kuno-subsets.md#measurements) compares both Rust APIs over 11 development inputs. For 32 of 4,096 positions the rewrite cuts the number of accepted draws from 4,064 to 32. The sparse cases benefit from reusable workspace. Rust leads on the middle and dense cases.

## Subsequent phases

| Phase | Research question | Deliverable |
|---|---|---|
| **15. Weighted choice** | Which representation pays for itself at a given table size and reuse count? | Verify integer alias construction and sampling alongside the existing CDF and compact inverse. Account for overflow, zero weights, preprocessing, memory and table updates. Map the crossover points against GSL, `WeightedIndex` and `WeightedAliasIndex`. |
| **16. Speculative recovery** | When can a decoder safely reuse a rejection ticket? | Exercise [ranked recovery](kuno-rewrites.md) with multiple rejecting rows. Compare delayed, packed and ranked recovery including table rebuilds and caller randomness. Use recorded proposal and target distributions with explicit quantization. Preserve the counterexample for exposed proposals. Separate integer-kernel results from any decoder throughput claim. |
| **17. Reusable optimization rules and schedules** | Which transformations transfer across samplers? | Extract common derived rules from 13–16, audit their dependencies, and expose checked recipes with explicit side conditions. Measure the effect of the probabilistic rewrite alone, scheduling alone and both together. Target measured compiler costs such as call overhead and buffer traffic. |
| **18. Applications and cleanup** | Do the gains survive a real caller and unseen inputs? | Integrate the strongest cases into a data-loading path and a second application selected from measured workloads. Freeze input splits, library versions, public interfaces and proof boundaries. Simplify proof scripts, organize examples and run the complete repository checks. |
| **19. Agent evaluation** | Does the framework help an agent find and verify useful optimizations? | Give each agent a bundle of related tasks in one session, with matched budgets and identical semantic goals. Compare direct Lean proofs with Kuno-assisted proofs. Record first-use and amortized tokens, time, retries, proof acceptance and speed of accepted programs. Keep held-out performance inputs private during search. |
| **20. Native evaluation and paper** | Which claims hold on the target architecture? | Run native x86-64 on held-out workloads with hardware counters, upstream C and Rust, and matched-algorithm controls. Report setup, memory, words, code size, kernel and application time, uncertainty and regressions. Use the same frozen contracts in the paper and artifact. |

## Separate investigations

- **Hypergeometric sampling.** First investigate an exact integer alternative to simulating every draw. NumPy and Rust used roughly three words for the large input. A floating-point rejection algorithm needs an explicit numerical correctness argument before it can support an exact-law claim.
- **Fast loaded dice roller.** Compare random bits and wall time once the weighted study identifies cases where generating randomness dominates.
- **Compiler work.** Keep [branch lowering, counted loops and SIMD](kuno-compiler-backlog.md) available for measured bottlenecks. Native hardware timing remains in Phase 20. The existing per-tape compiler guarantee and the observation contract for each probabilistic rewrite stay separate.
