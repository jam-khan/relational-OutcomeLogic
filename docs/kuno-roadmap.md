# Kuno research roadmap after Phase 12

The central question is whether a verified change in how a sampler uses randomness makes a real caller faster. For each case, specify what the caller observes, derive the optimization with pRelOL, connect the result to scheduled Kraken code and compare it with a released implementation.

## Starting point

[Phase 10](kuno-observations.md) defines the observation contracts. [Phase 11](kuno-logic.md) supplies the proof rules and cost reasoning. [Phase 12](kuno-rewrites.md) applies ticket compression to weighted choice and speculative recovery.

The [upstream pilot](kuno-upstream.md) is the baseline for the next phases. Kuno won four of eleven inputs against the fastest tested library with random generation included. These are synthetic inputs on the experimental M4 translation. Keep them as development cases and reserve new inputs for evaluation.

## Phase 13 — From a uniform permutation to a data-loader epoch

The pilot timed [`mulShuffle`](../Kuno/Lang/Tuned.lean). The [epoch client](../clients/epoch.c) calls [`gccShuffle`](../Kuno/Lang/Production.lean). Establish which guarantees survive that substitution and measure the actual client.

| Step | Deliverable |
|---|---|
| 13a. Specification | Define a uniform permutation of row **positions**, including empty and singleton inputs. Specify the ordered subsequence seen by each worker. Distinguish shared replay from independent per-worker draws. |
| 13b. Sampling proof | Derive the paired Fisher–Yates law from single swaps under independent refill. Prove the joint law of both swap indices and preserve swap order when the two swaps overlap. Exhibit a short tape that distinguishes single from paired draws. |
| 13c. Implementation proof | Lift the [pair identity](../Kuno/Lang/Pair.lean) to the two paired shuffle entries. Check the same tape, cursor, partial array and resume index at every exit. Compose with the [compiler theorem](kuno-compiler.md) and prove that splitting and resuming a tape preserves the result. |
| 13d. Client | Exercise both kernels through the epoch interface. Test odd and even lengths, rejections, chunk boundaries, uneven worker splits and more workers than rows. Check that the workers collectively cover each row exactly once. |
| 13e. Evaluation | Compare single draws, paired division and paired multiplication. Time both the shuffle and a complete epoch including initialization, word generation, refills and batch extraction. Give GSL and Rust the same row and worker contract. |

Phase 13 is complete when the final permutation law reaches the decoded machine result, replay and refill tests pass, and the epoch measurements explain how much of the kernel gain survives. Report which caller properties are tested and which are proved.

## Subsequent phases

| Phase | Research question | Deliverable |
|---|---|---|
| **14. Sampling without replacement** | When can a client replace a streaming reservoir with Floyd’s algorithm? | Prove equality of the unordered subset law for known population size. Cover collisions, empty and full samples, and show why order can distinguish implementations. Compare with Rust's streaming and indexed APIs across sampling densities. The pilot used 4,064 versus 32 words for 32 of 4,096. |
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
