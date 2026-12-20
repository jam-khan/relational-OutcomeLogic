# Kuno research roadmap

**Next is Phase 18.** The [architecture](architecture.md) and [theorem guide](theorems.md) describe what is proved today.

## 17c · Completed

[Call chains](../Kuno/Schedule.lean) check a public observation, random supply and caller memory budget through a sequence of replacements and schedules. The [subset selector](samplers/subsets.md#choosing-with-a-memory-budget) chooses among reservoir sampling, two versions of Floyd and partial Fisher–Yates. Its end-to-end theorem relates the final uniform set law to the chosen scheduled implementation under Kraken’s semantics.

The [selection experiment](evaluation/selection.md) separates the algorithm, compiler schedule, dispatch and allocation effects across 20 workloads. The [ticket comparison](evaluation/proof-study.md) and [recycling loop](proofs.md) support keeping the proof method optional.

## 18 · Applications

Integrate the [data-loader epoch](samplers/shuffle.md) into a caller and select a second application from [weighted choice or speculative recovery](samplers/weighted-recovery.md). Measure full caller costs, including setup and random generation. Freeze workloads, held-out inputs, library versions, public interfaces and proof boundaries before the final evaluation.

## 19 · Agent evaluation

Compare agents working in direct Lean and with Kuno. Give each agent several related tasks in one session, matching goals, models, budgets and proof obligations. Measure first-use and amortized tokens, elapsed time, retries, proof acceptance and speed of accepted programs. Keep held-out workloads private during search.

## 20 · Native evaluation and paper

Use physical x86-64 hardware for timing and counters. Compare the [model predictions](evaluation/models.md) with measured results against [upstream C and Rust](evaluation/upstream.md) and matched algorithms. Report setup costs, memory, words consumed, object size, kernel and application time, uncertainty and regressions.

## Separate investigations

- [Compiler experiments](compiler-backlog.md) cover branches, counted loops and SIMD.
- Hypergeometric sampling needs an exact integer alternative to simulating every draw, or a numerical analysis of the rejection method.
- Evaluate a fast loaded dice roller when measurements identify a workload dominated by random bit generation.
