# Kuno research roadmap

**Next is Phase 17c.** The current library supports direct and relational proofs of observed laws, verified source schedules and per-tape compilation. The [architecture](architecture.md) and [theorem guide](theorems.md) describe what is proved today.

## 17c · Combine rewrites with schedules

1. Check a sequence of proposed rewrites and schedules. Carry the supply, observation, workspace and continuation requirements through each step.
2. Add partial Fisher–Yates to the [reservoir and Floyd](samplers/subsets.md) proofs. Prove a common uniform distribution over **unordered positions**. Track completion, refill and memory assumptions separately.
3. Choose an algorithm from the population size, requested sample size and available workspace. Measure selection overhead, one-shot allocation and repeated calls against Rust across densities.
4. Compare the same baseline with the algorithmic rewrite alone, scheduling alone and both together. Report regressions and variation between runs.

The [ticket comparison](evaluation/proof-study.md) and [recycling loop](proofs.md) support keeping the proof method optional. Keep the existing observation and machine contracts as the acceptance criteria for a proposed replacement.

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
