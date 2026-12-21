# Kuno research roadmap

**Next is Phase 18e.** The [architecture](architecture.md) and [theorem guide](theorems.md) describe what is proved today.

## 17c · Completed

[Call chains](../Kuno/Schedule.lean) check a public observation, random supply and caller memory budget through a sequence of replacements and schedules. The [subset selector](samplers/subsets.md#choosing-with-a-memory-budget) chooses among reservoir sampling, two versions of Floyd and partial Fisher–Yates. Its end-to-end theorem relates the final uniform set law to the chosen scheduled implementation under Kraken’s semantics.

The [selection experiment](evaluation/selection.md) separates the algorithm, compiler schedule, dispatch and allocation effects across 20 workloads. The [ticket comparison](evaluation/proof-study.md) and [recycling loop](proofs.md) support keeping the proof method optional.

## 18 · Applications

The [findings across 18a–18d](evaluation/README.md#sampling-bugs-and-caller-errors) distinguish sampling bias in DuckDB and PyTorch Geometric from an epoch mismatch introduced by the distributed caller and numerical sensitivity in llama.cpp.

**18a · DuckDB completed.** The [table sampling proof](../Kuno/Applications/Database.lean) connects a scheduled position sampler to a bag join on a dense, immutable table. The [experiment](evaluation/database.md) measures the full query through result retrieval and separates the cost of checking the snapshot.

**18b · Graph sampling completed.** The [graph proof](../Kuno/Applications/Graph.lean) connects the position sampler to uniform sets of absent directed edges. The [PyTorch Geometric study](evaluation/graph.md) covers index construction, reuse, dense and sparse graphs, and ten epochs of graph autoencoder training. The large sparse graph exposes the cost of linear membership checks.

**18c · Distributed data loading completed.** The [distributed proof](../Kuno/Applications/Distributed.lean) gives the joint rank order, coverage and exact copy counts under padding or dropping. The [PyTorch study](evaluation/distributed.md) measures local and shared shuffles through complete loader epochs on one CPU host.

**18d · llama.cpp completed.** The [token proof](../Kuno/Applications/Tokens.lean) covers safe top-k pruning, exact-real nucleus selection and the scheduled grid draw. The [experiment](evaluation/llama.md) measures sampling and live decoding, separates pruning from lookup, and reproduces order-sensitive top-p truncation.

**18e · CUDA multinomial sampling.** Investigate the distribution and implementation of GPU multinomial sampling. Freeze workloads, held-out inputs, library versions, public interfaces and proof boundaries before the final evaluation.

## 19 · Agent evaluation

Compare agents working in direct Lean and with Kuno. Give each agent several related tasks in one session, matching goals, models, budgets and proof obligations. Measure first-use and amortized tokens, elapsed time, retries, proof acceptance and speed of accepted programs. Keep held-out workloads private during search.

## 20 · Native evaluation and paper

Use physical x86-64 hardware for timing and counters. Compare the [model predictions](evaluation/models.md) with measured results against [upstream C and Rust](evaluation/upstream.md) and matched algorithms. Report setup costs, memory, words consumed, object size, kernel and application time, uncertainty and regressions.

## Separate investigations

- [Compiler experiments](compiler-backlog.md) cover branches, counted loops and SIMD.
- Hypergeometric sampling needs an exact integer alternative to simulating every draw, or a numerical analysis of the rejection method.
- Evaluate a fast loaded dice roller when measurements identify a workload dominated by random bit generation.
