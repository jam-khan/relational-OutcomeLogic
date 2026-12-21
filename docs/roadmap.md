# Kuno research roadmap

**Next is a two-to-three-week [research review](guide.md).** Use the [evidence audit](evaluation/audit.md) to choose which claims deserve more work. The main question is whether Kuno can justify a useful change to a sampler and compile the part of the implementation responsible for the saving.

## Through Phase 18

[Call chains and subset selection](samplers/subsets.md#choosing-with-a-memory-budget) closed Phase 17. They let a caller change the algorithm and buffer layout under a common public observation, source of randomness and memory budget. [The selection experiment](evaluation/selection.md) separately measures the effects of the algorithm, schedule, dispatch and allocation.

| Phase | Result | Boundary |
|---|---|---|
| 18a · [DuckDB](evaluation/database.md) | Sample row IDs and join on a dense, immutable table. Preserve duplicate values. | DuckDB runs the join. Snapshot validation can change the winner. |
| 18b · [PyTorch Geometric](evaluation/graph.md) | Map uniform ranks to sets of missing directed edges. | The host constructs and reuses a complement index and maps ranks to edges. |
| 18c · [DistributedSampler](evaluation/distributed.md) | Derive all ranks from one permutation and account for padding and dropping. | The caller must publish the same epoch and permutation to every rank. |
| 18d · [llama.cpp](evaluation/llama.md) | Prove a pruning condition, an exact nucleus identity and a compiled grid draw. | The host prunes and prepares floating-point tables. Pruning accounts for most of the measured gain. |
| 18e · [CUDA multinomial](evaluation/multinomial.md) | Identify precision loss in a versioned prefix-table model and prove a four-lane rewrite under independent uniform inputs. | Offline investigation only. Device execution, RNG state and GPU lowering remain open. |
| 18f · [Evidence audit](evaluation/audit.md) | Inventory the generated samplers and compare application results with matched C++ controls. | Archive replay checks the reported comparisons. Causal claims still require controlled experiments. |
| 18g · [Consolidation](evaluation/README.md) | Share schedule validation, assembly and provenance code. Check the entry inventory, application summaries, proof dependencies and arithmetic examples in the regression suite. | Tests and checked theorems have different scopes. |
| 18h · [Researcher's guide](guide.md) | Trace a complete example from contract to assembly and plan a manual review. | The review and the choice of paper claims belong to the researcher. |

## After the review

| Phase | Deliverable | Decision to make |
|---|---|---|
| 19 · Refine the framework | Address concrete gaps found in the review. Keep direct proofs available alongside [relational rules](proofs.md). | Which repeated obligations merit new rules or language features? |
| 20 · Verify 3–5 examples end to end | Start with [paired shuffle](samplers/shuffle.md) and [subset selection](samplers/subsets.md). For each candidate, trace the mathematical specification through the rewrite, generated routine and caller. Compare with the same host code and a matched manual implementation. | Which examples demonstrate a verified optimization in the part that saves time or random words? |
| 21 · Evaluate agents | Compare direct Lean with Kuno on the same goals, model and budget. Use several related tasks per session. Measure first-use and amortized tokens, retries, time, proof acceptance and performance of accepted programs. | Does reuse pay for learning the framework? |
| 22 · Measure on physical x86-64 | Freeze public interfaces, workloads, held-out inputs, versions, metrics and tuning budgets before evaluation. Measure matched algorithms and real libraries, with setup, allocation, random generation, counters, uncertainty and regressions. | Which [model predictions](evaluation/models.md) and M4 observations survive on the target? |
| 23 · Paper and artifact | Publish a claim-to-theorem and claim-to-experiment index, pinned inputs, scripts, raw observations and reproduction instructions. | Which results survive independent reproduction? |

[Compiler experiments](compiler-backlog.md), verified parallel execution, GPU lowering and new sampling algorithms are separate research directions. None is a prerequisite for starting the review.
