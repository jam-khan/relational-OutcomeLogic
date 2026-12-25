# Kuno working notes

This is the running plan for the sampler language, proof library and compiler. Keep the stable design, executable examples, proof index and measurements in the [guide](GUIDE.md). Keep raw runs and their versioned metadata in [bench/results](bench/results).

## Current checkpoint

**3D is the cleanup between the combined recipe and the evaluation.** The first pass covers dependencies, module layout, documentation, benchmark tooling and regression checks. Next comes 3D.3. Repeat 3D.5 after 3D.4 before starting Phase 4.

| Step | State | What to check |
|---|---|---|
| 3D.1 · Dependencies and proofs | Implemented | Import `Kuno.Sampling` in isolation. The catalog and worked examples stay downstream. The compiler needs only word syntax and execution. Keep exact laws and counterexamples when removing repeated proof branches. |
| 3D.2 · Module layout | Implemented | Review [the source map](GUIDE.md#source-map). The examples are grouped by subject. Graph and database use the same projection lemma. The source plan can be compiled directly. |
| 3D.3 · Syntax and inspection | Next | Try named locations, a readable spelling for the two schedules and an inspection view on the pair and early-exit loop. Compare against the existing Lean lists. Keep the underlying commands accessible. |
| 3D.4 · Proof ergonomics | Pending | Use the recurring obligations in real examples to decide which automation is worth keeping. Exercise dependent positivity, dead slots, loop invariants and cost transfer. Preserve useful error locations and a direct proof route. |
| 3D.5 · Documentation and regression | First pass, repeat after 3D.4 | Check public imports, documented examples, rejected recipes, generated objects, archived summaries and claim boundaries. Repeat with the new syntax and proof interface. |

### What changed in this pass

- The library has 62 Lean modules including the root. `Word` owns the tape language and its contracts. `Sampling/Logic` owns proof infrastructure and costs. `Sampling/Rules` owns derived transformations. `Scheduling` owns recipe checking and selection. Large coherent modules can stay together.
- `Kuno.Sampling` is the standalone interface. Code using worked declarations should import `Kuno.Examples.Draws`, `DependentPairs`, `Loops` or `Compilation` under `Kuno.Examples`. Old direct imports under `Kuno.Lang` and `Kuno.Schedule` move to `Kuno.Word` and `Kuno.Scheduling` respectively. The namespaces for terms remain `Kuno.Lang` and `Kuno.Schedule`.
- The shared position-to-key argument lives in `Kuno.Subset.Projection`. The public database and graph models can be read separately. A grouped shuffle now uses the scheduler. We keep the separate proofs of its full law and exact word count.
- The pair and batched loop reuse proved sampling plans when selecting code. Check both explicit and inline recipes, invalid frames, ambiguous locations, open goals and scratch exits in [ScheduleGate](tests/ScheduleGate.lean).
- Performance scripts retain their command paths. Internal code is grouped under `policies`, `runner`, `references`, `analysis` and `applications`. Use `--through samplers` and `--control allocation`. Archived phase flags, selection IDs and raw runs retain their original meanings.
- The old guide, theorem map, evaluation pages and roadmap are consolidated. The [README](README.md) has one example. Change the guide when a declaration moves or a claim changes. Personal literature notes remain local.

### Review after the next two steps

1. Run `LEAN_NUM_THREADS=2 ./scripts/check.sh` from the root. Inspect warnings and verify both positive and negative examples. A fresh checkout should need only the documented setup for the core checks.
2. Recheck the [pair](Kuno/Examples/DependentPairs.lean) and [early-exit loop](Kuno/Examples/Loops.lean) using both surface and explicit syntax. Check that all routes construct the intended program, prove the same claim and preserve the exact selected procedure.
3. Keep exercise-specific helpers local. Look for duplicated proofs, one-use wrappers, unused imports, large repeated syntax trees, stale examples and shortcuts that bypass validation. Keep soundness and relative completeness separate from the concrete derivations.
4. Recompute the [application table](GUIDE.md#application-results). Verify the inventory against `.lake/build/kuno-samplers.txt`, the theorem links against Lean and the replayed objects against their selections. Record new runs separately from frozen measurements.

## Evidence to carry forward

The earlier project phases established the word compiler, hand kernels, machine schedules, 11 original and 10 transfer workloads, distributional rewrites, library comparisons, memory-aware subset dispatch and the application studies. Those historical phase numbers remain in artifact names. The sequence below tracks the current sampler-language work.

| Stage | What is in hand | Question still worth testing |
|---|---|---|
| 1 · Sampling language | Named declarations, fresh laws, word lowering and checkpoint policies | Which examples need state across calls or more expressive caller assumptions? |
| 2 · Proof library | Conditional private laws, local rules, loops, expected words, fusion, recycling and counterexamples | Which proofs become shorter or more robust when reused? Count one-time rule development separately. |
| 3A–3C · Scheduling | Checked source edits, loop transformations, combined source and machine recipes, selected-code correctness and cost transfer | Can an independent user inspect, edit and prove a sampler without studying compiler internals? |

## Phase 4 · Measure usefulness

Freeze inputs, reference laws, observations, refill policies and held-out workloads before tuning. Pilot the dependent pair and early-exit bit loop, then add an application where a verified change affects the hot path.

- **Separate the effects.** Cross original and optimized sampling algorithms with baseline and tuned machine schedules. Use the same host and workload. Include matched C or C++ and the real upstream API when available.
- **Measure resources.** Report words consumed, finite-buffer exhaustion, refill count, time per sample, setup and allocation, code size and end-to-end time. Separate prefilled tapes from random generation. Include losses, dispersion and the costs of any dispatch.
- **Measure proof effort.** Compare direct Lean and the rules under the same theorem, shared lemmas, toolchain and time budget. Count new reusable lemmas separately. For agents, use multiple related tasks per session and record acceptance, retries, tokens, time and the performance of accepted programs.
- **Decide what to revise.** Record failed edits, manual proofs, hidden costs and unsupported invariants. Change the framework where a repeated obstacle affects the evaluation. Avoid drawing conclusions about native x86-64 speed from translated M4 runs.

## Phase 5 · Migrate the examples

Start with bounded pairs, packing, shuffling and subset selection. Then address weighted tables, speculative recovery and application clients. For each, record the reference law, implemented rewrite, compiled symbol, assumptions on memory and randomness, and the measurement that isolates the benefit. Use the sampler interface wherever it expresses the real contract. Retain a word-level version when it is the specification, the oracle or the only way to state exact checkpoints. Review the remaining differences before removing any reference implementation.

## Later experiments

- **Compiler.** Investigate conditional updates on stochastic rounding and gambler’s ruin first. Try predication, then fixed-rate loop capacity checks and register pressure. Preserve fault order, partial writes and the exact cursor on short tapes. Recheck the transfer suite before adopting a pass.
- **Applications.** Replicate the version-specific DuckDB and PyG observations. Measure validation, index construction, publication, allocation and floating-point preprocessing separately. Distributed publication and GPU execution are open obligations.
- **Hardware.** When physical x86-64 is available, freeze the tuning budget, target, versions, seed sets, inputs and metrics. Collect paired timings, counters and uncertainty. Keep object traces and native measurements separate.
- **Paper.** Select a few cases with a verified change on the measured path. Link each claim to its theorem, controlled comparison, raw inputs and reproduction command. Keep evidence for algorithms, verified compilation and host restructuring distinct.
