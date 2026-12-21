# Checking and measuring Kuno

Run commands from the repository root. Lean 4.37.0, Lake and the dependencies in [the manifest](../../lake-manifest.json) build the library. Use Python 3.9 or later and Bash for the checks.

## Reproduce the checks

```sh
lake exe cache get
lake build
./scripts/check.sh
```

The [check script](../../scripts/check.sh) audits imports, axioms, proof dependencies, theorem names and documentation. It also executes source programs and the Kraken x86-64 model. To iterate on one part, build the test modules and run the corresponding entry point.

```sh
lake build CompilerTests
lake env lean --run tests/LanguageGate.lean
lake env lean --run tests/CompilerGate.lean
python3 bench/proofs/run.py --check
python3 bench/proofs/run.py --reservoir --check
```

With Clang, the script assembles the x86-64 listings and builds the epoch client. With `objdump` as well, it runs the native test harness on Linux x86-64, Linux AArch64 or macOS arm64, checks the C references and reproduces selected objects. The [ARM64 translator](../../bench/performance/arm64.py) is experimental and outside the formal proof. A successful smoke test gives no performance estimate.

## Read the evidence

| Question | Report |
|---|---|
| What did the verified code contribute to each speedup? | [Matched controls and proof coverage](audit.md) |
| Where can CUDA categorical sampling lose support? | [Source audit and precision experiments](multinomial.md) |
| What does pRelOL save on finite ticket proofs? | [Ticket study](proof-study.md) |
| What changes with state carried between calls? | [Recycling proof](../proofs.md) |
| What do algorithm and compiler choices cost? | [Kernels](kernels.md) · [Fixed plans](plans.md) · [Schedules](schedules.md) · [Ten additional kernels](transfer.md) |
| How much does dispatch save once setup is charged? | [Subset selection and scheduling](selection.md) |
| When does sampling IDs beat a database reservoir query? | [DuckDB, C++ and NumPy](database.md) |
| Can a graph sampler return valid edges and still miss legal samples? | [PyTorch Geometric example](graph.md#a-four-vertex-counterexample) · [Kuno integration](graph.md#sampling-by-rank) · [Training results](graph.md#training-results) |
| When should ranks share a shuffle? | [DistributedSampler](distributed.md) · [Epoch timings](distributed.md#full-data-loader-epochs) · [Proof](distributed.md#what-lean-verifies) |
| How much does faster token sampling help generation? | [llama.cpp decoding](llama.md#live-decoding) · [Top-p counterexample](llama.md#a-change-of-order-can-remove-a-token) · [Proof](llama.md#what-lean-verifies) |
| Which x86-64 instructions execute? | [Assembly](assembly.md) · [CPU models](models.md) |
| How do released libraries compare? | [GSL, NumPy and Rust](upstream.md) · [Shuffle](../samplers/shuffle.md) · [Subsets](../samplers/subsets.md) · [Weighted choice and recovery](../samplers/weighted-recovery.md) |

Keep the hardware and input policy attached to each result. A prefilled tape omits random generation. A fresh call includes its provider. Table construction, workspace allocation and a full data-loading epoch can change which implementation wins.

## Sampling bugs and caller errors

**DuckDB and PyG both excluded legal samples under the uniform-subset specification.** The distributed case demonstrates a caller error. The two weighted examples concern numerical precision. Only the first four studies ran the application code here.

| Application | What the audit reproduced | Classification |
|---|---|---|
| [DuckDB 2.0.1](database.md#why-sampling-stops-after-40960-rows) | All 3,240 IDs in 324 samples of ten came from the first 40,960 positions. Rounding the replacement count to zero excluded later rows. | Reservoir sampling bug |
| [PyTorch Geometric 2.6.1 and 2.8.1](graph.md#a-four-vertex-counterexample) | Both methods returned the same ten of eleven eligible edges across 512 seeds. Ordered truncation always excluded `3 → 2`. | Distributional bug under the uniform-subset specification |
| [PyTorch 2.8.0 DistributedSampler](distributed.md#why-epoch-agreement-matters) | Aligned ranks covered all 1,024 IDs in every trial. Deliberately mismatched epochs lost an average of 256.12 IDs per trial. | Caller error, excluded from the bug count |
| [llama.cpp at 18e1bd7](llama.md#a-change-of-order-can-remove-a-token) | Rearranging the same 40 scores changed top-p at 0.95 from two candidates to one. The excluded token had about 5% mass. | Numerical discrepancy under the exact-prefix specification |
| [CUDA multinomial](multinomial.md) | Storing the float16 cumulative table for [2048, 1, 2047] in the PyTorch 2.8 model erases the middle interval. | Version-specific arithmetic example, untested on a GPU |

The top-p discrepancy did not recur in 576 recorded nucleus decisions. PyG [documents an approximate count](https://pytorch-geometric.readthedocs.io/en/2.6.1/_modules/torch_geometric/utils/_negative_sampling.html) and gives no explicit guarantee of uniform subsets. Its finding concerns which sets are reachable, even when the count is exact. These selected case studies give no estimate of how often sampling bugs occur across libraries.

## Verification effort per application

All four applications reused Kuno's language, semantics, probabilistic rules, sampling algorithms, scheduler and compiler unchanged. Each added one Lean module and one import in [`Kuno.lean`](../../Kuno.lean).

| Application | Total Lean lines | Excluding blanks and comments | Public theorems | Private lemmas | Core lines changed |
|---|---:|---:|---:|---:|---:|
| [DuckDB row sampling](database.md#what-kuno-proves) | 255 | 194 | 11 | 2 | 0 |
| [PyG negative sampling](graph.md#verification-effort) | 302 | 238 | 8 | 10 | 0 |
| [PyTorch distributed sampling](distributed.md#verification-effort) | 342 | 261 | 15 | 10 | 0 |
| [llama.cpp token sampling](llama.md#verification-effort) | 188 | 135 | 8 | 3 | 0 |

These counts measure the additional formalization for each application in development order. [Database.lean](../../Kuno/Applications/Database.lean) introduced the proof for reading sampled IDs from the output buffer. [Graph.lean](../../Kuno/Applications/Graph.lean) reused that proof. [Distributed.lean](../../Kuno/Applications/Distributed.lean) builds directly on the verified shuffle. [Tokens.lean](../../Kuno/Applications/Tokens.lean) uses the weighted sampler and ticket division.

We counted definitions and proofs in each application module, excluding the top-level import, tests and benchmark code. The baselines were `a7ab892` for DuckDB, `eddc890` for PyG, `38dbf35` for distributed sampling and `ee4c41a` for token sampling. Line counts measure code size. We did not record authoring time.

## Recompute archived summaries

The [records](../../bench/results) include inputs, selections and measurements. Write new runs under `.lake/build`. The following commands read the archives without fetching dependencies or timing new programs.

```sh
python3 bench/performance/cross.py --report bench/results/stage-x64
python3 bench/performance/choices.py --report bench/results/choices-m4
python3 bench/performance/selection.py --report bench/results/selection-m4
python3 bench/performance/selection.py --report bench/results/selection-m4/standard
python3 bench/performance/audit.py
python3 bench/performance/multinomial.py
python3 bench/proofs/run.py --report bench/results/proof-study
python3 bench/proofs/run.py --reservoir --report bench/results/reservoir-proofs
```

The [audit](audit.md) recomputes all four application summaries from the archived trials before comparing them. The [multinomial check](multinomial.md) computes the precision cases locally. The full check also compares them to the stored CSV and tests the exact boundaries against Kraken.

The proof snapshots match `df37765` and `4c184e4` respectively. The runner compares a hash of the source paths and contents, so it reports a different fingerprint on the reorganized tree. The two `--check` commands above recheck the current proofs. The archived medians still describe their original declarations.

[Performance tools](../../bench/performance), [proof comparisons](../../bench/proofs) and [upstream Rust code](../../bench/upstream) have separate directories. Follow each report’s reproduction section for its optional toolchains and external data.
