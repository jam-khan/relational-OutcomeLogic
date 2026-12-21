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
| What does pRelOL save on finite ticket proofs? | [Ticket study](proof-study.md) |
| What changes with state carried between calls? | [Recycling proof](../proofs.md) |
| What do algorithm and compiler choices cost? | [Kernels](kernels.md) · [Fixed plans](plans.md) · [Schedules](schedules.md) · [Ten additional kernels](transfer.md) |
| How much does dispatch save once setup is charged? | [Subset selection and scheduling](selection.md) |
| When does sampling IDs beat a database reservoir query? | [DuckDB, C++ and NumPy](database.md) |
| Can a graph sampler return valid edges and still miss legal samples? | [PyTorch Geometric example](graph.md#a-four-vertex-counterexample) · [Kuno integration](graph.md#sampling-by-rank) · [Training results](graph.md#training-results) |
| Which x86-64 instructions execute? | [Assembly](assembly.md) · [CPU models](models.md) |
| How do released libraries compare? | [GSL, NumPy and Rust](upstream.md) · [Shuffle](../samplers/shuffle.md) · [Subsets](../samplers/subsets.md) · [Weighted choice and recovery](../samplers/weighted-recovery.md) |

Keep the hardware and input policy attached to each result. A prefilled tape omits random generation. A fresh call includes its provider. Table construction, workspace allocation and a full data-loading epoch can change which implementation wins.

## Verification effort per application

Both applications reused Kuno's language, semantics, probabilistic rules, subset samplers, scheduler and compiler unchanged. Each added one Lean module and one import in [`Kuno.lean`](../../Kuno.lean).

| Application | Total Lean lines | Excluding blanks and comments | Public theorems | Private lemmas | Core lines changed |
|---|---:|---:|---:|---:|---:|
| [DuckDB row sampling](database.md#what-kuno-proves) | 255 | 194 | 11 | 2 | 0 |
| [PyG negative sampling](graph.md#verification-effort) | 302 | 238 | 8 | 10 | 0 |

These counts measure the additional formalization for each application in development order. [Database.lean](../../Kuno/Applications/Database.lean) introduced the proof for reading sampled IDs from the output buffer. [Graph.lean](../../Kuno/Applications/Graph.lean) reused that proof, so the graph count assumes it was already available.

We counted definitions and proofs in each application module, excluding the top-level import, tests and benchmark code. The baselines were `a7ab892` for DuckDB and `eddc890` for PyG. Line counts measure code size. We did not record authoring time.

## Recompute archived summaries

The [records](../../bench/results) include inputs, selections and measurements. Write new runs under `.lake/build`. The following commands read the archives without fetching dependencies or timing new programs.

```sh
python3 bench/performance/cross.py --report bench/results/stage-x64
python3 bench/performance/choices.py --report bench/results/choices-m4
python3 bench/performance/selection.py --report bench/results/selection-m4
python3 bench/performance/selection.py --report bench/results/selection-m4/standard
python3 bench/performance/database.py --report bench/results/database-m4
python3 bench/performance/graph.py --report bench/results/graph-m4
python3 bench/proofs/run.py --report bench/results/proof-study
python3 bench/proofs/run.py --reservoir --report bench/results/reservoir-proofs
```

The proof snapshots match `df37765` and `4c184e4` respectively. The runner compares a hash of the source paths and contents, so it reports a different fingerprint on the reorganized tree. The two `--check` commands above recheck the current proofs. The archived medians still describe their original declarations.

[Performance tools](../../bench/performance), [proof comparisons](../../bench/proofs) and [upstream Rust code](../../bench/upstream) have separate directories. Follow each report’s reproduction section for its optional toolchains and external data.
