# Choosing compiler passes

The [scheduling interface](../scheduling.md) adds composable transformations and per-loop control to the fixed plans below.

Compile a sampler once per build and target. Link the selected object and reuse it across draws, requests and workers. A new bound, array, weight table or random tape is runtime data. Rebuilding an inverse table when weights change costs time, but it does not require recompilation.

Retune when the target CPU, compiler or workload mix changes enough to matter. Keep the selection with the source revision and measurements. For a build that will make `N` calls, a search costing `T` seconds pays off when `N × (default time − selected time) > T`. Compare with the **current default** to decide whether to tune.

## Build a subset

Run [the checks](../../scripts/check.sh) or build Kuno and regenerate the catalog. The [selector](../../bench/performance/optimize.py) needs Python 3.9+, Clang and `objdump` for search. The deployable object uses the [System V x86-64 ABI](../compiler.md).

```sh
lake build Kuno CompilerTests
lake env lean --run tests/CompilerGate.lean
python3 bench/performance/optimize.py --list --only mul_shuffle
python3 bench/performance/optimize.py --only mul_shuffle --plans fast loop slot0 \
  --workloads shuffle_1024 --rounds 32 --output .lake/build/shuffle
python3 bench/performance/optimize.py --apply .lake/build/shuffle/selection.json \
  --output .lake/build/rebuilt
cmp .lake/build/shuffle/selected.o .lake/build/rebuilt/selected.o
```

An agent can use an application profile to choose the hot entries, restrict the plans, inspect `scores.json` and save an entry-to-plan map. For example, `{"mul_shuffle":"slot0","inverse":"fast"}` builds just those two functions with `--apply`. Replay uses the generated catalog and Clang, skipping benchmarks. Link `selected.o` and include `.lake/build/kuno-ports.h`. Only the selected symbols are defined. No agent runs in the sampling loop.

- Use `--objective size` to minimize x86-64 function bytes. The default objective is speed. Use a native x86-64 Linux host to make speed choices for deployment.
- `--only` selects whole checked entries. The catalog covers the [five ports](../samplers/library-ports.md) and [six hand optimizations](kernels.md). It does not partition an arbitrary application or discover its hot spots.
- `--plans` restricts the alternatives. The baseline is always measured. `--workloads` restricts scoring to named cases in the [driver](../../bench/performance/measure.c). Use separate output directories for different profiles.
- During search, `candidates.o` contains every alternative with a unique suffix. `selected.S` and `selected.o` keep the original symbols. A selection contains only identifiers from the catalog. If the compiler changes, regenerate the catalog before replaying a selection.

## What the proof allows

| Plan | Lowering |
|---|---|
| `baseline` | Reproduce Phase 7, spilling every right operand and using explicit jumps. |
| `direct` | Load simple right operands into RCX and encode small constants directly in comparisons and arithmetic. Complex pairs retain their spill cells. |
| `branch` | Fall through to an adjacent true arm. Omit jumps after terminal arms and the unreachable status-zero exit of a checked entry. |
| `fast` | Apply both passes everywhere. This is the default for `compile`. |
| `loop`, `outer` | Apply both passes only inside loops, including guards, or only outside loops. |
| `slotN` | Add a write-through R11 cache for one scalar slot to `fast`. The original memory layout stays intact. |

Lean also allows other combinations of these controls. The following example changes only loop bodies and guards, with a procedure-wide cache for the shuffle index.

```lean
import Kuno.Compiler
import Kuno.Samplers.Programs
open Kuno.Compiler Kuno.Lang.Programs

def shufflePlan : Plan := { outer := Plan.baseline.outer, cache := some 0 }
#check compileWith shufflePlan "shuffle" Tuned.mulShuffle
#check compileWith_decode
```

[`compileWith_decode`](../../Kuno/Compiler.lean) quantifies over every plan. Under the [usual preconditions](../compiler.md#preconditions-and-trust), a terminating source execution and its generated procedure agree on the status, fields, cursor and buffers on the same tape. That guarantee also covers exhaustion after a partial shuffle. A bad performance prediction can waste time or space. It cannot change which random words this entry consumes under Kraken.

Changing the sampling algorithm, precomputing a different table, fusing calls or recycling randomness changes the proof obligation. This selector compares implementations of the same entry. Distributional changes require a separate [sampling rule](../scheduling.md#changing-the-randomness-contract). Machine encoding, linking, the benchmarking tools and the ARM64 translation remain outside the proof.

## Measurements on an Apple M4

**The default reduced x86-64 text for the 11 benchmark entries by 24.5%, from 6,143 to 4,635 bytes.** The speed selection used 4,721 bytes. All three builds share the same header. Each baseline instruction body matches the corresponding Phase 7 output.

Timings below are from the experimental [ARM64 translation](../../bench/performance/arm64.py) with its extra register promotion disabled. Apple Clang 17 compiled the independent [C implementations](../../bench/performance/kernels.c) with `-O3`. The numbers describe hot calls, including the driver, with prefilled words and prepared tables. No native x86-64 timing or proof of the C code is implied.

| Entry | Selected plan | Default speedup | Selected speedup | Selected time / C time |
|---|---|---:|---:|---:|
| `gcc_bound` | `direct` | 1.33× | 1.43× | 0.98× |
| `cached_bound` | `slot0` | 1.25× | 1.35× | 1.16× |
| `gcc_pair` | `slot4` | 1.61× | 1.67× | 1.07× |
| `mul_pair` | `slot0` | 1.62× | 1.61× | 1.16× |
| `gcc_shuffle` | `slot0` | 1.63× | 1.90× | 3.71× |
| `mul_shuffle` | `slot0` | 1.43× | 1.77× | 4.36× |
| `weighted` | `slot5` | 1.32× | 1.44× | 6.52× |
| `inverse` | `fast` | 1.14× | 1.14× | 1.26× |
| `speculative` | `slot2` | 1.40× | 1.56× | 2.98× |
| `spec_cdf` | `slot5` | 1.23× | 1.37× | 3.71× |
| `spec_reuse` | `slot5` | 1.18× | 1.32× | 3.69× |
| **Geometric mean** | | **1.37×** | **1.49×** | **2.26×** |

Each speedup divides time under the old compiler by time under the new plan, holding the **sampler algorithm fixed**. The C column reports elapsed time, so lower is better. Across entries the selected plans delivered a further 1.09× speedup over the new default in a direct paired comparison.

- For `mul_shuffle` at 1,024 elements, median time fell from 3.90 µs to 2.66 µs by default and 2.19 µs with the loop index kept in R11. The C kernel took 0.46 µs. A full multi-entry search charged solely to this case would take roughly 96 million shuffles to pay back.
- For `gcc_pair`, slot 4 helped `pair_1000` but hurt `pair_hard`. The hard case took 9.83 ns against 9.00 ns by default. An agent targeting that input mix should score `pair_hard` separately.
- The full search took 45 s here. Replaying a fixed selection from the existing catalog took a median 56 ms over seven invocations, including Python startup and assembly. Both figures exclude the Lean build and catalog generation.
- The [focused shuffle run](../../bench/results/compiler-m4/shuffle.csv.gz) from the first example took 1.71 s. It tried four plans and selected `slot0`. The median paired saving over `fast` on held-out 1,024-element inputs was 565 ns, or roughly three million calls to repay the search. These wall times are single-host observations, and the same workload may favor another plan on x86-64.

## Reproduce the comparison

```sh
lake env lean --run tests/CompilerGate.lean --all-plans
python3 bench/performance/optimize.py --objective speed --rounds 32
python3 bench/performance/optimize.py --objective size --output .lake/build/small
python3 bench/performance/optimize.py --apply bench/results/compiler-m4/selection.json \
  --output .lake/build/fixed
```

The [Lean gate](../../tests/CompilerGate.lean) checks 9,103 calls across 144 plans in the full sweep. The [object check](../../scripts/check-x64.py) can independently replay the ELF bytes using the [Unicorn setup](../compiler.md#reproduce-the-checks). Pass `--object .lake/build/plans/candidates.o` for the entire sweep or `--object .lake/build/plans/selected.o` for the 702 calls to the selected entries.

The [driver](../../bench/performance/measure.c) rotates execution order and compares word counts and checksums for identical tapes. Each plan and the C control first replay the Lean vectors. For each workload the first 32 rounds score a plan by the median of paired baseline time divided by plan time. The selector takes the geometric mean across workloads and chooses the smallest x86-64 body within 2% of the best training ratio, preferring `fast` on a size tie. C is a control only.

The table uses 32 further rounds with different seeds on the same host and workload shapes. It describes the benchmark image. Code layout in a final client can affect performance. Small differences can be noise. The archive includes [all 26,304 timings](../../bench/results/compiler-m4/rounds.csv.gz), [scores](../../bench/results/compiler-m4/scores.json), [choices](../../bench/results/compiler-m4/selection.json) and [source hashes](../../bench/results/compiler-m4/run.json).
