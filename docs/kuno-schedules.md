# Kuno — Verified schedules

The [Phase 9.7 results](#phase-97-results) compare the expanded search with the original 183 candidates. The [x86-64 assembly comparison](kuno-assembly.md) traces the selected programs and the corresponding Clang functions on identical inputs. The default emitter and the original recipe set remain available.

A schedule is a program that chooses where to apply transformations. Kuno checks each step in Lean. An agent, a human or an ordinary search script can propose the steps. The compiled sampler has no dependency on that policy.

## Try a schedule

Build with `./scripts/check.sh`. Inspect the weighted sampler with `python3 bench/schedules.py --inspect weighted`. Each row gives the subtree path, pattern occurrence numbers, scalar reads and writes, live inputs and outputs, suggested registers, buffer accesses, tape use and possible exits. The binary search also exposes the roles `lo`, `hi`, `mid` and `pivot`.

```lean
import Kuno.Schedule.Program
import Kuno.Lang.Tuned
open Kuno.Schedule Kuno.Lang.Programs

def searchSchedule : Script := [
  .find "search" "search" 0,
  .promote "search" "mid",
  .promote "search" "pivot",
  .edit "search" .peel,
  .lower "search" { fallthrough := false }]

#eval (Kuno.Schedule.run weighted searchSchedule).map (·.plan)
#eval (Kuno.Schedule.run (Tuned.prepared false) searchSchedule).map (·.plan)
#check Artifact.correct
```

The schedule finds the first matching search, allocates two registers, peels a guarded iteration and changes branch lowering for the residual loop. The same schedule applies at a different location in a different entry. The [example policy library](../bench/schedules.py) generates 39 alternatives by default. Pass `--expanded` to include 48 further recipes guided by inspection. Its output is a JSON array, so other tools can generate schedules without editing Kuno.

```json
[{
  "entry": "weighted",
  "name": "search_example",
  "steps": [
    ["find", "bs", "search"],
    ["promote", "bs", "mid"],
    ["promote", "bs", "pivot"],
    ["peel", "bs"],
    ["lower", "bs", "direct"]
  ]
}]
```

Save the example as `.lake/build/example.json`. Use `python3 bench/optimize.py --list --schedules .lake/build/example.json --only weighted` to check it. Kuno replays the generated code against the original entry on the gate's vectors before accepting it for measurement. The `sched_` prefix distinguishes these candidates from [fixed plans](kuno-plans.md).

| Command | Meaning |
|---|---|
| `find key pattern [n]` | Bind occurrence `n` in preorder, starting at zero. Use a statement kind from inspection or the structural `search` pattern. Use strings for numbers in JSON. |
| `peel key` | Execute one guarded iteration outside the loop. The cursor follows the residual loop. |
| `unroll key` | Execute up to two iterations per back edge. The second copy rechecks the guard. Body cursors follow the first copy. |
| `group key` | Reassociate three statements so the first two become a pair. A live cursor on the disappearing sequence blocks the edit. |
| `swap key` | Exchange two adjacent independent scalar assignments. Block conflicting reads or writes. |
| `forward key` | Replace a load immediately following a load or store at the same address with a scalar expression. Keep the first access and its fault. |
| `dead key` | Remove the first of two assignments to one slot if the second expression ignores the first result. |
| `hoist key` | Move a pure assignment out of a loop under a copy of the guard. Reject dependencies that change the guard or make the expression vary. |
| `allocate` | Fill unused registers using backward liveness and estimated savings. |
| `allocate key` or `allocate-loops` | Borrow R11 and R10 in a named loop or in each loop. Restore the enclosing allocation on normal exit. |
| `guarded` | Omit bounds checks justified by the true arm of an index test or an earlier successful load. |
| `select` | Lower a supported pair of pure assignments to conditional moves. Other branches keep their usual lowering. |
| `pin slot` or `promote key role` | Allocate up to two distinct scalar slots for the whole entry. The first uses R11, the second R10. |
| `defaults outer loops` or `lower key mode` | Choose `compact`, `fast`, `direct`, `branch` or `baseline`. Compact mode reorders additions with a resident operand and forwards a grouped index computation to its load. A named override covers a guard and its body up to nested loops. |

Paths are inspection results. Use the named cursors for edits. Unknown names, missing matches, dependency conflicts, excess register requests and invalid final entries produce errors. For example, swapping `x = 1` with `y = x` fails because the second statement reads the slot written by the first. [Regression tests](../scripts/ScheduleGate.lean) include these failures and check that named cursors follow moved code.

## Proof boundaries

- [Local rules](../Kuno/Schedule/Rewrite.lean) prove equivalence of complete source executions in both directions. This includes faults, checkpoint payloads, array writes, private slots and the unread tape.
- [Edit composition](../Kuno/Schedule/Edit.lean) lifts the proof through the surrounding syntax. [Inspection](../Kuno/Schedule/Inspect.lean) helps choose a target. Every proof checks the actual subtree, so a mistaken heuristic cannot authorize an unsound transformation.
- [Finalization](../Kuno/Schedule/Program.lean) checks the source language's initialization and exit conditions and the original frame capacity. `Artifact.correct` composes the result with the [Kraken compiler theorem](kuno-compiler.md). It retains the original input assumptions, including a terminating source execution and a well-formed target layout.
- [Loop motion](../Kuno/Schedule/Motion.lean) preserves zero-iteration behavior and checkpoint fields. [Liveness](../Kuno/Schedule/Liveness.lean) informs a cost heuristic. Every allocation still writes through to the frame and uses at most two registers at once. The proof covers arbitrary register choices.
- [Bounds facts](../Kuno/Compiler/Bounds.lean) track a specific slot and buffer. A load that overwrites its index invalidates that fact. Stores preserve lengths. Other statements conservatively discard facts. [Instruction selection](../Kuno/Compiler/Select.lean) handles a grouped index assignment and load, and branches of the form `if a < b then x := u else y := v + k` for scalar slots and `0 ≤ k < 128`.

## Changing the randomness contract

[A sampling rule](../Kuno/Schedule/Law.lean) fixes the caller's observation and input conditions. `Rule.follow` chains compatible rules. `Rule.schedule` permits any exact schedule after a probabilistic change. `Rule.compiled` transfers the projected law to the answers implemented under Kraken, given a total target-tape specification.

`rankDivision` removes the division from a product-bound pair sampler under the existing positive, fitting bounds condition. Its observation includes the full result and cursor.

[Word packing](../Kuno/Schedule/Pack.lean) illustrates a weaker observation. The source returns the low halves of two independent uniform words. The replacement returns the low and high halves of one word. Transposing the four 32-bit halves is an involution on two-word inputs. The pRelOL bijection rule preserves their joint weight, giving the same output law at every input length of at least two words. One word suffices for the replacement but leaves the source requesting a refill. On a longer tape the cursors still differ.

```lean
import Kuno.Schedule.Pack
open Kuno.Schedule

#eval (Pack.select 2 false [.pin 0]).map (·.artifact.plan)
#eval (Pack.select 1 false []).map (·.artifact.plan)
#eval (Pack.select 2 true []).map (·.artifact.plan)
#check Pack.compiled
```

The last two requests fail. The caller must enforce the capacity and visibility assumptions. This rule is available through Lean. The JSON tuner only compares exact schedules for the same entry.

## Reproduce the Phase 9 comparison

```sh
python3 bench/schedules.py > .lake/build/schedules.json
python3 bench/optimize.py --schedules .lake/build/schedules.json \
  --rounds 32 --output .lake/build/scheduled
python3 bench/optimize.py --apply .lake/build/scheduled/selection.json \
  --output .lake/build/restored
cmp .lake/build/scheduled/selected.o .lake/build/restored/selected.o
```

Keep `selected-schedules.json` next to `selection.json` if a scheduled candidate wins. Replay checks those steps in Lean and emits the same function order without rerunning timing. To score a subset use `--only` and `--workloads`. The [Linux workflow](../.github/workflows/kuno-schedules.yml) is manually triggered and requires x86-64 Linux for timing via `--native-x64`.

**M4 experiment.** The [archived run](../bench/results/schedules-m4/run.json) timed the experimental ARM64 translation on prefilled inputs. It compares all 183 candidates with a control restricted to the 144 Phase 8 plans using the same measurements. In each pool the selector trains on 32 rounds, preferring the smallest x86-64 body within 2% of the best speedup. It scores the selections on 32 different seeds. This measures the benefit of adding these particular schedules. It does not establish that an agent beats a human or an equal-budget search.

| Sampler | Fixed plan | Selected schedule | Held-out speedup over fixed plan |
|---|---|---|---:|
| `gcc_shuffle` | `slot0` | `index_2` | 1.051× |
| `mul_shuffle` | `slot0` | `index_6` | 1.035× |
| `speculative` | `slot2` | `scan` | 1.142× |
| `spec_cdf` | `slot5` | `mid_pivot` | 1.095× |
| `spec_reuse` | `slot5` | `mid_pivot` | 1.061× |

The other six entries retained their fixed plans. Across all eleven, the geometric-mean speedup was **1.034× over the fixed-plan tuner** and **1.55× over the original Phase 7 emitter**. Selected code took **2.17× the elapsed time of the independent Clang `-O3` C implementations**. The weighted sampler still took 6.74× as long as C. The two-register search policy helped both speculative CDF variants and lost to single-register caching on weighted sampling. None of the peeled or unrolled candidates won in this run.

The [paired comparisons](../bench/results/schedules-m4/comparison.json), [all scores](../bench/results/schedules-m4/scores.json), [33,536 timing rows](../bench/results/schedules-m4/rounds.csv.gz), [input recipes](../bench/results/schedules-m4/schedules.json) and [selection](../bench/results/schedules-m4/selection.json) preserve the losing alternatives. These are exploratory measurements on one machine. The x86-64 checks cover 11,249 candidate calls, 702 calls to the selected object and 14 packing cases. Native x86-64 timing requires a separate target run.

## Phase 9.7 results

The [M4 run](../bench/results/phase97-m4/run.json) timed **225 candidates** on the experimental ARM64 translation. The control used all 144 fixed plans and 39 original schedules. The [expanded policy](../bench/schedules.py) inspected the source trees and proposed 48 more schedules. Six generated identical assembly to another candidate and were excluded. Each selector used the same 32 training rounds and the same 2% size tie break. The [paired results](../bench/results/phase97-m4/comparison.json) use a separate 32 rounds. Each entry gets equal weight after taking medians of paired times per workload and geometric means across workloads.

| Entry | Speedup over Phase 9 ↑ | Time relative to Clang `-O3` ↓ |
|---|---:|---:|
| `gcc_bound` | 1.00× | 0.92× |
| `cached_bound` | 1.00× | 1.10× |
| `gcc_pair` | 1.02× | 1.12× |
| `mul_pair` | 1.03× | 1.09× |
| `gcc_shuffle` | 1.05× | 3.23× |
| `mul_shuffle` | 1.03× | 4.03× |
| `weighted` | 2.44× | 2.50× |
| `inverse` | 1.00× | 1.23× |
| `speculative` | 1.05× | 2.55× |
| `spec_cdf` | 2.06× | 1.63× |
| `spec_reuse` | 2.11× | 1.62× |
| **Geometric mean** | **1.26×** | **1.70×** |

**Why search improved.** With the same compact lowering and register choices, switching weighted search to conditional moves gave 2.34× on the held-out inputs. Grouping the midpoint assignment with its load gave another 1.04×. Six redundant checks disappeared in each shuffle body, saving 120 bytes each for matched register choices. Both shuffles still trail C. Treat small changes as exploratory measurements on a single machine. The search uses scripted policies and prefilled tapes.

**Verification.** Replaying the [winning recipes](../bench/results/phase97-m4/selected-schedules.json) reproduced the 4,488-byte x86-64 text byte for byte. The Phase 9 selector chose 4,757 bytes in this same run. Unicorn checked 13,492 candidate calls and 702 winning calls. Native x86-64 performance remains unmeasured here.

```sh
python3 bench/report.py bench/results/phase97-m4
out=.lake/build/expanded
mkdir -p "$out"
python3 bench/schedules.py --expanded > "$out/schedules.json"
python3 bench/optimize.py --control phase9 --seed 97000 --rounds 32 \
  --schedules "$out/schedules.json" --output "$out"
python3 bench/report.py "$out"
python3 bench/optimize.py --apply "$out/selection.json" --output "$out/replay"
cmp "$out/selected.o" "$out/replay/selected.o"
```

The [raw timings](../bench/results/phase97-m4/rounds.csv.gz) include all 41,280 rows. The [native workflow](../.github/workflows/kuno-schedules.yml) pins the benchmark to one Linux x86-64 CPU and requires native timing. Use `--native-x64` on that target to reject ARM64 translation.

### Fixed-rate SIMD probe

A separate [Kraken loop](../Kuno/X64/Vector.lean) splits two packed words into four zero-extended 32-bit samples using AVX unpack instructions. `packedFields` proves the lane values match the packed sampler. The pointer loop itself has 12 Kraken execution tests, including zero blocks and unaligned addresses. It is outside `Artifact.correct` and the 11-entry search.

The [probe](../bench/vector.c) compares against scalar and optimized C. On the [M4 NEON proxy](../bench/results/phase97-m4/vector.csv), the median speedup over optimized C was 1.19× for 1,024 blocks and 1.00× for 32,768 blocks. The native workflow links the Kraken object on AVX-capable x86-64 machines.
