# Kuno Phase 9 — Verified schedules

A schedule is a program that chooses where to apply transformations. Kuno checks each step in Lean. An agent, a human or an ordinary search script can propose the steps. The compiled sampler has no dependency on that policy.

## Try a schedule

Build with `./scripts/check.sh`. Inspect the weighted sampler with `python3 bench/schedules.py --inspect weighted`. Each row gives the subtree path, pattern occurrence numbers, scalar reads and writes, buffer accesses, tape use and possible exits. The binary search also exposes the roles `lo`, `hi`, `mid` and `pivot`.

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

The schedule finds the first matching search, allocates two registers, peels a guarded iteration and changes branch lowering for the residual loop. The same schedule applies at a different location in a different entry. The [example policy library](../bench/schedules.py) generates 39 alternatives. Its output is a JSON array, so other tools can generate schedules without editing Kuno.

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
| `forward key` | Replace the second of two loads with a copy when the address is unchanged. Preserve the first bounds check and fault. |
| `pin slot` or `promote key role` | Allocate up to two distinct scalar slots for the whole entry. The first uses R11, the second R10. |
| `defaults outer loops` or `lower key mode` | Choose `fast`, `direct`, `branch` or `baseline`. A named override covers a guard and its body up to nested loops. |

Paths are inspection results. Use the named cursors for edits. Unknown names, missing matches, dependency conflicts, excess register requests and invalid final entries produce errors. For example, swapping `x = 1` with `y = x` fails because the second statement reads the slot written by the first. [Regression tests](../scripts/ScheduleGate.lean) include these failures and check that named cursors follow moved code.

## Proof boundaries

- [Local rules](../Kuno/Schedule/Rewrite.lean) prove equivalence of complete source executions in both directions. This includes faults, checkpoint payloads, array writes, private slots and the unread tape.
- [Edit composition](../Kuno/Schedule/Edit.lean) lifts the proof through the surrounding syntax. [Inspection](../Kuno/Schedule/Inspect.lean) helps choose a target. Every proof checks the actual subtree, so a mistaken heuristic cannot authorize an unsound transformation.
- [Finalization](../Kuno/Schedule/Program.lean) checks the source language's initialization and exit conditions and the original frame capacity. `Artifact.correct` composes the result with the [Kraken compiler theorem](kuno-compiler.md). It retains the original input assumptions, including a terminating source execution and a well-formed target layout.
- Both cached slots still write through to the frame. Two-register plans can use a resident value directly in arithmetic and comparisons. This is a fixed caller-save allocation with two slots. General liveness-based allocation and arbitrary bounds-check removal are outside this implementation.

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

## Reproduce the comparison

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
