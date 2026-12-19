# Kuno — Verified schedules

The [latest comparison](#phase-910b-and-910c) separates wider register allocation from eliminating dead scalar writes. The [x86-64 assembly guide](kuno-assembly.md) explains how to compare Kuno and Clang on identical inputs.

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
  .writeBack,
  .edit "search" .peel,
  .lower "search" { fallthrough := false }]

#eval (Kuno.Schedule.run weighted searchSchedule).map (·.plan)
#eval (Kuno.Schedule.run (Tuned.prepared false) searchSchedule).map (·.plan)
#check Artifact.correct
```

The schedule finds the first matching search, keeps two scalar values in registers until exit, peels a guarded iteration and changes branch lowering for the residual loop. The same schedule applies at a different location in a different entry. The [example policy library](../bench/schedules.py) generates 39 alternatives by default. Pass `--expanded` to include 48 further recipes guided by inspection. `--phase98` includes those and 80 more allocation and bounds policies. Its output is a JSON array, so other tools can generate schedules without editing Kuno.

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
| `registers n` | Set a limit from 2 through 6 and enable write-back. Without this command the limit is two and write-back is optional. |
| `allocate` | Fill unused registers using backward liveness and estimated savings. |
| `allocate key` or `allocate-loops` | Choose registers for a named loop or for each loop. Restore the enclosing allocation on normal exit. |
| `write-back` | Delay pinned scalar stores until a register changes roles or the function exits. |
| `buffer i` | Cache the pointer and, when possible, the length of buffer `i`. Two scalar pins can coexist with a cached buffer if `write-back` is enabled. |
| `guarded` | Omit bounds checks justified by the true arm of an index test or an earlier successful load. |
| `propagate` | Enable `guarded`, use both conjuncts of successful tests, and preserve known bounds across code that cannot modify the index. |
| `select` | Lower a supported pair of pure assignments to conditional moves. Other branches keep their usual lowering. |
| `pin slot` or `promote key role` | Pin distinct slots for the entry in the order R11, R10, R14, R15, RBX, RBP, up to the configured limit. |
| `defaults outer loops` or `lower key mode` | Choose `compact`, `fast`, `direct`, `branch` or `baseline`. Compact mode reorders additions with a resident operand and forwards a grouped index computation to its load. A named override covers a guard and its body up to nested loops. |

Append `+temps` to a mode to keep a temporary in RCX where safe. Append `+fold` to use frame operands and compare pinned registers in place. For example, `["lower", "bs", "compact+temps+fold"]` enables both in the selected search loop. In Lean the corresponding passes are `{ reorder := true, temps := true, foldInputs := true }`.

Paths are inspection results. Use the named cursors for edits. Unknown names, missing matches, dependency conflicts, excess register requests and invalid final entries produce errors. For example, swapping `x = 1` with `y = x` fails because the second statement reads the slot written by the first. [Regression tests](../scripts/ScheduleGate.lean) include these failures and check that named cursors follow moved code.

## Proof boundaries

- [Local rules](../Kuno/Schedule/Rewrite.lean) prove equivalence of complete source executions in both directions. This includes faults, checkpoint payloads, array writes, private slots and the unread tape.
- [Edit composition](../Kuno/Schedule/Edit.lean) lifts the proof through the surrounding syntax. [Inspection](../Kuno/Schedule/Inspect.lean) helps choose a target. Every proof checks the actual subtree, so a mistaken heuristic cannot authorize an unsound transformation.
- [Finalization](../Kuno/Schedule/Program.lean) checks the source language's initialization and exit conditions and the original frame capacity. `Artifact.correct` composes the result with the [Kraken compiler theorem](kuno-compiler.md). It retains the original input assumptions, including a terminating source execution and a well-formed target layout.
- [Loop motion](../Kuno/Schedule/Motion.lean) preserves zero-iteration behavior and checkpoint fields. The [allocation proof](../Kuno/Compiler/Allocation.lean) covers both write-through and write-back. Every exit restores the callee-saved registers. The default also restores every scalar. [Scratch mode](#phase-910b-and-910c) requires an explicit choice by the caller.
- [Bounds facts](../Kuno/Compiler/Bounds.lean) track a specific slot and buffer. A load that overwrites its index invalidates that fact. The [shared dependency analysis](../Kuno/Lang/Effects.lean) proves that a statement preserves unmodified scalar values and all buffer lengths. Loop bodies start from the guard that just succeeded, so facts from earlier iterations cannot leak into a later one. [Instruction selection](../Kuno/Compiler/Select.lean) handles a grouped index assignment and load, and branches of the form `if a < b then x := u else y := v + k` for scalar slots and `0 ≤ k < 128`.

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

## Phase 9.8 results

A schedule can keep two scalars, an array pointer and its length in registers without growing the frame. For example, this schedule pins the shuffle index and the first sampled row.

```lean
import Kuno.Schedule.Program
import Kuno.Lang.Tuned
open Kuno.Schedule Kuno.Lang.Programs

def shuffleRegisters : Script :=
  [.pin 0, .pin 2, .writeBack, .buffer 0, .propagate]

#eval (Kuno.Schedule.run Tuned.mulShuffle shuffleRegisters).map (·.plan)
#check Kuno.Compiler.Span.flush
#check Artifact.correct
```

**Why the frame fits.** With write-back, R11 and R10 carry the current values of the two pinned slots. After loading both, the compiler uses their old cells to save the caller's R12 and R13. Those registers can now hold the pointer and length. [`Pins.loan_ok`](../Kuno/Compiler/Memory.lean) proves that the two cells are distinct and both are eligible for write-back. [`Span.borrow` and `Span.restore`](../Kuno/Compiler/Allocation.lean) prove the save and restore sequences. The compiler reloads the caller's registers before flushing the scalar values. A region that leaves the allocation unchanged pays no transition cost.

With one scalar pin the pointer occupies R10. With no pins the pointer and length occupy R10 and R11. A write-through schedule with two pins has no free cell, so the scheduler rejects a simultaneous buffer request. Scripts that omit the new steps still reproduce the old code.


### Paired results

The [M4 experiment](../bench/results/phase98-m4/run.json) included all 225 Phase 9.7 candidates and 78 new ones after excluding two duplicates. Both selectors trained on the same 32 rounds with the same 2% size tie break. [Held-out comparisons](../bench/results/phase98-m4/comparison.json) use a separate 32 rounds. Per workload we took the median of paired time ratios, then geometric means across workloads and across the eleven equally weighted entries. The timing target was the experimental ARM64 translation with prefilled words. The independent C code was compiled with Clang `-O3`.

| Changed entry | New selection | Speedup over Phase 9.7 search | Time / Clang time |
|---|---|---:|---:|
| `gcc_shuffle` | Two scalar pins and a buffer | 1.282× | 2.73× |
| `mul_shuffle` | Two scalar pins and a buffer | 1.233× | 3.27× |
| `weighted` | Write-back for `lo` and `hi` | 1.097× | 2.22× |
| `speculative` | Two scalar pins and the draft buffer | 1.165× | 2.17× |
| `spec_cdf` | Write-back for `lo` and `hi` | 1.077× | 1.50× |
| **All eleven** | Six unchanged | **1.073×** | **1.60×** |

The control reselected its winners in this run. Comparing against the exact saved Phase 9.7 choices on these same rounds gives 1.068×. The new selection takes 4,653 x86-64 bytes, up from 4,455 for the paired control and 4,488 for the saved choices. The speedup over the original Phase 7 emitter is 2.098×.

### What changed on x86-64

The [offline report](../bench/results/phase98-x64/comparison.html) compares the new selection and Clang. Each row below compares the [archived Phase 9.75 paths](../bench/results/phase975-x64/probes.csv) to the [new paths](../bench/results/phase98-x64/probes.csv). Frame counts include saving and restoring R12 and R13.

| Checked call | Instructions before → after | Frame accesses before → after | Descriptor reads before → after |
|---|---:|---:|---:|
| `gcc_shuffle` 31 rows | 1,571 → 1,278 | 618 → 325 | 226 → 2 |
| `mul_shuffle` 31 rows | 1,404 → 1,140 | 636 → 370 | 199 → 2 |
| `weighted` 256 labels | 273 → 256 | 92 → 75 | 17 → 17 |
| `speculative` recovery | 5,406 → 4,871 | 2,295 → 1,760 | 544 → 274 |
| `spec_cdf` recovery | 284 → 267 | 98 → 81 | 22 → 22 |

The [per-plan probes](../bench/results/phase98-x64/probe-plans.csv) illustrate the register tradeoff. On `mul_shuffle`, reserving both scalar registers for the descriptor reduced descriptor reads to two but left 635 frame accesses. Saving R12 and R13 in the freed cells brought that down to 370. The compiler also proved 15 more bounds checks redundant on this input. Both versions performed the same 60 array reads and 60 writes.

There are costs on short paths. The selected `speculative` acceptance path grew from 31 to 36 instructions. The weighted search eliminated all 17 overwritten scalar stores, but its selected version still reads descriptors each iteration. A different candidate needed only 246 instructions against the winner's 256 on this input. These counts and the [CPU models](../bench/results/phase98-x64/models.csv) do not establish native x86-64 speed.

### Reproduce Phase 9.8

```sh
./scripts/check.sh
out=.lake/build/phase98
mkdir -p "$out"
python3 bench/schedules.py --phase98 > "$out/schedules.json"
python3 bench/optimize.py --control phase97 --seed 98100 --rounds 32 \
  --schedules "$out/schedules.json" --output "$out"
python3 bench/report.py "$out"
uv run --no-project --python 3.12 --with unicorn==2.1.4 --with pyelftools==0.32 \
  python bench/trace_plans.py "$out"
uv run --no-project --python 3.12 --with unicorn==2.1.4 --with pyelftools==0.32 \
  python bench/assembly.py --selection "$out/selection.json" --mca --output "$out/assembly"
cmp "$out/selected.o" "$out/assembly/replay/selected.o"
```

The [55,936 timing rows](../bench/results/phase98-m4/rounds.csv.gz), [scores](../bench/results/phase98-m4/scores.json), [recipes](../bench/results/phase98-m4/schedules.json), [selection](../bench/results/phase98-m4/selection.json) and [winning scripts](../bench/results/phase98-m4/selected-schedules.json) retain the original run. For the archived comparison pass `--selection bench/results/phase98-m4/selection.json`. See the [assembly guide](kuno-assembly.md#reproduce) for LLVM-MCA options. Unicorn checked 17,632 candidate calls, 530 candidate probes and 702 Lean inputs plus 20 probes each on the selected object and Clang. The [manifest](../bench/results/phase98-x64/manifest.json) records both object hashes.

## Phase 9.10a temporaries and instruction selection

The [emitter](../Kuno/Compiler/Emit.lean) checks whether the instructions for a left expression leave RCX free. If they do, `+temps` moves the computed right value there until the operation consumes it. Otherwise the compiler spills as before. [`evalExpr`](../Kuno/Compiler/Expr.lean) proves the register guarantee recursively. For instance, adding 127 to a slot can use an immediate while the same expression with 128 needs RCX under the current encoding policy.

The `+fold` pass lets arithmetic and comparisons read unpinned frame cells directly and can compare a pinned left operand in place. [`direct_value`](../Kuno/Compiler/Expr.lean) excludes reading a stale scalar cell even when the caller's saved register occupies it. Both choices preserve [`Artifact.correct`](../Kuno/Schedule/Program.lean), including the exact final scalar values, cursor, faults and buffer effects.

### Results

The [experiment](../bench/results/phase910a-m4/run.json) kept all 303 Phase 9.8 candidates and tried each modifier separately and together on each of the 11 archived selections. Of the 33 recipes, 16 emitted new bodies. Both searches trained on the same 32 rounds with the 2% size tie break. The [paired comparison](../bench/results/phase910a-m4/comparison.json) uses 32 held-out rounds on prefilled inputs. **Timings measure the experimental M4 ARM64 translation.** A folded memory operand still needs a load on Arm.

| Entry | Speedup over 9.8 search | Time / Clang `-O3` time |
|---|---:|---:|
| `gcc_shuffle` | 1.257× | 2.053× |
| `mul_shuffle` | 1.234× | 2.659× |
| `speculative` | 1.231× | 1.758× |
| `weighted` | 1.015× | 2.128× |
| `spec_cdf` | 0.989× | 1.509× |
| **All eleven, geometric mean** | **1.066×** | **1.481×** |

The control took 1.579× Clang time in this run. The [selected code](../bench/results/phase910a-m4/selection.json) is 2.243× faster than the original emitter on the same measurements. In the [per-plan results](../bench/results/phase910a-x64/probe-plans.csv), combining both passes reduced recovery to 4,198 x86 instructions, yet `+temps` alone won the M4 timing search. Keeping these choices independent lets the selector adapt to the target.

| Checked x86-64 input | Instructions, 9.8 → selected | Expression spill accesses | Frame accesses |
|---|---:|---:|---:|
| `gcc_shuffle`, 31 rows | 1,278 → 1,202 | 60 → 0 | 325 → 265 |
| `mul_shuffle`, 31 rows | 1,140 → 1,062 | 90 → 0 | 370 → 280 |
| `speculative`, recovery | 4,871 → 4,604 | 534 → 0 | 1,760 → 1,226 |
| `weighted`, 256 labels | 256 → 245 | 0 → 0 | 75 → 75 |

Unicorn checked [18,605 calls on Lean inputs](../bench/results/phase910a-x64/vector-plans.csv.gz) and 556 targeted calls across 319 variants. The exported functions had zero expression spill accesses on all [702 Lean inputs](../bench/results/phase910a-x64/vectors.csv.gz) and [20 targeted calls](../bench/results/phase910a-x64/probes.csv). Other expressions may still spill. The [annotated comparison](../bench/results/phase910a-x64/comparison.html) and [CPU models](../bench/results/phase910a-x64/models.csv) help identify remaining costs. For example, 951 of the 1,226 frame accesses in recovery touch scalar slots.

### Reproduce Phase 9.10a

After `./scripts/check.sh`, run the following from the repository root.

```sh
out=.lake/build/phase910
mkdir -p "$out"
python3 bench/schedules.py --phase910 > "$out/schedules.json"
python3 bench/optimize.py --control phase98 --seed 101100 --rounds 32 \
  --schedules "$out/schedules.json" --output "$out"
python3 bench/report.py "$out"
uv run --no-project --python 3.12 --with unicorn==2.1.4 --with pyelftools==0.32 \
  python bench/trace_plans.py "$out" --all-inputs
uv run --no-project --python 3.12 --with unicorn==2.1.4 --with pyelftools==0.32 \
  python bench/assembly.py --selection "$out/selection.json" --mca --output "$out/assembly"
cmp "$out/selected.o" "$out/assembly/replay/selected.o"
```

For a timing-free replay use `python3 bench/report.py bench/results/phase910a-m4` to read the [58,816 saved rounds](../bench/results/phase910a-m4/rounds.csv.gz). Pass `--selection bench/results/phase910a-m4/selection.json` to the assembly driver to rebuild the archived winners. See the [assembly guide](kuno-assembly.md#reproduce) for model options.

## Phase 9.10b and 9.10c

**9.10b keeps loop state in registers.** The [allocator](../Kuno/Schedule/Liveness.lean) ranks slots across an entry or a named loop. It estimates loads and stores avoided, including values carried around a back edge. For each of the four additional registers it charges six instructions for saving and restoring the register. Use `["registers","6"]` before `["allocate"]` to search within that limit. The limit is a maximum. An explicit `pin` takes priority.

The [bank proof](../Kuno/Compiler/Bank.lean) keeps each borrowed register's original value in the frame word of its resident scalar. Compatible allocations continue across operations and loop iterations. A change of allocation restores the full frame first. The proof covers arbitrary choices of slots, independently of the ranking.

**9.10c makes scalar contents private on exit.** Set `"scratch": true` on a recipe and pass `--scratch` when searching or replaying it. Only use this [calling convention](kuno-compiler.md#calling-from-a-system-v-x86-64-client) when the caller ignores every scalar slot after the call. Saved register contents can remain in these cells. The caller still receives every result or checkpoint field, the exact cursor, faults and committed buffer writes.

[Dead assignment elimination](../Kuno/Schedule/Dead.lean) works backward through branches and computes a fixed point at loop headers. An unused `set` or a `mulWide` with both outputs dead creates no demand for its inputs. This removes chains of dead writes. Loads, stores, draws and operations that might fault stay in the program. The pass rechecks initialization and workspace capacity. The emitter also omits final write-back of register-resident scalars.

`Artifact.scratch_correct` relates the emitted code to the original entry on each terminating execution. [`Rule.compiledScratch`](../Kuno/Schedule/Law.lean) combines that guarantee with a sampling rule under its input and observation assumptions. For example, when a packing rule hides the cursor, the compiled code still returns the exact cursor of the packed algorithm.

```lean
import Kuno.Schedule.Law
import Kuno.Lang.Tuned
open Kuno.Schedule Kuno.Lang.Programs

def wideShuffle : Script := [
  .registers 6, .pin 0, .pin 2, .buffer 0, .allocate, .propagate,
  .defaults { temps := true, foldInputs := true } { temps := true, foldInputs := true }]

#eval (Kuno.Schedule.run Tuned.mulShuffle wideShuffle).map (·.plan.extra)
#check Artifact.correct
#check Artifact.scratch_correct
#check Rule.compiledScratch
```

### Paired results on the M4

The [run](../bench/results/phase910bc-m4/run.json) timed the **experimental ARM64 translation** with extra Arm register promotion disabled. All contenders, including Clang `-O3`, receive refreshed arguments before each call. The control reselects from 319 previous candidates. Adding 31 full-frame and 37 scratch candidates brings the total to 387 after deduplication. Each search uses the same 32 training rounds and prefers smaller code within 2% of the best score. Ratios use the other 32 rounds. Each entry has equal weight.

| Entry | Full frame over 9.10a | Allow scratch over full frame | Combined over 9.10a | Selected time / Clang time |
|---|---:|---:|---:|---:|
| `gcc_shuffle` | 1.150× | 0.999× | 1.148× | 1.605× |
| `mul_shuffle` | 1.465× | 1.004× | 1.473× | 1.811× |
| `weighted` | 1.089× | 1.026× | 1.121× | 1.791× |
| `speculative` | 1.055× | 0.999× | 1.057× | 1.626× |
| `spec_cdf` | 1.078× | 1.016× | 1.092× | 1.377× |
| `spec_reuse` | 1.076× | 1.007× | 1.082× | 1.375× |
| **All eleven, geometric mean** | **1.076×** | **1.005×** | **1.082×** | **1.334×** |

The six rows above selected scratch recipes with the same register policies as their full-frame winners. The other five entries kept the control choice. The three speedup columns are computed independently from paired medians. The [selected code](../bench/results/phase910bc-m4/selected-schedules.json) took 1.334× Clang time, down from 1.442× for the control in this run. Scratch mode's clearest benefit was smaller code. The eleven x86-64 functions totaled 4,574 bytes for the control, 6,047 with wider allocation and 4,747 after allowing scratch exits.

All 50 scratch recipes retained every source operation. The savings came from omitting scalar stores at exits. The [compiler regression](../scripts/CompilerGate.lean) separately checks that an unused multiply vanishes from scratch code and remains in full-frame code. A multiply with just one unused output still writes both destinations.

### What changed in the x86-64 objects

The [per-plan traces](../bench/results/phase910bc-x64/probe-plans.csv) use the control and winners from this run. Counts are per call. Frame accesses include scalar, descriptor, spill and output words. Clang may also use stack memory.

| Input | Kuno frame accesses, control → full → selected | Kuno instructions, control → selected | Clang instructions |
|---|---:|---:|---:|
| `gcc_shuffle`, 31 rows | 265 → 198 → 194 | 1,202 → 1,193 | 697 |
| `mul_shuffle`, 31 rows | 280 → 161 → 155 | 1,062 → 1,061 | 668 |
| `weighted`, 256 labels | 75 → 39 → 33 | 245 → 259 | 100 |
| `speculative`, accept | 20 → 26 → 22 | 36 → 41 | 18 |
| `speculative`, recover | 1,226 → 295 → 291 | 4,604 → 3,936 | 1,097 |

Short calls pay for saving registers. Across the 702 Lean inputs, Kuno's executed instruction count rose from 56,694 to 59,087. Across 20 targeted calls it fell from 8,287 to 7,661. These are test sets with different path mixes. Recovery alone went from 951 scalar accesses to 16, leaving 274 buffer descriptor reads and one output write.

Unicorn checked [22,536 calls on Lean inputs](../bench/results/phase910bc-x64/vector-plans.csv.gz) and 670 targeted calls across the candidates. The [annotated comparison](../bench/results/phase910bc-x64/comparison.html) covers the selected objects and Clang on identical inputs. The [160 LLVM-MCA runs](../bench/results/phase910bc-x64/models.csv) model Skylake and Zen 3 under two memory alias assumptions. Native Intel and AMD measurements and counters remain deferred to the paper evaluation.

### Reproduce Phase 9.10b and 9.10c

Read the [71,232 saved timings](../bench/results/phase910bc-m4/rounds.csv.gz) with `python3 bench/report.py bench/results/phase910bc-m4`. For full-frame schedules only, generate `--phase910b` and omit `--scratch`. To repeat the mixed experiment after `./scripts/check.sh`, run the commands below.

```sh
out=.lake/build/phase910bc
mkdir -p "$out"
python3 bench/schedules.py --phase910c > "$out/schedules.json"
python3 bench/optimize.py --control phase910a --scratch --seed 110100 --rounds 32 \
  --schedules "$out/schedules.json" --output "$out"
python3 bench/report.py "$out"
uv run --no-project --python 3.12 --with unicorn==2.1.4 --with pyelftools==0.32 \
  python bench/trace_plans.py "$out" --all-inputs
uv run --no-project --python 3.12 --with unicorn==2.1.4 --with pyelftools==0.32 \
  python bench/assembly.py --scratch --selection "$out/selection.json" --mca --output "$out/assembly"
cmp "$out/selected.o" "$out/assembly/replay/selected.o"
```
