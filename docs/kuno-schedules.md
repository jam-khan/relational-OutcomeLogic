# Kuno — Verified schedules

The [sampler optimizations](#phase-914-sampler-optimizations) build on [register scheduling](#phase-913-register-allocation-and-scheduling), [instruction selection](#phase-912-instruction-selection), [loop optimizations](#phase-911-loop-optimizations) and [exit contracts](#phase-910b-and-910c). The [assembly guide](kuno-assembly.md) explains how to compare Kuno and Clang on identical inputs.

The [ten-entry transfer study](kuno-transfer.md) measures these passes on new algorithms with independent Clang baselines. The [compiler backlog](kuno-compiler-backlog.md) lists the deferred experiments.

A schedule is a program that chooses where to apply transformations. Kuno checks each step in Lean. An agent, a human or an ordinary search script can propose the steps. The compiled sampler has no dependency on that policy.

[The weighted selector](kuno-rewrites.md#weighted-sampling-with-a-common-factor) checks a proposed range reduction and table size, then applies the supplied schedule to the inverse lookup.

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
| `unswitch key` | Lift the invariant first conjunct of a branch at the start of the loop. The other conjunct stays inside the loop. |
| `licm key` | Hoist a prefix of independent invariant assignments, then try unswitching. Leave the loop alone when neither rule applies. |
| `version key b` | For a loop guarded by `i < len(a)`, test `len(a) ≤ len(b)` outside the loop. The cursor follows the fast version. |
| `nonempty key` | Put the loop behind a copy of its guard. The cursor follows the guarded loop. |
| `registers n` | Set a limit from 2 through 6 and enable write-back. Without this command the limit is two and write-back is optional. |
| `allocate` | Fill unused registers using backward liveness and estimated savings. |
| `allocate key` or `allocate-loops` | Choose registers for a named loop or for each loop. Restore the enclosing allocation on normal exit. |
| `delay key` | Acquire scalar and buffer registers only inside a named loop, sequence or branch. Rank slots using that subtree. Combine with `nonempty` to skip setup on a zero-trip loop. |
| `write-back` | Delay pinned scalar stores until a register changes roles or the function exits. |
| `buffer i` | Cache the pointer and, when possible, the length of buffer `i`. Two scalar pins can coexist with a cached buffer if `write-back` is enabled. |
| `buffers a b` | Cache two distinct base pointers in R12 and R13. Enables write-back and needs two scalar pins, explicit or automatic. |
| `limit i` | Keep buffer `i`'s length in RDX. Use `+fold` to compare a resident index with it directly. |
| `guarded` | Omit bounds checks justified by the true arm of an index test or an earlier successful load. |
| `propagate` | Enable `guarded`, use both conjuncts of successful tests, and preserve known bounds across code that cannot modify the index. |
| `ranges` | Enable propagation, check loop invariants and derive bounds for paired buffers and unsigned binary-search midpoints. |
| `samples` | Enable `ranges` and infer bounds for products, quotients and remainders across draws and retries. |
| `paired` | Add the parity of the number of remaining rows to `samples`. Prove both swaps of a pair are in range. |
| `select` | Lower a supported pair of pure assignments to conditional moves. Other branches keep their usual lowering. |
| `pin slot` or `promote key role` | Pin distinct slots for the entry in the order R11, R10, R14, R15, RBX, RBP, up to the configured limit. |
| `defaults outer loops` or `lower key mode` | Choose `compact`, `fast`, `direct`, `branch` or `baseline`. Compact mode reorders additions with a resident operand and forwards a grouped index computation to its load. A named override covers a guard and its body up to nested loops. |

Append `+temps` to a mode to keep a temporary in RCX where safe. Append `+fold` to use frame operands and compare pinned registers in place. Append `+stride` for direct induction updates and scaled register indexing. For example, `["lower", "bs", "compact+temps+fold+stride"]` enables all three for the selected loop.

The [instruction selection modifiers](#phase-912-instruction-selection) are `+dest`, `+inplace`, `+flow` and `+reuse`. The [register scheduling modifiers](#phase-913-register-allocation-and-scheduling) are `+pressure` and `+pipeline`. Use `+safe` to remove arithmetic checks with a proof and `+draw` to fuse a tape read with a product. These modifiers work with both `lower` and `defaults`.

Paths are inspection results. Use the named cursors for edits. Unknown names, missing matches, dependency conflicts, excess register requests and invalid final entries produce errors. For example, swapping `x = 1` with `y = x` fails because the second statement reads the slot written by the first. [Regression tests](../scripts/ScheduleGate.lean) include these failures and check that named cursors follow moved code.

## Proof boundaries

- [Local rules](../Kuno/Schedule/Rewrite.lean) prove equivalence of complete source executions in both directions. This includes faults, checkpoint payloads, array writes, private slots and the unread tape.
- [Edit composition](../Kuno/Schedule/Edit.lean) lifts the proof through the surrounding syntax. [Inspection](../Kuno/Schedule/Inspect.lean) helps choose a target. Every proof checks the actual subtree, so a mistaken heuristic cannot authorize an unsound transformation.
- [Finalization](../Kuno/Schedule/Program.lean) checks the source language's initialization and exit conditions and the original frame capacity. `Artifact.correct` composes the result with the [Kraken compiler theorem](kuno-compiler.md). It retains the original input assumptions, including a terminating source execution and a well-formed target layout.
- [Loop motion](../Kuno/Schedule/Motion.lean) preserves zero-iteration behavior and checkpoint fields. The [allocation proof](../Kuno/Compiler/Allocation.lean) covers both write-through and write-back. Every exit restores the callee-saved registers. The default also restores every scalar. [Scratch mode](#phase-910b-and-910c) requires an explicit choice by the caller.
- The [bounds analysis](../Kuno/Compiler/Facts.lean) invalidates facts about overwritten slots. The [proof](../Kuno/Compiler/Bounds.lean) uses [dependencies](../Kuno/Lang/Effects.lean) to justify preserving other facts. Only facts reestablished at the back edge can be assumed on subsequent iterations. [Instruction selection](../Kuno/Compiler/Select.lean) also checks the facts used by a grouped index assignment and load.

## Changing the randomness contract

[A sampling rule](../Kuno/Schedule/Law.lean) fixes the caller's observation and input conditions. `Rule.equivalent` lifts a rule that preserves visible refill requests to an [observation contract for adaptive clients](kuno-observations.md). `Rule.follow` chains compatible rules. `Rule.schedule` permits any exact schedule after a probabilistic change. `Rule.compiled` transfers the projected law to the answers implemented under Kraken, given a total target-tape specification.

[`Rule.ofProof`](kuno-logic.md) turns a pRelOL proof into a finite-buffer rule. For example, `modMultiply` replaces modulo rejection with multiply-high rejection when the bound is positive and the caller supplies the correct threshold. The complete result laws agree at every capacity even though a fixed tape can distinguish the entries.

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

## Phase 9.11 loop optimizations

A scan over draft and target tables pays for two loads per row. The old code also fetched the target pointer and length on every iteration. The following schedule checks the relative lengths once, then keeps both base addresses in registers only on the fast path.

```lean
import Kuno.Schedule.Recipe
import Kuno.Lang.Production
open Kuno.Schedule Kuno.Lang.Programs

def scanSchedule : Script := [
  .find "scan" "loop" 0,
  .edit "scan" (.version 1),
  .delay "scan",
  .registers 6, .allocate, .buffers 0 1, .ranges,
  .lower "scan" { reorder := true, temps := true, foldInputs := true, stride := true }]

#eval (Kuno.Schedule.run speculative scanSchedule).map (·.plan)
#check Kuno.Compiler.midpoint_lt
#check Kuno.Compiler.backEdge
#check Artifact.correct
```

| Phase | Change | What Lean checks |
|---|---|---|
| 9.11a | [Two cached pointers](../Kuno/Compiler/Allocation.lean) | R12 and R13 hold distinct buffer roles. R13 stops serving as the first length. Both caller values are restored even on a fault. |
| 9.11b | [Loop-invariant code motion](../Kuno/Schedule/Motion.lean) | Hoisted assignments stay behind the entry guard. Unswitching requires the moved test's inputs to survive writes on both arms. In `gcc_shuffle` the size test moves out while the parity test stays inside. |
| 9.11c | [Loop bounds](../Kuno/Compiler/Bounds.lean) | A bound must follow from the entry path and survive the back edge. A join keeps the intersection of its arms. If `lo < hi ≤ length`, then `lo + ((hi - lo) >> 1)` is in range even near the unsigned word limit. |
| 9.11d | [Induction updates and addressing](../Kuno/Compiler/Operations.lean) | A single current register can receive `addq` with a small constant in place. A proved index can address a word directly as `(base,index,8)`. Aliased register copies and unproved accesses use the ordinary lowering. |
| 9.11e | [Delayed allocation](../Kuno/Schedule/Program.lean) | Registers are acquired on entry to the selected region. Normal exit restores the enclosing allocation. A return inside the region obeys the selected full-frame or scratch contract. |

**Unequal lengths matter.** If the second table is shorter, the scan might still find an answer before reaching its end. The fallback keeps the original per-access checks. The [machine tests](../scripts/CompilerGate.lean) also copy into a short writable destination and check the prefix committed before a fault. Another test breaks a binary search's upper bound on the first iteration and checks that the second access faults.

### Timing on the M4

The [experiment](../bench/results/phase911-m4/run.json) timed the experimental ARM64 translation against Clang `-O3`. It added 80 loop recipes to the previous 289. Including fixed plans and removing duplicate code left 457 candidates. The control reselected from the 387 previous candidates in the same run. Both pools allowed scratch cells, refreshed arguments before every call and preferred smaller code within 2% of the best training score.

The [comparison](../bench/results/phase911-m4/comparison.json) uses 32 rounds for selection and 32 separate rounds for evaluation. Each workload contributes the median of paired time ratios. Geometric means give each workload within an entry equal weight, then each entry equal weight.

| Entry | Selected change | 9.10bc time / 9.11 time | 9.11 time / Clang time | x86-64 bytes, old → new |
|---|---|---:|---:|---:|
| `gcc_shuffle` | In-place steps | 0.998× | 1.897× | 941 → 917 |
| `mul_shuffle` | Pin swap values and use scaled addresses | 1.028× | 1.758× | 1,048 → 1,011 |
| `weighted` | Prove midpoint in range | 1.054× | 1.685× | 340 → 305 |
| `speculative` | Two pointers, versioned scan, delayed allocation | 1.274× | 1.308× | 425 → 513 |
| `spec_cdf` | Prove midpoint in range | 1.063× | 1.256× | 363 → 335 |
| `spec_reuse` | Prove midpoint in range | 1.031× | 1.362× | 464 → 436 |
| **All 11 entries** | Five unchanged | **1.038×** | **1.308×** | **4,773 → 4,709** |

All six changed entries use the private scalar [scratch contract](#phase-910b-and-910c). Together they gained 1.071×. The largest gain was `spec_4096` at 1.407×. Weighted choice gained 1.167× at eight labels and only 1.001–1.002× at 256 and 16,384 labels. GCC shuffle stayed roughly flat. Its unswitched scratch variant with swap pins used 1,346 bytes and gained 1.019× on the held-out rounds. The selector chose the smaller 917-byte variant on the training rounds.

**What if the caller needs every scalar on exit?** The report's `oldFull/full` column reselects from both pools with scratch disabled. The loop passes give 1.035× overall and 1.242× for speculative sampling under that contract. Allowing scratch in the new pool gives another 1.009× overall and reduces total code size from 5,459 to 4,709 bytes.

### What changed on x86-64

Unicorn replayed [25,824 Lean input calls](../bench/results/phase911-x64/vector-plans.csv.gz) and [791 probe calls](../bench/results/phase911-x64/probe-plans.csv) across the 457 candidates. All 23,206 calls from the previous pool reproduced their archived counts. The [assembly comparison](../bench/results/phase911-x64/comparison.html) also checks the exported winners and Clang on 702 inputs and 20 probes each.

| Probe | Instructions, 9.10bc → 9.11 | Clang instructions | Kuno frame accesses, 9.10bc → 9.11 |
|---|---:|---:|---:|
| GCC shuffle, 31 rows | 1,193 → 1,118 | 697 | 194 → 194 |
| Multiply shuffle, 31 rows | 1,061 → 866 | 668 | 155 → 65 |
| Weighted choice, 256 labels | 259 → 235 | 100 | 33 → 25 |
| Speculative accept | 41 → 27 | 18 | 22 → 14 |
| Speculative recovery | 3,936 → 2,864 | 1,097 | 291 → 165 |
| CDF recovery | 261 → 237 | 101 | 43 → 35 |
| Reuse recovery | 287 → 263 | 105 | 48 → 40 |

On acceptance, delaying allocation saves 14 instructions. On recovery, the length test outside the loop cuts conditional branches from 543 to 409. Keeping both base pointers saves another 135 instructions relative to the delayed one-pointer version (2,999 → 2,864). The loop still reads the primary length from memory. It executes 143 descriptor accesses against Clang's three.

The [llvm-mca estimates](../bench/results/phase911-x64/models.csv) illustrate why instruction counts alone are insufficient. Weighted choice drops eight bounds checks at 256 labels, yet the Skylake estimate with aliasing allowed stays at 154 cycles. Speculative recovery drops from 885 to 719 cycles under the same model. Native x86-64 timing and hardware counters remain deferred.

### Reproduce Phase 9.11

Read the [84,672 saved timings](../bench/results/phase911-m4/rounds.csv.gz) with `python3 bench/report.py bench/results/phase911-m4`. To repeat the search after `./scripts/check.sh`, start with the following commands.

```sh
out=.lake/build/phase911
mkdir -p "$out"
python3 bench/schedules.py --phase911 > "$out/schedules.json"
python3 bench/optimize.py --control phase910bc --scratch --seed 111100 --rounds 32 \
  --schedules "$out/schedules.json" --output "$out"
python3 bench/report.py "$out"
```

Run the `trace_plans.py`, `assembly.py` and `cmp` commands from [the previous experiment](#reproduce-phase-910b-and-910c) with the same `out`. To rebuild only the [archived selection](../bench/results/phase911-m4/selection.json), use `python3 bench/optimize.py --scratch --apply bench/results/phase911-m4/selection.json --output .lake/build/phase911-replay`.

## Phase 9.12 instruction selection

In speculative sampling, recovery compares the ticket with `target[i] - draft[i]`. If the ticket skips the row, the same difference is subtracted. The following schedule computes it once. Both array pointers and the loop bound stay in registers on the fast path.

```lean
import Kuno.Schedule.Recipe
import Kuno.Lang.Production
open Kuno.Compiler Kuno.Schedule Kuno.Lang.Programs

def scanPasses : Passes := {
  reorder := true, temps := true, foldInputs := true, stride := true,
  dest := true, inplace := true, flow := true, reuse := true }

def recovery : Script := [
  .find "hot" "loop" 0, .edit "hot" (.version 1),
  .registers 6, .ranges, .allocate, .defaults scanPasses scanPasses,
  .buffers 0 1, .limit 0]

#guard (Kuno.Schedule.run speculative recovery).toOption.isSome
#check Artifact.correct
#check Artifact.scratch_correct
```

| Phase | Choice | When the compiler can use it |
|---|---|---|
| 9.12a | [`+dest`](../Kuno/Compiler/Destination.lean) | Load a table or tape word into its destination, move simple operands directly, or store an output from a resident register. With `select`, two conditional moves can update the search bounds directly. |
| 9.12b | [`limit i`](../Kuno/Compiler/Allocation.lean) | Cache a length in RDX. Operations that need RDX temporarily release it and reload the length on continuation. |
| 9.12c | [`+inplace`](../Kuno/Compiler/Destination.lean) | Update `x` for `x + e`, `x - e` or `x & e` when the destination is the only writable copy. Evaluate a complex right operand before overwriting `x`. |
| 9.12d | [`+flow`](../Kuno/Compiler/Flow.lean) | Use a proven guard, fall through simple comparisons including negated tests, and omit a jump and join label when the alternative emits no code. |
| 9.12e | [`+reuse`](../Kuno/Compiler/Select.lean) | Share identical expressions in adjacent assignments if the first write preserves all inputs. The [threshold rule](../Kuno/Compiler/Flow.lean) also covers `if x < e then return … else x := x - e`. |

The passes are opt-in. [Simulation](../Kuno/Compiler/Correct.lean) covers all plans, including the ordinary fallback for unsupported patterns. The [regression tests](../scripts/CompilerGate.lean) cover aliased destinations, tape exhaustion, faults, input changes between identical expressions and RDX reuse after arithmetic and memory accesses.

### Phase 9.12f results

The [M4 run](../bench/results/phase912-m4/run.json) added 110 recipes to the previous 369. After deduplication, including labels with no incoming jump, 80 new candidates joined the previous 457. The selector trained on 32 rounds and preferred smaller code within 2% of the best score. The [comparison](../bench/results/phase912-m4/comparison.json) uses 32 separate rounds and reselects both pools in the same run. Ratios are medians over matched rounds, then geometric means over workloads and entries.

| Entry | 9.11 time / 9.12 time | 9.12 time / Clang time | x86-64 bytes, old → new |
|---|---:|---:|---:|
| `gcc_pair` | 1.098× | 1.025× | 313 → 340 |
| `gcc_shuffle` | 1.005× | 1.751× | 941 → 889 |
| `mul_shuffle` | 1.001× | 1.762× | 1,011 → 965 |
| `weighted` | 1.354× | 1.249× | 305 → 263 |
| `speculative` | 1.055× | 1.252× | 513 → 466 |
| `spec_cdf` | 1.145× | 1.138× | 335 → 385 |
| `spec_reuse` | 1.142× | 1.131× | 436 → 435 |
| **All 11 entries** | **1.068×** | **1.215×** | **4,736 → 4,625** |

These times compare the experimental ARM64 translation with native ARM64 Clang `-O3`. Four entries kept the control choice. Both pools allowed private scalar scratch cells. Reselecting both under the full-frame contract gives 1.056× overall. The shuffles remain the largest gaps.

**Weighted search.** With all inputs resident, the two bound updates take five instructions instead of 13. The entire loop iteration drops from 24 to 15. The [assembly report](../bench/results/phase912-x64/comparison.html) shows 159 executed instructions for 256 labels, down from 235. Clang executes 100. The M4 speedup ranges from 1.197× at eight labels to 1.456× at 16,384.

**Speculative sampling.** The [probe traces](../bench/results/phase912-x64/probe-plans.csv) expose a tradeoff hidden by aggregate timings. The control executes 27 instructions on acceptance and 2,864 on recovery. The selected schedule acquires registers at entry and executes 42 and 1,792 respectively. Descriptor accesses on recovery fall from 143 to eight. Clang executes 18 and 1,097 instructions respectively.

For an acceptance-heavy workload, append `.delay "hot"` to `recovery`. This is `sched_p912_cached_scratch` under the scratch contract. It executes 27 instructions on acceptance and 1,795 on recovery. It uses 486 bytes against 466 for the winner, with almost identical held-out speedup over the control (1.054× versus 1.055×).

### Reproduce Phase 9.12

Read the [99,008 timings](../bench/results/phase912-m4/rounds.csv.gz) with `python3 bench/report.py bench/results/phase912-m4`. After `./scripts/check.sh`, use the commands below to repeat the search. The [assembly guide](kuno-assembly.md#reproduce) describes the optional CPU models.

```sh
out=.lake/build/phase912
mkdir -p "$out"
python3 bench/schedules.py --phase912 > "$out/schedules.json"
python3 bench/optimize.py --control phase911 --scratch --seed 121200 --rounds 32 \
  --schedules "$out/schedules.json" --output "$out"
python3 bench/report.py "$out"
uv run --no-project --python 3.12 --with unicorn==2.1.4 --with pyelftools==0.32 \
  python bench/trace_plans.py "$out" --all-inputs
uv run --no-project --python 3.12 --with unicorn==2.1.4 --with pyelftools==0.32 \
  python bench/assembly.py --scratch --selection "$out/selection.json" --mca --output "$out/assembly"
cmp "$out/selected.o" "$out/assembly/replay/selected.o"
```

Unicorn checked [30,315 input calls](../bench/results/phase912-x64/vector-plans.csv.gz) and 932 probe calls across all 537 candidates. Rebuilding the [selection](../bench/results/phase912-m4/selection.json) from saved recipes reproduced the x86-64 object byte for byte. The [160 llvm-mca estimates](../bench/results/phase912-x64/models.csv) cover Skylake and Zen 3 with both memory alias assumptions. Native x86-64 timings and counters remain unmeasured.

## Phase 9.13 register allocation and scheduling

In the paired shuffle, computing two row indices needs a bound and a pair of wide products. The subsequent swaps need two temporary rows. The bound dies before the rows are loaded, so these values can share a register. The second multiply can also consume the low word of the first directly in RAX.

```lean
import Kuno.Schedule.Recipe
import Kuno.Lang.Tuned
open Kuno.Compiler Kuno.Schedule Kuno.Lang.Programs

def shufflePasses : Passes := {
  reorder := true, temps := true, foldInputs := true, stride := true, dest := true,
  inplace := true, flow := true, reuse := true, pressure := true, pipeline := true }

def shuffleScript : Script := [
  .registers 5, .allocate, .ranges, .buffer 0, .defaults shufflePasses shufflePasses,
  .color true, .trim]

#guard (Kuno.Schedule.run Tuned.mulShuffle shuffleScript).toOption.any (·.scratch.2.applied)
#check place_correct
#check Artifact.scratch_correct
```

| Phase | Schedule option | What it does |
|---|---|---|
| 9.13a | [`split`](../Kuno/Schedule/Color.lean) | Color the whole entry, then reconsider names inside each sequence. A value live on entry or exit retains its enclosing location. The loop header includes guard, continuation and back-edge demand. |
| 9.13b | [`coalesce`](../Kuno/Schedule/Color.lean) | Use one coloring for the entry. Both coloring modes favor pinned cells and allow a copy to reuse its source cell when the source dies. The [emitter](../Kuno/Compiler/Destination.lean) omits self-copies. |
| 9.13c | [`+pressure`](../Kuno/Compiler/Expr.lean) | Choose a directly usable input for addition or masking. If only one subtree needs RCX, evaluate it first. Either factor of a [wide multiply](../Kuno/Compiler/Operations.lean) can come from a resident register. |
| 9.13d | [`+pipeline`](../Kuno/Compiler/Select.lean) | Issue two independent slot reads before adding small offsets. Forward a low word between adjacent products when the next factor can be read without RAX and is independent of the overwritten low slot. |
| 9.13e | [`trim`](../Kuno/Schedule/Program.lean) | Recompute the registers needed after renaming. Preserve the two cells required by a buffer loan. Charge four instructions for each extra register and drop it if estimated transfers do not exceed that cost. |

Use `"scratch": true` in JSON for `coalesce` (`.color false`), `split` (`.color true`) and `trim`. Select one coloring mode. The two lowering modifiers also work with the full-frame contract. `Artifact.scratch` returns the effective plan and the checked target together. `Artifact.code` always uses the original allocation and scalar names.

The [simulation](../Kuno/Schedule/Dead.lean) relates each live source slot to its chosen target cell. It checks every write against the other values needed afterwards, including checkpoint fields. Definite initialization, distinct result slots and the workspace budget are rechecked. If validation fails, the Lean API keeps the original entry and reports `applied = false`. The [benchmark harness](../scripts/CompilerGate.lean) rejects such samples. The [schedule tests](../scripts/ScheduleGate.lean) include a deliberately conflicting assignment and a copy that disappears only after splitting.

### Phase 9.13f results

The [M4 run](../bench/results/phase913-m4/run.json) kept the 479 earlier recipes and added 170. After deduplication the pool grew from 537 to 596 candidates. Both pools trained on the same 32 rounds, with a preference for smaller code within 2% of the best score. The [paired comparison](../bench/results/phase913-m4/comparison.json) uses 32 held-out rounds. Each row is the geometric mean of per-workload median ratios. The summary weights all eleven entries equally.

| Entry | 9.12 time / 9.13 time | 9.13 time / Clang time | x86-64 bytes, old → new |
|---|---:|---:|---:|
| `gcc_pair` | 0.992× | 0.995× | 340 → 328 |
| `mul_pair` | 1.142× | 1.008× | 319 → 350 |
| `gcc_shuffle` | 1.018× | 1.879× | 893 → 808 |
| `mul_shuffle` | 1.162× | 1.499× | 965 → 835 |
| `weighted` | 1.042× | 1.216× | 263 → 239 |
| `inverse` | 0.999× | 1.137× | 167 → 165 |
| `spec_reuse` | 1.017× | 1.151× | 435 → 419 |
| **All 11 entries** | **1.032×** | **1.198×** | **4,606 → 4,368** |

Four entries kept their control choice. The [selected schedules](../bench/results/phase913-m4/selected-schedules.json) achieved 2.738× over baseline. With both searches restricted to the full-frame contract, the gain over 9.12 was 1.007×. The times compare the experimental ARM64 translation on an M4 with native ARM64 Clang `-O3`. The translation is outside the proof. Native x86-64 timing and hardware counters remain unmeasured.

**Which passes helped?** The fixed-schedule ablation takes the archived 9.12 choices, enables the scratch contract for every entry and changes only the indicated passes. Identical emitted bodies share one measurement. On `mul_shuffle`, `+pressure` alone measured 1.000× and `+pipeline` alone 1.000× after rounding. Together they measured **1.154×**. The first product can use the tape word as a register operand while the second consumes the low half in RAX. Adding coloring and trimming at this same register budget gave 1.159×. The selector chose a smaller five-register version.

On `gcc_shuffle`, the [31-row trace](../bench/results/phase913-x64/probe-plans.csv) shows 194 frame accesses with the fixed starting schedule, 89 after global coalescing and 59 after splitting. Across all entries, splitting versus global coalescing measured 0.999× and saved 26 bytes. Trimming alone changed no code on those eleven already economical allocations. The schedule gate separately checks removal of an unnecessary save. All passes together at fixed budgets measured 1.020× and saved 209 bytes.

| x86-64 probe | Instructions, 9.12 → 9.13 | Clang | Frame accesses, 9.12 → 9.13 | Clang |
|---|---:|---:|---:|---:|
| `mul_pair`, retry | 77 → 70 | 71 | 34 → 17 | 4 |
| `gcc_shuffle`, 31 rows | 1,103 → 938 | 697 | 194 → 59 | 3 |
| `mul_shuffle`, 31 rows | 791 → 697 | 668 | 65 → 17 | 3 |
| `weighted`, 256 labels | 159 → 154 | 100 | 25 → 23 | 5 |
| `spec_reuse`, recovery | 190 → 178 | 105 | 34 → 34 | 7 |

The [instruction report](../bench/results/phase913-x64/comparison.html) compares both implementations on the same inputs. On the 31-row multiply shuffle, Kuno still executes 94 conditional branches to Clang's 79. Both touch the array 120 times. The [CPU models](../bench/results/phase913-x64/models.csv) disagree on the effect of this schedule. With aliasing allowed, the Skylake estimate falls from 537 to 411 cycles while the Zen 3 estimate rises from 297 to 412.

### Reproduce Phase 9.13

Use `python3 bench/report.py bench/results/phase913-m4` for the paired results, full-frame comparison and ablation from the [109,120 saved timings](../bench/results/phase913-m4/rounds.csv.gz). After `./scripts/check.sh`, the following commands repeat the run.

```sh
out=.lake/build/phase913
mkdir -p "$out"
python3 bench/schedules.py --phase913 > "$out/schedules.json"
python3 bench/optimize.py --control phase912 --scratch --seed 131300 --rounds 32 \
  --schedules "$out/schedules.json" --output "$out"
python3 bench/report.py "$out"
```

Run the `trace_plans.py`, `assembly.py` and `cmp` commands from [Phase 9.12](#reproduce-phase-912) with that same `out`. Unicorn replay covered [34,497 input calls](../bench/results/phase913-x64/vector-plans.csv.gz) and [1,019 probes](../bench/results/phase913-x64/probe-plans.csv) across all 596 candidates. Replaying the [selection](../bench/results/phase913-m4/selection.json) reproduced the selected x86-64 object byte for byte.

## Phase 9.14 sampler optimizations

A forward shuffle at row `i` pairs two swaps when the number of remaining rows is even. The first swap chooses from `i + 1` rows, the second from `i + 2`. Checking only `i < n` would leave a bug when exactly one row remains. The following schedule uses parity to prove that both choices fit.

```lean
import Kuno.Schedule.Program
import Kuno.Lang.Tuned
open Kuno.Compiler Kuno.Schedule Kuno.Lang.Programs

def drawPasses : Passes := { safe := true, draw := true, pipeline := true }
def pairedShuffle : Script := [
  .analyze .paired, .defaults drawPasses drawPasses]

def boundsExit := ins (.mov (reg .rax) (lit (faultId .bounds)))
#guard (compile "shuffle" Tuned.mulShuffle).contains boundsExit
#guard (Kuno.Schedule.run Tuned.mulShuffle pairedShuffle).toOption.any fun a =>
  !(a.code "shuffle").contains boundsExit
#check Artifact.correct
```

| Phase | Mechanism | Proof obligation |
|---|---|---|
| 9.14a | [Word ranges](../Kuno/Compiler/Range.lean) | For any 64-bit word `u` and `0 < n`, the high word of `u * n` is below `n`. Splitting a rank below `(i+1)(i+2)` by `i+2` gives a quotient below `i+1` and a remainder below `i+2`. |
| 9.14b | [Bounds across retries](../Kuno/Compiler/Bounds.lean) | The first attempt establishes the bound. Each retry reestablishes it from unchanged inputs. A write to a dependency invalidates the fact. |
| 9.14c | [Arithmetic guards](../Kuno/Compiler/Operations.lean) | A nonzero low product implies a nonzero factor even if the multiplication wraps. Two factors below `2^32` prove the high word zero. Unrestricted pair inputs still need the overflow test. |
| 9.14d | [Draw fusion](../Kuno/Compiler/Draw.lean) | The multiplier must be independent of the slot overwritten by the read. A shared retry requires identical attempts including the checkpoint, a direct threshold operand and a free RDX. |
| 9.14e | [Paired loops](../Kuno/Compiler/Domain.lean) | The scalar prologue or an explicit test establishes parity. Two unit increments restore it. The loop analysis checks that invariant on the back edge. |

In `cached_bound`, the first draw and every retry now share one static multiply. The low word stays in RAX for the comparison. Every attempt still tests for tape exhaustion. A successful draw, a rejection and a request for more input consume exactly the same words as in the source. These passes preserve the result on each tape without a randomness assumption.

The [regression cases](../scripts/CompilerGate.lean) include a one-row tail, a zeroed divisor, mismatched checkpoints, a multiplier that aliases the read and a product with just one narrow operand. They also check that the inverse table retains its bounds check.

### Phase 9.14f results

The [M4 run](../bench/results/phase914-m4/run.json) kept all 596 earlier candidates byte for byte. Of 788 recipes, 139 were new and 55 added distinct programs, bringing the pool to 651. Each search chose a schedule for each entry on the first 32 rounds. The [comparison](../bench/results/phase914-m4/comparison.json) uses the other 32 rounds from the same run. Each entry has equal weight in the geometric mean.

| Entry | 9.13 time / 9.14 time | 9.14 time / Clang time | x86-64 bytes, old → new |
|---|---:|---:|---:|
| `gcc_bound` | 0.996× | 0.912× | 222 → 186 |
| `cached_bound` | 1.032× | 1.085× | 151 → 127 |
| `gcc_pair` | 1.013× | 1.039× | 328 → 272 |
| `mul_pair` | 1.002× | 1.004× | 350 → 317 |
| `gcc_shuffle` | 1.454× | 1.190× | 808 → 564 |
| `mul_shuffle` | 1.568× | 0.973× | 793 → 597 |
| `weighted` | 1.028× | 1.189× | 239 → 190 |
| `inverse` | 1.133× | 1.003× | 165 → 106 |
| `speculative` | 1.000× | 1.246× | 466 → 466 |
| `spec_cdf` | 1.000× | 1.124× | 385 → 385 |
| `spec_reuse` | 1.000× | 1.118× | 419 → 419 |
| **All 11 entries** | **1.097×** | **1.076×** | **4,326 → 3,629** |

Times compare the experimental ARM64 translation on an M4 with native ARM64 Clang `-O3` on prefilled tapes. The translation is outside the proof. Native x86-64 timing and hardware counters remain unmeasured.

**Where the gain came from.** The [selected schedules](../bench/results/phase914-m4/selected-schedules.json) measured 3.005× over baseline. Excluding the two shuffles, the gain over 9.13 was 1.022×. Restricting both searches to the full-frame contract gave 1.030× across all entries. The main table also admits schedules that leave private scalar cells unspecified on return.

The fixed-schedule comparison uses the [archived 9.13 allocations](../bench/results/phase913-m4/selection.json) with private scratch cells. Enabling `paired` on top of `samples` gave **1.263×** on `gcc_shuffle` and **1.548×** on `mul_shuffle`. Each improved at 31, 1,024 and 32,768 rows. Adding `+safe` gave another 1.147× on `gcc_shuffle`. Across all entries, adding `+draw` to those passes gave 1.021× and saved 210 bytes. On `mul_shuffle`, the archived control uses five registers while this run's control chose four. That difference accounts for the two starting instruction counts below.

| 31-row x86-64 probe | 9.13 control | Fixed allocation before → after `samples` → after `paired` | 9.14 selected | Clang |
|---|---:|---:|---:|---:|
| `gcc_shuffle` instructions | 938 | 938 → 938 → 803 | 758 | 697 |
| `mul_shuffle` instructions | 723 | 697 → 652 → 562 | 562 | 668 |

The [probe traces](../bench/results/phase914-x64/probe-plans.csv) show three bounds checks disappearing per pair on `mul_shuffle`, saving 135 instructions over 15 pairs. The [selected code and Clang](../bench/results/phase914-x64/comparison.html) both read 15 words and make 120 array accesses. Kuno executes 49 conditional jumps and Clang executes 79. The [LLVM models](../bench/results/phase914-x64/models.csv) illustrate why instruction counts alone cannot determine speed. With aliasing allowed, the Skylake estimate for Kuno moves from 411 to 396 cycles relative to the archived selection, while Zen 3 moves from 412 to 418.

### Reproduce Phase 9.14

Read the [118,528 timings](../bench/results/phase914-m4/rounds.csv.gz) with `python3 bench/report.py bench/results/phase914-m4`. Append `--ablation-entry mul_shuffle` to isolate one entry. After `./scripts/check.sh`, repeat the run with these commands. The [assembly guide](kuno-assembly.md#reproduce) covers LLVM tool selection.

```sh
out=.lake/build/phase914
mkdir -p "$out"
python3 bench/schedules.py --phase914 > "$out/schedules.json"
python3 bench/optimize.py --control phase913 --scratch --seed 141400 --rounds 32 \
  --schedules "$out/schedules.json" --output "$out"
python3 bench/report.py "$out"
uv run --no-project --python 3.12 --with unicorn==2.1.4 --with pyelftools==0.32 \
  python bench/trace_plans.py "$out" --all-inputs --shuffle-resumes
uv run --no-project --python 3.12 --with unicorn==2.1.4 --with pyelftools==0.32 \
  python bench/assembly.py --scratch --selection "$out/selection.json" --mca --output "$out/assembly"
cmp "$out/selected.o" "$out/assembly/replay/selected.o"
```

Unicorn checked [38,548 vector calls](../bench/results/phase914-x64/vector-plans.csv.gz) and [1,102 probes](../bench/results/phase914-x64/probe-plans.csv). An additional [short-tail check](../bench/trace_plans.py) covered 143,000 calls across 200 shuffle schedules, including 32,200 requests for more input. Both saved selections reproduced their x86-64 objects byte for byte.
