# Verified schedules

A schedule is a program that chooses where to apply transformations. Kuno checks each step in Lean. An agent, a human or an ordinary search script can propose the steps. The compiled sampler has no dependency on that policy.

## Scheduling a sampler

The [source scheduler](../Kuno/Sampling/Schedule.lean) works on bounded draws before lowering. Write the sampler once. Here the second bound depends on the first answer.

```lean
import Kuno.Sampling.Notation
import Kuno.Sampling.Schedule
open Kuno.Sampling

kuno sampler pair given 4 returns Pair(Word, Word) scratch 2 where
  var x y
  x ← uniform(3)
  y ← uniform(x + 1)
  return Pair(x, y)

def plan := pair.optimize [.find "first" (.draw pair.slots.x), .fuse "first" 5]

example : (Contract.closed (fun _ => True)).Equivalent pair plan.target :=
  plan.correct

#eval (plan.target.lower (some "Empty")).run 64 [] [1]
```

Fusion draws below 15, decodes the first answer and [recycles the remainder](language.md#fusing-draws-when-the-second-bound-changes). For four-bit words the [cost certificate](../Kuno/Sampling/Examples.lean) proves a reduction from 94/45 to 287/225 expected words. The public law retains control and the entire buffer state under independent refill. A fixed tape can distinguish the programs. The word scheduler below preserves the chosen implementation on each tape.

| Command | Effect |
|---|---|
| `.find "p" (.draw x)` | Name a unique draw. Supply `(some 1)` as the last argument to choose the second match. Assignment, store, branch, loop and return selectors are also available. |
| `.fuse "p" k` | Fuse two adjacent bounded draws. The first bound is constant and its product with the positive factor must fit. |
| `.pack "p"` | Pack adjacent constant bounds into one draw and decode into two distinct destinations. |
| `.group "loop"` | Group two iterations and check the guard again before the second visit. |

`Schedule.inspect` exposes the path and live outputs of every fragment. A name tracks its occurrence across edits to surrounding code. Replacing a pair consumes names for both draws. Grouping invalidates names in the duplicated body. Select a copy explicitly to edit it again.

Use `Schedule.checked` to see why a script failed. Both draw edits reject explicit checkpoints. Fusion protects arguments, bound inputs, destinations and live outputs, including reads on later iterations. It needs two dead local slots. The optional `scratch 2` reserves two anonymous slots in the fixed frame.

For a bound other than a positive literal or `x + 1`, use `pair.prepare` with the script and prove the remaining positivity goals with `Session.finish`. The [offset example](../tests/SamplingGate.lean) handles `x + 2`. A plan proves correctness independently of cost. `Plan.Saves` records a separate lower bound on words saved for a chosen input domain.

## Try a schedule

The [weighted selector](rewrites.md#weighted-sampling-with-a-common-factor) checks a proposed range reduction and table size, then applies the supplied word schedule to the inverse lookup.

Build with `./scripts/check.sh`. Inspect the weighted sampler with `python3 bench/performance/schedules.py --inspect weighted`. Each row gives the subtree path, pattern occurrence numbers, scalar reads and writes, live inputs and outputs, suggested registers, buffer accesses, tape use and possible exits. The binary search also exposes the roles `lo`, `hi`, `mid` and `pivot`.

```lean
import Kuno.Schedule
import Kuno.Samplers.Programs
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

The schedule finds the first matching search, keeps two scalar values in registers until exit, peels a guarded iteration and changes branch lowering for the residual loop. The same schedule applies at a different location in a different entry. The [example policy library](../bench/performance/schedules.py) generates 39 alternatives by default. Pass `--expanded` to include 48 further recipes guided by inspection. `--phase98` includes those and 80 more allocation and bounds policies. Its output is a JSON array, so other tools can generate schedules without editing Kuno.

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

Save the example as `.lake/build/example.json`. Use `python3 bench/performance/optimize.py --list --schedules .lake/build/example.json --only weighted` to check it. Kuno replays the generated code against the original entry on the gate's vectors before accepting it for measurement. The `sched_` prefix distinguishes these candidates from [fixed plans](evaluation/plans.md).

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

The [instruction selection modifiers](../Kuno/Compiler/Emit.lean) are `+dest`, `+inplace`, `+flow` and `+reuse`. The register scheduling modifiers are `+pressure` and `+pipeline`. Use `+safe` to remove arithmetic checks with a proof and `+draw` to fuse a tape read with a product. These modifiers work with both `lower` and `defaults`.

Paths are inspection results. Use the named cursors for edits. Unknown names, missing matches, dependency conflicts, excess register requests and invalid final entries produce errors. For example, swapping `x = 1` with `y = x` fails because the second statement reads the slot written by the first. [Regression tests](../tests/ScheduleGate.lean) include these failures and check that named cursors follow moved code.

## Proof boundaries

- [Local rules](../Kuno/Schedule/Transforms.lean) prove equivalence of complete source executions in both directions. This includes faults, checkpoint payloads, array writes, private slots and the unread tape.
- [Edit composition](../Kuno/Schedule/Transforms.lean) lifts the proof through the surrounding syntax. Inspection helps choose a target. Every proof checks the actual subtree, so a mistaken heuristic cannot authorize an unsound transformation.
- [Finalization](../Kuno/Schedule.lean) checks the source language's initialization and exit conditions and the original frame capacity. `Artifact.correct` composes the result with the [Kraken compiler theorem](compiler.md). It retains the original input assumptions, including a terminating source execution and a well-formed target layout.
- [Loop motion](../Kuno/Schedule/Transforms.lean) preserves zero-iteration behavior and checkpoint fields. The [allocation proof](../Kuno/Compiler/Registers.lean) covers both write-through and write-back. Every exit restores the callee-saved registers. The default also restores every scalar. [Scratch mode](compiler.md#calling-from-a-system-v-x86-64-client) requires an explicit choice by the caller.
- The [bounds analysis](../Kuno/Compiler/Bounds.lean) invalidates facts about overwritten slots. The proof uses [dependencies](../Kuno/Lang/Execution.lean) to justify preserving other facts. Only facts reestablished at the back edge can be assumed on subsequent iterations. [Instruction selection](../Kuno/Compiler/Instructions.lean) also checks the facts used by a grouped index assignment and load.

## Changing the randomness contract

[A sampling rule](../Kuno/Schedule.lean) fixes the caller's observation and input conditions. `Rule.equivalent` lifts a rule that preserves visible refill requests to an [observation contract for adaptive clients](contracts.md). `Rule.follow` chains compatible rules. `Rule.schedule` permits any exact schedule after a probabilistic change. `Rule.compiled` transfers the projected law to the answers implemented under Kraken, given a total target-tape specification.

[`Rule.ofProof`](logic.md) turns a pRelOL proof into a finite-buffer rule. For example, [`modMultiply`](../Kuno/Samplers/Integers.lean) replaces modulo rejection with multiply-high rejection when the bound is positive and the caller supplies the correct threshold. The complete result laws agree at every capacity even though a fixed tape can distinguish the entries.

[`rankDivision`](../Kuno/Samplers/Integers.lean) removes the division from a product-bound pair sampler under the existing positive, fitting bounds condition. Its observation includes the full result and cursor.

[Word packing](../Kuno/Samplers/Packing.lean) illustrates a weaker observation. The source returns the low halves of two independent uniform words. The replacement returns the low and high halves of one word. Transposing the four 32-bit halves is an involution on two-word inputs. The pRelOL bijection rule preserves their joint weight, giving the same output law at every input length of at least two words. One word suffices for the replacement but leaves the source requesting a refill. On a longer tape the cursors still differ.

```lean
import Kuno.Samplers.Packing
open Kuno.Schedule

#eval (Pack.select 2 false [.pin 0]).map (·.artifact.plan)
#eval (Pack.select 1 false []).map (·.artifact.plan)
#eval (Pack.select 2 true []).map (·.artifact.plan)
#check Pack.compiled
```

The last two requests fail. The caller must enforce the capacity and visibility assumptions. This rule is available through Lean. The JSON tuner only compares exact schedules for the same entry.

## Replay selected schedules

```sh
python3 bench/performance/schedules.py > .lake/build/schedules.json
python3 bench/performance/optimize.py --schedules .lake/build/schedules.json \
  --rounds 32 --output .lake/build/scheduled
python3 bench/performance/optimize.py --apply .lake/build/scheduled/selection.json \
  --output .lake/build/restored
cmp .lake/build/scheduled/selected.o .lake/build/restored/selected.o
```

Keep `selected-schedules.json` next to `selection.json` if a scheduled candidate wins. Replay checks those steps in Lean and emits the same function order without rerunning timing. To score a subset use `--only` and `--workloads`. The [Linux workflow](../.github/workflows/kuno-schedules.yml) is manually triggered and requires x86-64 Linux for timing via `--native-x64`.

The [schedule evaluation](evaluation/schedules.md) covers the compiler comparisons, pass selections and object sizes. The [transfer study](evaluation/transfer.md) applies the policies to ten more workloads.
