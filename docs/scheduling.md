# Verified schedules

A schedule is a program that chooses where to apply transformations. Kuno checks each step in Lean. An agent, a human or an ordinary search script can propose the steps. The compiled sampler has no dependency on that policy.

## From a sampler to one x86-64 procedure

A [recipe](../Kuno/Sampling/Compilation.lean) connects two scripts. The sampling script can change how much randomness the program uses. Lowering fixes the exhaustion policy and emits word operations. The machine script then preserves the optimized program's behavior on each tape.

```lean
import Kuno.Sampling
open Kuno.Lang Kuno.Sampling Kuno.Sampling.Examples

def kernel := pair64.compile {
  sampling := [.find "pair" (.draw dependent.slots.x), .fuse "pair" 5]
  fallback := some "Empty"
  machine := [.find "retry" "loop" 0, .edit "retry" .peel,
    .registers 3, .allocate, .analyze .sample] }

example (s : Store 64 (Lowering.frame dependent.shape (some "Empty")))
    (live : s.control = .running) : ∃ out, kernel.Correct s out :=
  kernel.correct s live

#eval (kernel.code "pair").length
```

The first script merges two draws. The second script peels the first scanner loop and chooses a register allocation. Each script has its own cursor names. `kernel.code` is the selected Kraken procedure. The [correctness theorem](proofs.md#the-selected-procedure) applies to that procedure under the compiler's calling and layout assumptions.

By default the machine restores the full exit frame. Set `scratch := true` only when the caller ignores private scalar cells on exit. This enables lifetime splitting, coalescing and trimming. [`bitKernel`](../Kuno/Sampling.lean) uses the scratch convention and retains a proved word bound through both schedules.

### Trying a recipe from JSON

After `lake build Kuno CompilerTests`, run the following from the repository root.

```sh
lake env lean --run tests/CompilerGate.lean --recipe pair <<'JSON'
{
  "sampling": [["find","pair","draw","x"], ["fuse","pair","5"]],
  "machine": [["find","retry","loop"], ["peel","retry"], ["registers","3"], ["allocate"], ["samples"]],
  "fallback": "Empty"
}
JSON
```

The [runner](../tests/CompilerGate.lean) accepts `pair`, `bits` or `collect`. It checks the proposed scripts, validates the instruction layout and replays the selected code against its lowered entry on 15 tapes. The JSON reply includes the symbol, assembly, slot count, workspace budget, scratch setting, finite-tape progress check and number of replay cases. The replay checks exact execution of the chosen implementation. The fresh-law proof justifies changing the sampling algorithm.

Use two arrays of string lists, `sampling` and `machine`. An empty array keeps the corresponding stage unchanged. Optional fields are `fallback` and `scratch`. Sampling selectors accept declared names or zero-based indices, for example `["find","save","store","xs"]`. Append an occurrence index to resolve ambiguity. The machine script uses the [word commands](#try-a-schedule) below. Both stages report zero-based step numbers.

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
| `.drop "p"` | Remove a positive constant draw whose answer is dead on every path. |
| `.delay "p"` | Move a constant draw past the next independent guard and keep it only on the paths that need it. |
| `.swap "p"` | Swap adjacent draws with distinct destinations. Neither bound may read the other destination. Both must be positive. |
| `.compress "p" k` | Divide a positive ticket count and the cutoffs of a following decision tree by the same factor. Reject any use of the original rank in a leaf or suffix. |
| `.shift "p"` | Replace division and remainder by a power of two with a mask and a shift. The remainder destination must be absent from the numerator. |
| `.group "loop"` | Group two iterations and check the guard again before the second visit. |
| `.batch "loop"` | Pack the first draw of two visits together. Cache the second answer across the first visit. |
| `.recycle "loop" k` | Cache a rank below `k`. On a second visit, use its remainder in complete blocks and refill on the tail. |

`Schedule.inspect` exposes the path and live outputs of every fragment. Replacing a pair consumes names inside it and updates paths in the surviving suffix. A loop edit preserves the header name and invalidates names in the duplicated body. Select a copy explicitly to edit it again.

Use `Schedule.checked` to see why a script failed. Draw edits require open requests at the sites they replace. Fusion protects arguments, bound inputs, destinations and live outputs, including reads on later iterations. It needs two dead local slots. The optional `scratch 2` reserves two anonymous slots in the fixed frame.

Kuno infers an interval for each bound. If `x` was drawn below 3, `x + 2` lies in 2–4. In four bits `x + 14` can wrap to zero and the check leaves an obligation. Masks and right shifts also narrow intervals. Fusion may use the first draw's range. Swapping needs positivity for every input store.

Intervals can miss correlations such as `(x + 1) - x`. Use `prepare` and `Session.finish` to prove the remaining goals, then pass the result to `Schedule.Plan.build` with the backend options. The [sampling tests](../tests/SamplingGate.lean) exercise all three cases. `Plan.Saves` records a separate lower bound on words saved for a chosen input domain.

### A cache that survives a buffer write

[`bitRun`](../Kuno/Sampling/Examples.lean) writes bits until the first zero or the end of the buffer. Each pass of `.batch` doubles the maximum number of visits served by one accepted ticket. The next visit sees the updated buffer and stop bit.

```lean
import Kuno.Sampling.Examples
open Kuno.Sampling.Examples

def four := bitRun.optimize [.find "loop" .loop, .batch "loop", .batch "loop"]

#guard (four.target.lower (some "Empty")).run 200 [] [0xd000000000000000] #[#[9,9,9,9,9]] ==
  some ⟨.done "Count" [3], #[#[1,1,0,9,9]], 1⟩
```

The four leading bits are `1101`. The zero ends the call before the last bit can be used. The [word bound](proofs.md#caching-across-visits) allows for a partial batch. Each pass needs a positive constant first bound whose square fits, plus one private local that the body cannot read before assignment or write on any path.

For a four-cell buffer the [Kraken test](../tests/CompilerGate.lean) enumerates all 16 equally likely four-bit strings. It places each string into the leading bits of separate tapes according to each schedule. All three variants agree on the count and buffer for each string.

| Schedule | Total 64-bit words read | Mean per call |
|---|---:|---:|
| Original | 30 | 1.875 |
| One batch pass | 20 | 1.250 |
| Two batch passes | 16 | 1.000 |

These counts measure randomness consumption. They give no timing information.

For a first bound of three, `.recycle "loop" 5` draws below 15. The quotient gives the first answer. A private slot holds the remainder until the next guard. If it passes, ranks 0–2 supply a second answer and ranks 3–4 trigger a new draw below three. This version needs a second dead local for division. The [tests](../tests/SamplingGate.lean) cover early return, rejection, exhaustion and the preserved buffer prefix.

### Defining a rule

Use `Schedule.Rule.ofProof` to register a theorem about a particular pair of source and replacement fragments. Kuno checks the word width, the matched syntax and whether the theorem preserves every slot the continuation needs. The host can pass named rules to `Recipe.ofJson`. A script selects one with `["apply","cursor","ruleName"]`. Unknown or ambiguous names fail. See [`packExact`](../tests/ScheduleGate.lean).

Pass a [`Schedule.Rule`](../Kuno/Sampling/Schedule.lean) to `.applyRule "p" rule`. Choose a single node, an adjacent pair or a loop. The matcher receives the fragment and the slots needed after it. It can reject the request, return an `Edit.proved`, or return an edit with explicit mathematical goals. The proof must preserve the demanded outputs from agreement on the source inputs. The scheduler lifts it through the surrounding code, updates names and rechecks the generated program. The [`discardFirst` test](../tests/SamplingGate.lean) implements a shrinking rule entirely outside the scheduler.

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
