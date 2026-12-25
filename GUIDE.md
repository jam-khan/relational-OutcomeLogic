# Kuno guide

Use the [README](README.md) for setup and a complete first sampler. This guide follows a draw from its probability law to the machine interface, then explains how to check a claim against the proofs and measurements.

[Source map](#source-map) · [Writing a sampler](#writing-a-sampler) · [Proofs and costs](#proofs-and-costs) · [Scheduling](#scheduling) · [Machine contract](#machine-contract) · [Checking a change](#checking-a-change) · [Application results](#application-results) · [Sampler inventory](#sampler-inventory) · [Reproducing experiments](#reproducing-experiments) · [Theorem index](#theorem-index)

## Source map

Import `Kuno.Sampling` to write, optimize and compile a sampler. Import `Kuno.Samplers` for the existing word programs or `Kuno` for the whole development. File names describe the code they contain. For example, importing `Kuno.Word.Syntax` brings the `Kuno.Lang` namespace into the environment.

| Directory or module | Start here | What to look for |
|---|---|---|
| [Core](Kuno/Core) | [Weights](Kuno/Core/Weights.lean), [Calculus](Kuno/Core/Calculus.lean) | Weighted computations, couplings, iteration, probability and retry lemmas in `RelOL`. |
| [Word](Kuno/Word) | [Syntax](Kuno/Word/Syntax.lean), [Execution](Kuno/Word/Execution.lean), [Distributions](Kuno/Word/Distributions.lean) | The executable language over fixed-width words, buffers and a finite random tape. Contracts, logic and arithmetic facts live here too. |
| [Sampling](Kuno/Sampling) | [Syntax](Kuno/Sampling/Syntax.lean), [Notation](Kuno/Sampling/Notation.lean), [Semantics](Kuno/Sampling/Semantics.lean), [Lowering](Kuno/Sampling/Lowering.lean) | Named declarations, independent bounded draws and their implementation as word operations. |
| [Sampling/Logic](Kuno/Sampling/Logic) | [Refinement](Kuno/Sampling/Logic/Refinement.lean), [Context](Kuno/Sampling/Logic/Context.lean), [Loops](Kuno/Sampling/Logic/Loops.lean), [Cost](Kuno/Sampling/Logic/Cost.lean) | How to replace part of a sampler while preserving private state, termination mass and any proved cost bound. |
| [Sampling/Rules](Kuno/Sampling/Rules) | [Draws](Kuno/Sampling/Rules/Draws.lean), [Fusion](Kuno/Sampling/Rules/Fusion.lean), [Caching](Kuno/Sampling/Rules/Caching.lean), [Rewrites](Kuno/Sampling/Rules/Rewrites.lean) | Derived probability identities and their program transformations. |
| [Scheduling](Kuno/Scheduling) | [Sampler](Kuno/Scheduling/Sampler.lean), [Word](Kuno/Scheduling/Word.lean), [Recipe](Kuno/Scheduling/Recipe.lean) | Two checked scripts connected by lowering. `Transforms` and `Liveness` support machine scheduling. |
| [Compiler](Kuno/Compiler) | [Emit](Kuno/Compiler/Emit.lean), [Correctness](Kuno/Compiler/Correctness.lean) | Selection, register use, bounds, machine invariants and the proof about Kraken procedures. |
| [Examples](Kuno/Examples) | [Draws](Kuno/Examples/Draws.lean), [DependentPairs](Kuno/Examples/DependentPairs.lean), [Loops](Kuno/Examples/Loops.lean), [Compilation](Kuno/Examples/Compilation.lean) | Worked examples, including counterexamples and end-to-end proofs. |
| [Samplers](Kuno/Samplers) | [Programs](Kuno/Samplers/Programs.lean), [Subsets](Kuno/Samplers/Subsets), [Weighted](Kuno/Samplers/Weighted) | Executable algorithms and their particular laws. See the [inventory](#sampler-inventory) for proof coverage. |
| [Applications](Kuno/Applications) | [Database](Kuno/Applications/Database.lean), [Graph](Kuno/Applications/Graph.lean), [Distributed](Kuno/Applications/Distributed.lean), [Tokens](Kuno/Applications/Tokens.lean) | Application observations and assumptions on the surrounding host code. |
| [X64](Kuno/X64) | [Kernels](Kuno/X64/Kernels.lean), [Contracts](Kuno/X64/Contracts.lean) | Independent handwritten Kraken kernels with their own proofs. |
| [Tests](tests) and [scripts](scripts) | [Check script](scripts/check.sh), [compiler checks](tests/CompilerGate.lean) | Lean audits, execution, assembly, replay and documentation checks. |
| [Bench](bench) and [clients](clients) | [Performance](bench/performance), [proof comparisons](bench/proofs), [archives](bench/results) | Host integrations, search policies, measurements, provenance and reproducible summaries. |

The word compiler can be built from syntax and execution alone. Lowering and the sampling scheduler share proof interfaces. Neither needs the worked examples. [Recipe](Kuno/Scheduling/Recipe.lean) brings both schedules together. [The import check](scripts/check-structure.py) enforces these boundaries and checks that `Kuno.lean` reaches every library module.

## Writing a sampler

A declaration generates a shape, names for the fields and an executable program. The shape fixes the argument count, slots, buffers, result tags and request tags. The static check tracks initialization through branches and loops. Read a declaration in order, including the checkpoint a caller receives when input runs out.

| Form | Meaning |
|---|---|
| `given 64` | Choose a positive, literal word width. Numeric literals must fit. Arithmetic is modular and comparisons are unsigned. |
| `(a b : Word)`, `var x y` | Arguments occupy the first slots in declaration order. Locals follow and require assignment on every path that reaches a read. |
| `(xs : ROBuffer)`, `(ys : RWBuffer)` | Buffers have their own numbering. Both support `len(xs)` and `x ← xs[i]`. Only writable buffers accept `ys[i] := x`. |
| `x ← uniform(n)`, `x ← word` | Draw below a positive word bound or request a full word. A literal bound must lie strictly between zero and $2^w$. Positivity of computed bounds remains a proof obligation. |
| `or need Save(x)` | Check the tag and its fields in the incoming frame. Omission leaves the refill policy unspecified. |
| `x := a + b` | Assign a word. Expressions also support subtraction, `&&&` and `>>>` with a literal shift below the word width. |
| `x := ctz(a)`, `(x,y) := mulWide(a,b)`, `(x,y) := divRem(a,b)` | Count trailing zeros, compute high and low halves, or compute quotient and remainder. Paired outputs must be distinct. |
| `if p then … else …`, `while p do …` | Indent each block. The else arm is optional. Tests use `=`, `!=`, `<`, `≤`, `>`, `≥`, `!` and `&&`. |
| `return Invalid()` | Finish with a declared result, including from inside a loop. Every path that reaches the end must return. |

A positive draw below `n` gives each value from 0 through `n − 1` mass `1/n`. A computed zero bound faults before reading. Returns, requests and faults prevent later statements from changing state. A fresh draw increments a logical counter once. Its implementation can read several physical words. Loops take the increasing limit of finite unfoldings. Divergence loses mass and every fault remains an outcome.

[Lowering](Kuno/Sampling/Lowering.lean) replaces a bounded draw with a multiply-high rejection scan. For a word space of size `M = 2^w`, the low half of the product must reach `M mod n` before the high half can be returned. An explicit request records the checkpoint on exhaustion. Supply a fallback tag for remaining open draws. A checkpoint describes the data a caller receives. Resuming an actual caller requires its own proof or test.

### Choose the experiment first

The [word contracts](Kuno/Word/Contracts.lean) specify allowed starts, the supply and the exit fields visible to the caller.

| Supply | One call |
|---|---|
| `.replay xs` | Execute this exact tape. A terminating call gives a point mass. |
| `.finite k` | Average over exactly `k` independent uniform words, keeping exhaustion requests. |
| `.fresh` | Supply an independent word on every live read. |

`Result.closed` hides only the cursor. It keeps the entire control value, checkpoint payload and buffer contents. A different observation needs a justification from the caller. Projecting a law preserves its mass. The semantics never conditions away failures.

For example, [packing two half-words](Kuno/Samplers/Packing.lean) returns the low halves of two 64-bit words or both halves of one word. The input experiment determines which replacement is legal.

| Input | Original | Packed | Same law with the cursor hidden? |
|---|---|---|---|
| Empty tape | `Need(Restart)`, cursor 0 | Same | Yes, neither produces a sample |
| One uniform word | `Need(Restart)`, cursor 1 | Returns a pair, cursor 1 | **No**, exhaustion is visible |
| At least two independent uniform words | Returns a pair, cursor 2 | Returns a pair, cursor 1 | Yes |
| Fresh independent draws | Returns a pair, cursor 2 | Returns a pair, cursor 1 | Yes |
| Replay the specific tape `[0, 1]` | Returns `(0, 1)` | Returns `(0, 0)` | **No**, the samples differ |

`Pack.finite_closed_iff` classifies all capacities. `Pack.word_saving` establishes a saving of one word under the productive contract. `Pack.full_ne` and `Pack.replay_ne` demonstrate why the observation and input restrictions matter.

## Proofs and costs

### A dependent pair

The [README example](README.md#try-a-dependent-draw) returns `x` uniform below 3 and `y` uniform below `x + 1` given `x`. The six possible pairs have three different probabilities. Drawing uniformly among the six pairs would bias `x`.

1. Draw a uniform rank below `3k`. Divide it by `k` to obtain `x` and a remainder `r`. Conditional on the revealed `x`, the remainder is still uniform below `k`.
2. Set `m = x + 1`. When `r < k − k mod m`, take `r mod m`. Each answer has exactly the same number of preimages in these complete blocks.
3. On the remaining tail, draw afresh below `m`. Taking a remainder across the whole range can bias the result. For instance, with `k = 5` and `m = 2`, three ranks are even and only two are odd.

[Draws](Kuno/Sampling/Rules/Draws.lean) proves the probability identity. [Fusion](Kuno/Sampling/Rules/Fusion.lean) handles the word arithmetic, two private slots and the updates to the live store. [DependentPairs](Kuno/Examples/DependentPairs.lean) specializes the proof to the program. [Compilation](Kuno/Examples/Compilation.lean) connects it to a specific selected procedure.

### Expected word counts

A positive bound costs `W(n) = M / (M − M mod n)` words in expectation. Fusion pays `W(3k)` and, conditional on the second bound `m`, an additional `(k mod m) W(m) / k`. At four bits the three implementations below have the same joint law under independent refill.

| Implementation | Mean physical words | Still pending after two words | Proof covers |
|---|---:|---:|---|
| Two draws | 94/45 ≈ 2.08889 | 21/256 | Lowered entry |
| Factor-five fusion | 287/225 ≈ 1.27556 | 6/256 | Lowered entry |
| Four-phase decoder | 1723/1365 ≈ 1.26227 | 3/256 | Transition function and loop kernel |

Factor five saves exactly `61/75` of a four-bit word. The decoder achieves a smaller tail at each depth by committing as many prefixes as the answer masses allow. Its optimality statement assumes deterministic decoding with independent four-bit words and no initial private entropy. At 64 bits, factor six fits and has no tail for any of the three second bounds. `six_compiled` proves a mean of `2^64 / (2^64 − 16)` words. Measuring elapsed time requires a separate experiment.

`Program.words` charges each reached command, including a prefix of a divergent run. A loop that draws forever can have infinite cost and no exit. `Program.lower_words` identifies charges with the expected physical cursor under mass one. `Contract.Equivalent.improves` also asks for finite reference cost. A `Plan` carries the law. `Plan.Saves` adds a bound for specified starting states.

### Choosing a proof rule

| What the proof knows | Interface |
|---|---|
| A relation between two concrete states | `Relates` is the point-mass case of `Refines`. It works when no private probability distribution is needed. |
| The implementation state given the reference state | `Boundary.reconstruct` fixes the reference transition. Show how it recreates the private distribution. |
| Both sides keep private state | Give a `Boundary` indexed by public history. Each index supplies two probability laws of mass one. `Refines` uses one shared transition, which can lose mass through divergence. |
| A conditional law changes after an observation | Split positive-mass cases with `Refines.ofCases`. Use `Refines.change` to change the representation at the next boundary. |
| A replacement occurs inside a larger program | Preserve the guard and the slots read by the continuation. [Context](Kuno/Sampling/Logic/Context.lean) and [Loops](Kuno/Sampling/Logic/Loops.lean) compose the proof. |
| The implementation takes private retry steps | Account for unresolved probability as well as successful exits. See the [retry and caching examples](Kuno/Examples/Loops.lean). |

A good invariant describes what remains random **given the observations so far**. For two successive bits, copying the first bit gives two individually uniform replies but makes `(0,1)` impossible. [The reservoir study](bench/proofs/ProofStudy/Reservoir.lean) checks that counterexample and proves reconstruction for adaptive requests. A proof of one marginal per call misses the bug.

[Word logic](Kuno/Word/Logic.lean) offers pRelOL rules for programs that already expose reads and checkpoints. Use `Align.update` for deterministic code, `Align.draw` or `Align.fuse` for coupled reads, and `Align.retry` to restore an invariant after rejection. `Claim.of_align` closes a claim with an input coupling. A direct semantic proof can reach the same scheduling interface through `Rule.ofEquivalent`. The [relative completeness theorem](Kuno/Word/Completeness.lean) allows unrestricted semantic assertions. It gives no procedure for discovering invariants, couplings or speedups. [The derivation check](tests/DerivationGate.lean) keeps selected concrete proofs independent of completeness.

## Scheduling

### Sampling commands

The [sampler scheduler](Kuno/Scheduling/Sampler.lean) works on the bounded-draw syntax. `Schedule.inspect` shows paths and live output slots. Names refer to occurrences in the current program. A pair replacement consumes cursors inside that pair and updates later paths. A loop edit keeps its header name and invalidates names in the duplicated body.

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

Use `Schedule.checked` to diagnose failures. Rewrites of draws require open exhaustion policies at the affected sites. Fusion needs two dead slots and protects live outputs, arguments, bound inputs and later loop reads. Interval analysis can certify `x + 1` after drawing `x` below three. At four bits, `x + 14` might wrap to zero. For an expression whose positivity needs a separate argument, use `prepare` and `Session.finish`, then compile the completed plan. [Sampling tests](tests/SamplingGate.lean) cover both success and outstanding obligations.

A custom `Schedule.Rule.ofProof` supplies the theorem for a pair of fragments. `Recipe.ofJson` accepts a registry of named rules. A script can request `["apply","cursor","ruleName"]`. The checker requires the right width, the matched fragment and preservation of every required live slot. See `packExact` in the [schedule tests](tests/ScheduleGate.lean).

### A loop with early exit

This sampler writes bits until it sees zero or reaches the end of the buffer. Two passes of `.batch` can supply four visits from one word. Each visit still tests the next guard. In the example the leading bits are `1101`, so execution writes only the first three and leaves the rest of the array intact.

```lean
import Kuno.Examples.Loops
open Kuno.Sampling.Examples

def four := bitRun.optimize [.find "loop" .loop, .batch "loop", .batch "loop"]

#guard (four.target.lower (some "Empty")).run 200 [] [0xd000000000000000] #[#[9,9,9,9,9]] ==
  some ⟨.done "Count" [3], #[#[1,1,0,9,9]], 1⟩
```

For a four-cell buffer, the [compiler check](tests/CompilerGate.lean) places all 16 possible strings into tapes according to each schedule and compares the count and final buffer. The original consumes 30 words across those calls, one pass consumes 20 and two passes consume 16. `bitKernel_correct` proves the general expected bound `4 × optimized ≤ original + 3` with a scratch frame, including partial final batches.

### From a plan to code

`Program.compile` accepts a single recipe. `Schedule.Plan.compile` reuses an existing sampling plan and its proof. Either way, lowering fixes the fallback before machine scheduling. Sampling cursors and machine cursors have separate names. The following compiles the factor-five plan and peels the first retry loop.

```lean
import Kuno.Examples.Compilation
open Kuno.Lang Kuno.Sampling Kuno.Sampling.Examples

def selectedPair := five.compile {
  fallback := some "Empty"
  machine := [.find "retry" "loop" 0, .edit "retry" .peel,
    .registers 3, .allocate, .analyze .sample] }

example (s : Store 64 (Lowering.frame dependent.shape (some "Empty")))
    (live : s.control = .running) : ∃ out, selectedPair.Correct s out :=
  selectedPair.correct s live

#eval (selectedPair.code "pair").length
```

To try the same choice from a script, run `lake build Kuno CompilerTests` first and then use the [recipe runner](tests/CompilerGate.lean).

```sh
lake env lean --run tests/CompilerGate.lean --recipe pair <<'JSON'
{
  "sampling": [["find","pair","draw","x"], ["fuse","pair","5"]],
  "machine": [["find","retry","loop"], ["peel","retry"], ["registers","3"], ["allocate"], ["samples"]],
  "fallback": "Empty"
}
JSON
```

The runner accepts `pair`, `bits` and `collect`. It validates the instruction layout and replays the selected procedure against the lowered entry on 15 tapes. The reply includes the symbol, assembly, workspace budget, scratch setting, progress check and case count. Numbers in the command lists are strings. Slot names and zero-based indices are accepted. Name an occurrence explicitly when there is more than one match. Errors identify the stage and zero-based step.

### Word commands

The [word scheduler](Kuno/Scheduling/Word.lean) preserves the selected algorithm on every tape under the chosen exit convention. Use `python3 bench/performance/schedules.py --inspect weighted` to list paths, roles, effects and available edits.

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

`+temps` keeps a temporary in RCX when safe. `+fold` uses memory operands and `+stride` enables direct induction updates and scaled indexing. The additional [code generation options](Kuno/Compiler/Emit.lean) include `+dest`, `+inplace`, `+flow`, `+reuse`, `+pressure`, `+pipeline`, `+safe` and `+draw`. A script can request a strategy. Whether a particular check or store can be removed still depends on the proof obligations at that instruction.

## Machine contract

[Artifact.Correct](Kuno/Scheduling/Recipe.lean) connects three statements through **one function from finite tapes to replies**.

1. On every finite tape the lowered implementation executes and the selected Kraken procedure gives the same decoded reply under the machine preconditions. Exhaustion, committed writes and the cursor are visible.
2. With independent refill the completed replies match the original sampling law on control and all buffers. A finite tape describes the replacement's checkpoint behavior. The original algorithm may have needed a different number of words.
3. When the source has mass one, the expected cursor of completed replies equals the target's `Program.words`. `Correct.saves` transfers an optional saving certificate. `correctWithCost` checks that the cost theorem applies to the generated body.

`Artifact.correct` checks progress on finite tapes by requiring continuing loop visits to consume input. Supply a separate totality proof to `correctOfTotal` when that criterion is too restrictive. The general [compiler correctness theorem](Kuno/Compiler/Correctness.lean) starts from a terminating source execution.

### System V x86-64

A generated leaf function receives the frame pointer in RDI, tape pointer in RSI and word count in RDX. It returns status in RAX and cursor in RDX. The caller owns the memory. The callee preserves RBX, RBP and R12–R15. RSP advances by eight on return and the direction flag stays clear.

Allocate `frameWords f` writable words. For `S` scalar slots and `B` buffers the layout is as follows.

| Word index | Contents |
|---|---|
| `0 .. S-1` | Arguments and local slots |
| `S + a` | Length of array `a` in words |
| `S + B + a` | Pointer to the first word of array `a` |
| `S + 2*B + 2*i` | Result or checkpoint field `i` |
| `S + 2*B + 2*i + 1` | Scratch for nested expressions |

Initialize arguments in declaration order and zero the remaining scalar slots to match `Lang.start`. All output and work cells must be mapped. On a full-frame exit the scalar slots reflect the final source values. With `scratch := true` those cells are private on **every** exit. Reinitialize them before another call and take restart data from the checkpoint fields. Both conventions retain control, result fields, cursor, buffer effects and unread tape.

Status 0 denotes fall-through. Faults 1–4 denote division by zero, a zero trailing-count input, a bounds violation and a read-only store. Result tags begin at 5 in declaration order, followed by request tags. Decode only fields belonging to the returned tag. For `kuno_gen_mul` at bound 10 and threshold 6, tape `[0, UINT64_MAX]` consumes two words and returns status 5 with sample 9 in frame word 4. Status 6 requests a restart.

### Assumptions

- `Image` requires a running state, cursor zero, matching initial values, readable mapped cells, distinct live byte ranges, representable lengths, a valid return cell, entry alignment and a clear direction flag. Reserve the output and scratch pairs required by `budget`.
- `TagsFit` allows at most `2^64 − 5` total result and request tags. Kraken's `WellFormedLayout` requires unique labels, positive instruction sizes and a total size below `2^64`. Printed symbols and displacements must be encodable.
- The verified target is [Kraken](https://github.com/AeneasVerif/kraken) instruction semantics. The assembler printer, encoding, linker, hardware, experimental ARM64 translation and external random source sit outside the Lean theorem. Each application also has host obligations.
- Replaying assembly or testing a linked object can reveal integration errors. Distributional claims still need a source theorem and an input model.

## Checking a change

Run commands at repository root. The full command is `./scripts/check.sh`. On a memory-constrained machine use `LEAN_NUM_THREADS=2 ./scripts/check.sh`. For a shorter iteration choose the checks closest to the edit.

```sh
lake build Kuno CompilerTests
python3 scripts/check-structure.py
lake env lean tests/AxiomGate.lean
lake env lean tests/DerivationGate.lean
lake env lean -DwarningAsError=true tests/SamplingGate.lean
lake env lean --run tests/ScheduleGate.lean
lake env lean --run tests/LanguageGate.lean
lake env lean --run tests/CompilerGate.lean
lake env lean tests/DocGate.lean
python3 scripts/check-docs.py
```

The [axiom audit](tests/AxiomGate.lean) permits propositional extensionality, classical choice and quotient soundness. The [derivation audit](tests/DerivationGate.lean) checks selected proof dependencies. The [documentation check](tests/DocGate.lean) resolves the declarations below to their actual modules. The [snippet check](scripts/check-docs.py) compiles each Lean block independently with warnings treated as errors.

The full suite also runs both proof studies, checks Kraken execution and tests error paths. Clang enables cross-assembly and the epoch client check. Clang and `objdump` enable the supported host checks on Linux x86-64, Linux AArch64 and macOS arm64. Those include C comparisons and byte-for-byte recipe replay. Smoke-test timings do not establish performance.

## Application results

**Read the last two columns alongside stock speedups.** The stock comparison measures a change to the application, including its algorithm and host work. The matched C++ control keeps the new strategy and replaces the generated sampling component. That is the closest comparison here for the implementation cost of using Kuno. The timing boundary can include much more than the verified routine.

The [audit](bench/performance/audit.py) recomputes each column independently from archived Apple M4 observations. Ratios are median per-workload times divided in the order shown. Values above one favor the denominator. Cases carry equal weight within a row. A strict win may be smaller than timing noise. These are historical CPU measurements using an experimental ARM64 translation.

| Workload | Cases | Stock / Kuno | Stock / C++ | C++ / Kuno | Kuno faster than C++ |
|---|---:|---:|---:|---:|---:|
| DuckDB, k = 10 | 12 | 0.9528× | 0.9529× | 1.0064× | 8/12 |
| DuckDB, k ≥ 100 | 57 | 1.0326× | 1.0366× | 0.9952× | 16/57 |
| PyG, real graphs | 12 | 27.9504× | 34.0457× | 0.9214× | 1/12 |
| PyG, loss and backward | 2 | 2.4979× | 2.5224× | 0.9903× | 1/2 |
| PyG, ten epochs | 2 | 2.5180× | 2.5320× | 0.9944× | 0/2 |
| PyG, synthetic | 21 | 318.8064× | 366.0944× | 0.9404× | 3/21 |
| Distributed, sampler | 16 | 2.0885× | 2.3967× | 0.8710× | 1/16 |
| Distributed, full loader | 8 | 1.2284× | 1.2116× | 0.9798× | 3/8 |
| llama.cpp, sampler | 3 | 2.6372× | 2.6488× | 1.0032× | 2/3 |
| llama.cpp, decode | 3 | 1.0453× | 1.0451× | 1.0007× | 3/3 |

### DuckDB row sampling

On a stable snapshot with dense unique IDs, sample positions uniformly without replacement, then join to recover values. [Database](Kuno/Applications/Database.lean) proves the unordered **bag** law, preserving duplicate values. It compares with ideal uniform sampling. DuckDB executes the SQL join and the caller validates the snapshot. The shared [projection proof](Kuno/Samplers/Subsets/Selection.lean) also underlies graph sampling.

In the [DuckDB 2.0.1 archive](bench/results/database-m4), all 324 reservoir samples of ten rows came from the first 40,960 positions, including on a 100-million-row table. This is an observation about the tested version and queries. Across 69 timing workloads the join won 34, or 25 after charging one snapshot check. For `k ≥ 100` ID generation took a median 0.70% of the call. On the million-row TPC-H request the reservoir, C++ join and Kuno join took 791.91, 66.43 and 66.10 ms.

### PyTorch Geometric negative edges

On four vertices with one directed edge `0 → 1` there are 11 eligible off-diagonal negatives. Asking for ten should omit each edge with probability `1/11` under uniform sampling. In the [recorded probe](bench/results/graph-m4/audit.csv) both PyG methods omitted `3 → 2` on all 512 seeds. The helper enumerates the entire population in order when the candidate count reaches 12, then truncates after filtering. Both 2.6.1 and 2.8.1 exhibited the behavior. Timing used 2.8.1.

[Graph](Kuno/Applications/Graph.lean) proves uniformity of unordered sets of distinct missing directed edges given a valid index. The host deduplicates and indexes the graph, maps sampled ranks back to edges and must rebuild after changes. Ten epochs including setup gave 2.42× on Email-Eu-core and 2.61× on Wiki-Vote over the faster stock method. The matched controls in the [graph measurements](bench/results/graph-m4) show the benefit of indexing.

### PyTorch distributed sampling

[Distributed](Kuno/Applications/Distributed.lean) reasons about all ranks jointly. A uniform marginal for every rank still allows every rank to receive the same row. Publish one permutation per epoch, account for padding or dropping and read a stride on each rank. Epoch agreement, publication, synchronization and shared memory remain caller obligations. The disagreement counterexample illustrates misuse of that protocol.

In the [eight-process DBLP run](bench/results/distributed-m4), the complete loader took 56.28 ms with stock PyTorch, 18.54 ms sharing a PyTorch shuffle, 17.15 ms sharing a C++ shuffle and 18.26 ms with Kuno. Sharing the permutation explains most of the difference.

### llama.cpp token sampling

[Tokens](Kuno/Applications/Tokens.lean) proves a pruning condition, an exact nucleus identity and a compiled draw over a prepared integer grid. For `M = 2^53` and cumulative endpoints `p,q` the row gets tickets in `[ceil(Mp), ceil(Mq))`. Its mass differs from the supplied interval length by less than `1/M`. A sufficiently small positive interval may still disappear. The host handles pruning, ordering, ties and floating-point preprocessing.

The [live decode archive](bench/results/llama-m4) shows the role of pruning. With it, the top-40 sampler improved by about 2.64× and generation after prefill by 1.045×. Without pruning, sampling took 18.641 μs with Kuno and 18.440 μs upstream. The numerical counterexample at top-p 0.95 did not occur in the 576 recorded nucleus decisions.

### CUDA multinomial

The [offline model](bench/performance/multinomial.py) follows a PyTorch 2.8 CUDA prefix-table path for multiple draws with replacement. For weights `[2048, 1, 2047]` a float16 cumulative table can assign zero width to the middle outcome despite its exact mass `1/4096`. The [precision cases](bench/results/multinomial/precision.csv) and CPU vectors can be replayed locally. The four-lane probability rule assumes independent inputs. No GPU code generation, device execution or RNG-state theorem is claimed.

## Sampler inventory

The first column uses names from [CompilerTests](tests/CompilerTests.lean). The audit compares it with all 44 exported sampler entries, excluding the compiler probes `stress` and `ctz`. Related variants share a row. **Tested** means the entry has source and generated-code checks. A law is stated only where the corresponding probability argument is available. Historical timings depend on the workload and calling convention.

### Algorithm replacements

The main proofs cover [paired shuffle](Kuno/Samplers/Shuffle.lean), [subsets](Kuno/Samplers/Subsets), [integer weights](Kuno/Samplers/Weighted) and [speculative recovery](Kuno/Samplers/Recovery.lean).

<!-- entries -->
| Entries | Original, change and public contract | What is proved and what pays |
|---|---|---|
| `single_shuffle`, `gcc_shuffle`, `mul_shuffle` | Replace individual Fisher–Yates indices by a uniform joint rank, then replace rank division by two products. Retain the completed permutation under refill. | Compiled law and checkpoint proof for all three. At 4,096 rows prefilled, 2,947 / 2,904 / 1,860 ns. Most time saved here comes from the arithmetic change. Pairing also cuts accepted-word demand. Caller refill and initialization are external. |
| `reservoir`, `floyd`, `floyd_bits`, `partial_shuffle` | Replace streaming Algorithm R with known-size subset selection, change membership or read the complementary shuffle suffix. Hide order, cursor and scratch. | Compiled uniform-set law and checked memory budget. Twenty workloads with generation and reused buffers give 1.40× schedule alone, 4.66× algorithm alone and 6.86× combined with dispatch versus plain Kuno reservoir. Six wins over the faster Rust API. Allocation and external dispatch matter. |
| `weighted`, `inverse`, `integer_alias` | Replace a CDF search with an inverse table or an integer alias lookup. Preserve label mass. Finite callers can distinguish changed rejection rates. | Weighted and alias laws and compiled lookups. The 27.13× compact hot case mainly removes search. Build-inclusive measurements lose frequently. Host construction and update code remain outside the machine proof. |
| `speculative`, `spec_cdf`, `ranked` | Replace an independent recovery scan with prepared prefixes and then rank the rejected decision across all excess draft mass. Keep acceptance and token jointly, hide the proposal. | Compiled laws assume balanced integer tables and caller tickets. Prepared delayed recovery beat ranking on two synthetic cases despite consuming more words. Recorded distributions expose quantization and table setup. No inference-loop speed claim. |

### Supporting examples

| Entries | Original, change and public contract | What is proved and what pays |
|---|---|---|
| `two_words`, `one_word` | Replace two low halves by splitting one word. Keep the joint pair with at least two buffered words and a hidden cursor. | Compiled saving of one word. Replay and short tapes distinguish the programs. No speed claim follows from the saving. |
| `mod`, `mul` | Change the accepted-ticket map from remainder to multiply-high. Keep the finite result, including exhaustion and cursor. | Relational and compiled result under the valid threshold contract. A fixed tape can distinguish them. |
| `rank`, `fused` | Replace division of one joint rank with two multiplies under the valid product bound. | Pointwise equivalence including retry and exhaustion. The arithmetic change itself needs no distributional relaxation. |
| `below`, `gcc_bound`, `cached_bound` | Compute a threshold eagerly, lazily or at setup. The bound and cached threshold must agree. | Tested ports with rejection theory for the primitive. Time / Clang 0.912× lazy and 1.085× cached. No universal speedup or proof of the upstream C++ library. |
| `separate`, `second`, `batch` | Two bounded draws with a resumable second checkpoint versus a single product draw. Observe only the eventual pair. | Batch law under refill, and a separate handwritten machine contract. Generated variants are tested. Changes to failure probability and consumption matter on finite buffers. |
| `gcc_pair`, `mul_pair` | Library-style paired index via division or wide products. Same caller-visible pair on valid inputs. | Port and differential tests. The standalone rank theorem concerns `rank` and `fused`. Time / Clang 1.039× and 1.004×. |
| `recycle` | Return a residual uniform integer after revealing a quotient or rejection. Carry its size and public history. | Conditional uniformity and handwritten contract. Tests connect the generated entry on concrete inputs. Refill and use of future residuals need an invariant. |
| `spec_reuse` | Use a local rejection offset only when that row covers the full surplus. | Counting proof and negative cases for the restricted transformation. Tested generated guard, no general compiled recovery claim for this entry. |

### Exploratory compiler workloads

The transfer measurements below compare generated code with independent C compiled by Clang, on prefilled words. Smaller time ratios favor Kuno. These tests exercise compiler passes. The sampler-specific proof for reservoir is counted above.

| Entries | Source task and intended output | Evidence and limitation |
|---|---|---|
| `geo` | Count trailing zeros across words. | Tested count and exhaustion. Caller must avoid count overflow. |
| `cdf`, `search` | Linear subtraction or upper-bound search with a supplied ticket, including the residual. | Tested representations. The verified prepared weighted sampler has a separate interface. |
| `alias` | Choose using supplied masked columns and cutoffs. | Tested lookup. The integer alias construction theorem applies to `integer_alias`. |
| `dice` | Fast Dice Roller on one supplied word. | Tested bounded bit consumption. No refill-law comparison here. |
| `shuffle` | Descending active-prefix swaps. | Tested checkpoint path. The compiled permutation theorem above covers the other shuffle family. |
| `debias` | Fair bit from unequal biased flips. | Tested, 1.434× Clang time. |
| `disk` | Rejection of points outside a quarter disk. | Tested, 1.302×. |
| `ruin` | Stopped fair walk with absorbing boundaries. | Tested, 4.295×. |
| `dropout` | Compact indices retained by Bernoulli draws. | Tested, 1.425×. |
| `rounding` | Stochastic rounding of Q32.32 inputs. | Tested, 19.230×. This is a substantial regression. |
| `urn` | Count red balls drawn without replacement. | Tested simulation, 2.016×. Faster library algorithms avoid simulating every draw. |
| `walk` | Move through a sparse graph using bounded indices. | Tested, 1.031×. |
| `bootstrap` | Sum observations sampled with replacement. | Tested, 1.502×. |
| `systematic` | Select particle ancestors using one random offset. | Tested, 1.025×. |
<!-- /entries -->

The independent [handwritten kernels](Kuno/X64/Contracts.lean) and the vector experiment in [Packing](Kuno/Samplers/Packing.lean) are additional cross-checks outside the generated inventory.

### Where the algorithm matters

- **Shuffle.** A paired step selects two indices via a joint rank. The product bound and the decoder matter. Preserve the permutation, the effect of partial swaps and each implementation's own checkpoint. A per-tape compiler guarantee alone leaves the uniformity of that rank open.
- **Subsets.** [Reservoir](Kuno/Samplers/Subsets/Reservoir.lean) supports streaming. Floyd and partial shuffling need a known size. [Bitmap](Kuno/Samplers/Subsets/Bitmap.lean) changes the workspace. [Selection](Kuno/Samplers/Subsets/Selection.lean) accounts for the permitted layout and budget. Exposing order or scratch can invalidate an otherwise useful substitution.
- **Weights.** [Cumulative](Kuno/Samplers/Weighted/Cumulative.lean), [Tables](Kuno/Samplers/Weighted/Tables.lean) and [Alias](Kuno/Samplers/Weighted/Alias.lean) share an accepted-ticket argument. A finite caller can still distinguish unequal rejection rates. Compare prepared lookup with construction and update costs separately.
- **Recovery.** Suppose a proposal always yields A and target counts are `[2,1,1]`. Of four decision ranks, 0 and 1 accept. On rejection the remaining rank is uniform on `{2,3}`. Mapping the offset `u − 2` to B or C works in this case. With several rejecting proposals the global rank also needs earlier rows' rejected mass. The proof preserves acceptance and token jointly under balanced tables. A caller that observes the proposal can distinguish variants.

### Released library baselines

The [upstream driver](bench/upstream/main.rs) compares with GSL 2.8, NumPy 2.0.2's C library, rand 0.9.2 and rand_distr 0.5.1. These [standard-range measurements](bench/results/upstream-m4/standard) include random generation. Times are median ns per result, including a whole array for shuffles or subsets. The final column is the paired time ratio for the fastest available library. A dash indicates no comparison.

| Input | Kuno | GSL | NumPy C | Rust | Kuno vs fastest |
|---|---:|---:|---:|---:|---:|
| Weighted, exact scaling | 2.75 | 8.03 | — | 3.30 | **1.20×** |
| Weighted, retry-heavy | 2.74 | 8.08 | — | 3.32 | **1.21×** |
| Weighted, wide | 7.24 | 7.46 | — | 3.08 | 0.43× |
| Bound 1,000 | 2.54 | 2.34 | 2.28 | 0.78 | 0.30× |
| Bound 2⁶³ + 1 | 9.15 | 11.05 | 9.64 | 5.83 | 0.64× |
| Shuffle 64 | 56.13 | 289.34 | — | 91.03 | **1.62×** |
| Shuffle 4,096 | 3,407 | 15,644 | — | 5,091 | **1.50×** |
| Subset 16 of 64 | 166.19 | 319.74 | — | 38.21 | 0.23× |
| Subset 32 of 4,096 | 7,131 | 9,504 | — | 182.62 | 0.025× |
| Hypergeometric 32 of 64 | 128.38 | 216.96 | 47.23 | 31.26 | 0.24× |
| Hypergeometric 256 of 4,096 | 992.32 | 1,703 | 64.26 | 30.29 | 0.030× |

This is an earlier set of implementations. The [subset dispatch experiment](bench/results/selection-m4) separately studies improved algorithm selection and scratch reuse. Keep standard Rust ranges and [unbiased ranges](bench/results/upstream-m4) distinct. The generator-inclusive baseline charges Kuno for 16,384-word blocks including overfill and carries unused words forward. It excludes seeding, initial buffers, frame allocation and distribution setup. Allocation inside the sampler stays timed. Four warmup rounds precede 120 measured rounds with rotating order and changing seeds.

### Proof studies

The [ticket comparison](bench/results/proof-study) gives each proof the same observations and mathematical lemmas for shuffle, subsets, integer weights and recovery. Direct Lean, pRelOL and an equational prototype used 39, 36 and 38 theorem lines for the four cases, respectively. Including new reusable proofs, the counts were 47, 40 and 56. The [adaptive reservoir study](bench/results/reservoir-proofs) used eight lines directly and five lines with a reusable relational rule, or 29 including the new rule. The [proof checker](bench/proofs/CheckProofs.lean) checks goals and dependencies. These are recorded proof sizes and kernel checks. They do not measure author effort or agent tokens.

### Library ports

[Programs](Kuno/Samplers/Programs.lean) includes reference-shaped algorithms. The [C++ client](scripts/ports/gcc.cpp) instantiates Debian libstdc++ 14.2.0-19. The [pinned build script](scripts/ports/build.py) checks input archives by digest. The ports exercise return values, consumption, checkpoints and partial writes per tested call.

| Entry | Inputs and observable behavior | Cases |
|---|---|---:|
| `gcc_bound` | [`uniform_int_distribution`](https://github.com/gcc-mirror/gcc/blob/releases/gcc-14.2.0/libstdc%2B%2B-v3/include/bits/uniform_int_dist.h#L240-L300) on `[0, n-1]` for `n > 0`. Compute the rejection threshold only if the low product is below `n`. Return `Sample` or `Restart`. | 105 |
| `gcc_pair` | [`__gen_two_uniform_ints`](https://github.com/gcc-mirror/gcc/blob/releases/gcc-14.2.0/libstdc%2B%2B-v3/include/bits/stl_algo.h#L3674-L3682) with `0 < a × b < 2⁶⁴`. Draw a rank, return quotient and remainder by `b` or `PairStart`. | 75 |
| `gcc_shuffle` | [`std::shuffle`](https://github.com/gcc-mirror/gcc/blob/releases/gcc-14.2.0/libstdc%2B%2B-v3/include/bits/stl_algo.h#L3696-L3755) on mutable 64-bit rows. Start at index 1. For lengths below 2³², do one initial swap for even lengths and draw the remaining swaps in pairs. Resume at `Next(i)` with the mutated array. Tested lengths range from 0 to 31. | 70 |
| `weighted` | [`WeightedIndex<u64>`](https://github.com/rust-random/rand/blob/98473ee6f9b44eb85154b59b67adade7f2a9b8a1/src/distr/weighted/weighted_index.rs#L358-L368) with positive total `T < 2⁶⁴`, `2⁶⁴ mod T` and cumulative weights excluding the final total. Search for the first prefix strictly greater than the ticket. The caller prepares valid tables. | 75 |
| `speculative` | The integer recovery kernel. Exhaust all triples on three small tables, then check a large ticket, an invalid proposal ticket and an out-of-range recovery ticket. | 33 |

Tests of a port compare selected inputs with the released implementation. Mathematical laws refer to the Kuno definitions. For example, `speculative` models exact integer counts, while an inference engine may perform floating-point acceptance and residual calculations.

## Reproducing experiments

All paths below assume the repository root. Use a separate output directory for new observations. The [archives](bench/results) contain measured runs and their original metadata. Replaying a summary does not update that metadata. Historical proof reports can warn that the checkout differs from the recorded revision.

### Recompute results without retiming

After the checks have produced the sampler catalog, use the following commands. Application reports read the saved observations without loading the ML frameworks.

```sh
python3 bench/performance/audit.py --check .lake/build/kuno-samplers.txt
python3 bench/performance/database.py --report bench/results/database-m4
python3 bench/performance/graph.py --report bench/results/graph-m4
python3 bench/performance/distributed.py --report bench/results/distributed-m4
python3 bench/performance/tokens.py --report bench/results/llama-m4
python3 bench/performance/selection.py --report bench/results/selection-m4
python3 bench/performance/selection.py --report bench/results/selection-m4/standard
python3 bench/performance/choices.py --report bench/results/choices-m4
python3 bench/performance/cross.py --report bench/results/stage-x64
python3 bench/proofs/run.py --report bench/results/proof-study
python3 bench/proofs/run.py --reservoir --report bench/results/reservoir-proofs
```

Use `python3 bench/proofs/run.py --check` and add `--reservoir` for the second study to verify the current proofs and dependencies. [ProofStudy](bench/proofs/ProofStudy.lean) imports the routes together. For an arithmetic-only replay use `python3 bench/performance/multinomial.py --vectors .lake/build/kuno-choices.jsonl`.

### Selecting and replaying schedules

The command-line entry points live in [bench/performance](bench/performance). [Policies](bench/performance/policies) propose recipes, the [runner](bench/performance/runner) executes candidates, [references](bench/performance/references) provides C controls, [analysis](bench/performance/analysis) handles object traces and [applications](bench/performance/applications) holds client bridges. Python supplies proposals. Lean validates their steps and generates the code.

`--through` adds policies cumulatively in this order. The historical labels are kept in the archives and old command lines still work.

| Pool | Adds | Example archive |
|---|---|---|
| `fixed` | Fixed compiler choices, a control only | [compiler-m4](bench/results/compiler-m4) |
| `base` | Basic edit scripts | [schedules-m4](bench/results/schedules-m4) |
| `adaptive` | Inspection-guided edits | [phase97](bench/results/phase97-m4) |
| `write-back` | Deferred stores and buffer registers | [phase98](bench/results/phase98-m4) |
| `operands` | Paired operands | [phase910a](bench/results/phase910a-m4) |
| `registers` then `scratch` | Wider allocations, then private workspace | [phase910bc](bench/results/phase910bc-m4) |
| `loops` | Loop transformations | [phase911](bench/results/phase911-m4) |
| `instructions` | Instruction selection | [phase912](bench/results/phase912-m4) |
| `allocation` | Live ranges and scheduling | [phase913](bench/results/phase913-m4) |
| `samplers` | Draw fusion and sampler ranges | [phase914](bench/results/phase914-m4) |

For a deterministic size search, start with the catalogs generated by `./scripts/check.sh`. Keep the selected schedules beside `selection.json` when replaying. Use `--scratch` only with the private-frame exit convention.

```sh
out=.lake/build/size-search
mkdir -p "$out"
python3 bench/performance/schedules.py --through samplers > "$out/schedules.json"
python3 bench/performance/optimize.py --schedules "$out/schedules.json" \
  --control allocation --scratch --objective size --output "$out"
python3 bench/performance/optimize.py --scratch --apply "$out/selection.json" --output "$out/replay"
cmp "$out/selected.o" "$out/replay/selected.o"
python3 bench/performance/assembly.py --object "$out/selected.o" --output "$out/assembly"
```

Timing uses a separate tuning run and held-out inputs. The [ten-workload transfer suite](bench/results/transfer-m4) tests whether choices generalize. The optional trace commands require `uv`, Unicorn, pyelftools and `llvm-mca` for cycle models. Use `--native-x64` with `optimize.py` to require a Linux x86-64 timing host. Treat the [x86-64 traces](bench/results/stage-x64) as instruction paths and scheduling models. They give no measured x86 speedup.

<details>
<summary>Reproduce the schedule searches, transfer checks and object analysis</summary>

```sh
out=.lake/build/phase914
mkdir -p "$out"
python3 bench/performance/schedules.py --through samplers > "$out/schedules.json"
python3 bench/performance/optimize.py --control allocation --scratch --seed 141400 --rounds 32 \
  --schedules "$out/schedules.json" --output "$out"
python3 bench/performance/report.py "$out"
uv run --no-project --python 3.12 --with unicorn==2.1.4 --with pyelftools==0.32 \
  python bench/performance/trace_plans.py "$out" --all-inputs --shuffle-resumes
uv run --no-project --python 3.12 --with unicorn==2.1.4 --with pyelftools==0.32 \
  python bench/performance/assembly.py --scratch --selection "$out/selection.json" --mca --output "$out/assembly"
cmp "$out/selected.o" "$out/assembly/replay/selected.o"
```

```sh
lake build Kuno CompilerTests
lake env lean --run tests/CompilerGate.lean --transfer
out=.lake/build/transfer
mkdir -p "$out"
python3 bench/performance/schedules.py --transfer > "$out/schedules.json"
python3 bench/performance/optimize.py --transfer --control allocation --scratch --seed 421700 --rounds 32 \
  --schedules "$out/schedules.json" --output "$out"
python3 bench/performance/report.py "$out"
python3 bench/performance/confirm_transfer.py "$out" --rounds 64 --seed 631000
python3 bench/performance/transfer_stress.py "$out"
uv run --no-project --python 3.12 --with unicorn==2.1.4 --with pyelftools==0.32 \
  python bench/performance/trace_plans.py "$out" --transfer --all-inputs
uv run --no-project --python 3.12 --with unicorn==2.1.4 --with pyelftools==0.32 \
  python bench/performance/assembly.py --transfer --scratch --selection "$out/selection.json" --mca --output "$out/assembly"
cmp "$out/selected.o" "$out/assembly/replay/selected.o"
```

</details>

### C and Rust controls

The optional port replay uses `curl`, `bsdtar`, Clang, Rust and either `ld.lld` or Rust's bundled `rust-lld`. It compares a linked x86-64 image under Unicorn with C++ and Rust clients. Omit `--fetch` once the source archives are cached.

```sh
./scripts/check.sh
python3 scripts/ports/build.py --fetch
uv run --no-project --python 3.12 --with unicorn==2.1.4 --with pyelftools==0.32 python scripts/check-ports.py
```

For native upstream comparisons use Cargo, Make, Clang and Python with NumPy 2.0.2 including its static libraries. The runner builds GSL locally and uses the checked-in Cargo lockfile. `--standard-ranges` selects the standard Rust range algorithm. The other run enables its optional unbiased algorithm.

```sh
lake env lean --run tests/CompilerGate.lean
lake env lean --run tests/CompilerGate.lean --transfer
python3 bench/performance/upstream.py --fetch --standard-ranges --output .lake/build/upstream/standard
python3 bench/performance/upstream.py --output .lake/build/upstream/unbiased
python3 bench/performance/upstream.py --report bench/results/upstream-m4/standard
python3 bench/performance/upstream.py --report bench/results/upstream-m4
```

For the cross-target experiment, first build the ports and upstream dependencies. Then use the pinned x86-64 Rust target and the instruction model.

```sh
rustup target add x86_64-unknown-linux-gnu
python3 scripts/ports/build.py --fetch
uv run --no-project --python 3.12 --with unicorn==2.1.4 --with pyelftools==0.32 \
  python bench/performance/cross.py --mca llvm-mca --output .lake/build/model
```

### Application runs

These are the original macOS ARM64 setups. They download inputs, install dependencies or build third-party code. Use the CPU label appropriate to the machine and the correct DuckDB extension for its host. The `--report` commands above need none of those downloads. The graph and distributed workloads can use substantial memory. Run one experiment at a time.

<details>
<summary>DuckDB with a dense snapshot</summary>

```sh
lake build Kuno CompilerTests
lake env lean --run tests/CompilerGate.lean --subsets
D=.lake/build/database
mkdir -p "$D"
uv venv --python 3.12 "$D/env"
PY="$D/env/bin/python"
uv pip install --python "$PY" duckdb==2.0.1 numpy==2.5.5
"$PY" bench/performance/database.py --check
curl -fsSL https://snap.stanford.edu/data/bigdata/communities/com-dblp.ungraph.txt.gz -o "$D/dblp.gz"
curl -fsSL https://extensions.duckdb.org/v2.0.1/osx_arm64/tpch.duckdb_extension.gz -o "$D/tpch.gz"
gzip -dc "$D/tpch.gz" > "$D/tpch.duckdb_extension"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
for batch in 1 2 3; do
  "$PY" bench/performance/database.py --cpu 'Apple M4' --batch "$batch"
done
"$PY" bench/performance/database.py --audit "$D/results"
"$PY" bench/performance/database.py --diagnose
python3 bench/performance/database.py --report "$D/results" > "$D/summary.csv"
```

</details>

<details>
<summary>PyTorch Geometric with a reusable complement index</summary>

```sh
lake build Kuno CompilerTests
lake env lean --run tests/CompilerGate.lean --subsets
D=.lake/build/graph
mkdir -p "$D"
uv venv --python 3.12 "$D/env"
PY="$D/env/bin/python"
uv pip install --python "$PY" torch==2.8.0 torch-geometric==2.8.1 numpy==2.5.5 xxhash==4.1.0
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
"$PY" bench/performance/graph.py --check
curl -fsSL https://snap.stanford.edu/data/email-Eu-core.txt.gz -o "$D/email.gz"
curl -fsSL https://snap.stanford.edu/data/wiki-Vote.txt.gz -o "$D/wiki.gz"
curl -fsSL https://snap.stanford.edu/data/bigdata/communities/com-dblp.ungraph.txt.gz -o "$D/dblp.gz"
"$PY" bench/performance/graph.py --cpu 'Apple M4'
"$PY" bench/performance/graph.py --memory
python3 bench/performance/graph.py --report "$D/results" > "$D/summary.csv"
```

</details>

<details>
<summary>PyTorch DistributedSampler with one shared permutation</summary>

```sh
lake build Kuno CompilerTests
lake env lean --run tests/CompilerGate.lean --epochs
D=.lake/build/distributed
mkdir -p "$D"
uv venv --python 3.12 "$D/env"
PY="$D/env/bin/python"
uv pip install --python "$PY" torch==2.8.0 numpy==2.5.5
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
"$PY" bench/performance/distributed.py --check
"$PY" bench/performance/distributed.py --replay bench/results/distributed-m4 > "$D/replayed.csv"
cmp bench/results/distributed-m4/summary.csv "$D/replayed.csv"
curl -fsSL https://snap.stanford.edu/data/bigdata/communities/com-dblp.ungraph.txt.gz -o "$D/dblp.gz"
"$PY" bench/performance/distributed.py --cpu 'Apple M4'
"$PY" bench/performance/distributed.py --memory
python3 bench/performance/distributed.py --report "$D/results" > "$D/summary.csv"
```

</details>

<details>
<summary>llama.cpp CPU decoding with the pinned model and source</summary>

Use CMake, Ninja and a C++ toolchain. The generated draw consumes prepared integer endpoints.

```sh
export LEAN_NUM_THREADS=1
lake build Kuno CompilerTests
lake env lean --run tests/CompilerGate.lean --choices
A="$PWD/.lake/build/llama/assets"
mkdir -p "$A"
git init -q "$A/llama.cpp"
git -C "$A/llama.cpp" fetch --depth 1 https://github.com/ggml-org/llama.cpp 18e1bd7e513971330432b4d0f5b217cf5237dbc1
git -C "$A/llama.cpp" checkout --detach FETCH_HEAD
curl -fLSs https://huggingface.co/ggml-org/models/resolve/main/tinyllamas/stories15M-q4_0.gguf -o "$A/model.gguf"
cmake -S "$A/llama.cpp" -B "$A/llamabuild" -G Ninja -DCMAKE_BUILD_TYPE=Release \
  -DGGML_METAL=OFF -DGGML_OPENMP=OFF -DGGML_NATIVE=ON -DLLAMA_BUILD_COMMON=OFF \
  -DLLAMA_BUILD_TOOLS=OFF -DLLAMA_BUILD_EXAMPLES=OFF -DLLAMA_BUILD_TESTS=OFF -DLLAMA_BUILD_SERVER=OFF
cmake --build "$A/llamabuild" --target llama -j 1
python3 bench/performance/tokens.py --assets "$A" --cpu "Apple M4" --output .lake/build/llama/results
python3 bench/performance/tokens.py --report .lake/build/llama/results
```

</details>

## Theorem index

Use the fully qualified name with `#check` after `import Kuno`. Each link points to the module where Lean found the declaration.

<!-- theorems -->
### Sampling syntax

| Result | Guarantee |
|---|---|
| [`Kuno.Sampling.Cmd.check_uniform_iff`](Kuno/Sampling/Syntax.lean) | Check the bound and every checkpoint field against the slots initialized before a draw. |
| [`Kuno.Sampling.Cmd.check_ofStmt`](Kuno/Sampling/Syntax.lean) | Preserve the static check of any word fragment, including rejected ones. |
| [`Kuno.Sampling.Program.toEntry?_eq_some_iff`](Kuno/Sampling/Syntax.lean) | Recover an executable entry exactly when the sampling program is its literal embedding. |

### Fresh sampling laws

| Result | Guarantee |
|---|---|
| [`Kuno.Sampling.Cmd.uniform_point`](Kuno/Sampling/Semantics.lean) | Each legal successor of a live bounded draw has mass 1/n. |
| [`Kuno.Sampling.Program.law_ofEntry`](Kuno/Sampling/Semantics.lean) | Embedding a word entry preserves its full fresh law, including its cursor. |
| [`Kuno.Sampling.Relates.loop`](Kuno/Sampling/Semantics.lean) | Lift a body coupling through synchronized loops using an invariant. |
| [`Kuno.Sampling.Relates.observe`](Kuno/Sampling/Semantics.lean) | Relate public results across different local frames. |
| [`Kuno.Sampling.Refines.exists_iff_quad`](Kuno/Sampling/Logic/Refinement.lean) | Characterize transport of every common input mixture by a single abstract transition. |
| [`Kuno.Sampling.relates_iff_refines`](Kuno/Sampling/Logic/Refinement.lean) | Recover state couplings exactly when the rows are point masses on related pairs. |
| [`Kuno.Sampling.Refines.reconstruct_iff`](Kuno/Sampling/Logic/Refinement.lean) | Reduce a private reservoir on one side to a reconstruction equation. |
| [`Kuno.Sampling.Refines.reconstructOn`](Kuno/Sampling/Logic/Refinement.lean) | Restrict that equation to legal inputs and prove that every reachable exit is legal. |
| [`Kuno.Sampling.Refines.seq`](Kuno/Sampling/Logic/Refinement.lean) | Compose two steps that share the conditional laws at the intermediate boundary. |
| [`Kuno.Sampling.Refines.ofCases`](Kuno/Sampling/Logic/Refinement.lean) | Combine only the reachable conditional cases with their original probabilities. |
| [`Kuno.Sampling.Refines.change`](Kuno/Sampling/Logic/Refinement.lean) | Change the representation of both exit rows using the same random choice. |
| [`Kuno.Sampling.Refines.loop`](Kuno/Sampling/Logic/Refinement.lean) | Carry private distributions around a loop whose guard is determined by the shared index. |
| [`Kuno.Sampling.Contract.Equivalent.ofRefines`](Kuno/Sampling/Logic/Refinement.lean) | Close a proof by checking legal inputs and observable exits. |
| [`Kuno.Sampling.Examples.draws_point`](Kuno/Examples/Draws.lean) | Give each legal pair probability 1/(ab) for arbitrary positive 64-bit bounds. |
| [`Kuno.Sampling.Examples.packed_closed`](Kuno/Examples/Draws.lean) | Replace two positive draws by one when the product fits in a 64-bit bound. |
| [`Kuno.Sampling.Examples.packed_cursors`](Kuno/Examples/Draws.lean) | Establish the exact source draw counts of two and one for that replacement. |
| [`Kuno.Sampling.Examples.delay_closed`](Kuno/Examples/Draws.lean) | Preserve the reply and memory when the second draw is delayed. |
| [`Kuno.Sampling.Examples.delay_counting`](Kuno/Examples/Draws.lean) | Distinguish the same programs by observing the cursor. |
| [`Kuno.Sampling.Examples.delay_cost`](Kuno/Examples/Draws.lean) | Prove termination with probability one and compare expected source draws. |
| [`Kuno.Sampling.Examples.shuffle_permutation`](Kuno/Examples/Loops.lean) | Produce each permutation of the three-element input with probability 1/6. |

### Local replacement and draw rules

| Result | Guarantee |
|---|---|
| [`Kuno.Sampling.Cmd.liveIn`](Kuno/Sampling/Logic/Context.lean) | Compute the input slots demanded by the rest of the program, including later loop visits. |
| [`Kuno.Sampling.Relates.frame`](Kuno/Sampling/Logic/Context.lean) | Agreement on those inputs suffices to preserve control, buffers and live outputs. |
| [`Kuno.Sampling.Relates.atDemand`](Kuno/Scheduling/Sampler.lean) | Lift a local equivalence using the source's computed input demand. |
| [`Kuno.Sampling.Schedule.Rule`](Kuno/Scheduling/Sampler.lean) | Package a matcher with replacement syntax, proof obligations and a contextual proof. |
| [`Kuno.Sampling.Schedule.Rule.ofProof`](Kuno/Scheduling/Sampler.lean) | Turn a local theorem into an edit that checks the matched syntax and live outputs. |
| [`Kuno.Sampling.Schedule.bounds_sound`](Kuno/Scheduling/Sampler.lean) | Infer machine-word bounds safely, including when arithmetic could wrap. |
| [`Kuno.Sampling.Transform.drop`](Kuno/Sampling/Rules/Rewrites.lean) | Remove a positive draw whose value cannot be observed. |
| [`Kuno.Sampling.Transform.delay`](Kuno/Sampling/Rules/Rewrites.lean) | Postpone a draw across an independent guard and skip it on unused paths. |
| [`Kuno.Sampling.Transform.swap`](Kuno/Sampling/Rules/Rewrites.lean) | Exchange neighboring draws with independent, positive bounds. |
| [`Kuno.Sampling.Transform.compress`](Kuno/Sampling/Rules/Rewrites.lean) | Divide an aligned ticket tree by a common factor. |
| [`Kuno.Sampling.Transform.shift_correct`](Kuno/Sampling/Rules/Rewrites.lean) | Decode a power-of-two rank using a shift and mask. |
| [`Kuno.Sampling.Program.optimize`](Kuno/Scheduling/Sampler.lean) | Generate a checked replacement and its fresh-input correctness proof from a script. |
| [`Kuno.Sampling.Schedule.Plan.follow`](Kuno/Sampling/Logic/Cost.lean) | Compose two schedules under the same closed observation. |
| [`Kuno.Sampling.Relates.protect`](Kuno/Sampling/Logic/Context.lean) | Preserve a relation on untouched slots or buffers through a local replacement. |
| [`Kuno.Sampling.Draw.factor`](Kuno/Sampling/Rules/Draws.lean) | Equal preimage counts give a private uniform offset conditional on the public label. |
| [`Kuno.Sampling.Draw.label_mass`](Kuno/Sampling/Rules/Draws.lean) | Recover each label’s probability from the same counts. |
| [`Kuno.Sampling.Draw.residual`](Kuno/Sampling/Rules/Draws.lean) | Characterize all fallback distributions that complete a given prefix. |
| [`Kuno.Sampling.Draw.fallback_iff`](Kuno/Sampling/Rules/Draws.lean) | Determine each required fallback probability and reject excess direct mass. |
| [`Kuno.Sampling.Draw.recycle`](Kuno/Sampling/Rules/Draws.lean) | Use whole blocks of saved ranks and redraw only on the tail. |
| [`Kuno.Sampling.Draw.interval`](Kuno/Sampling/Rules/Draws.lean) | Skip an independent draw when the two endpoints have the same monotone label. |
| [`Kuno.Sampling.Fusion.packed`](Kuno/Sampling/Rules/Fusion.lean) | Pack independent draws inside an arbitrary live frame. |
| [`Kuno.Sampling.Fusion.dependentOn`](Kuno/Sampling/Rules/Fusion.lean) | Fuse a pair under a precondition with a positive second bound on reachable states. |
| [`Kuno.Sampling.Examples.fusedWith_closed`](Kuno/Examples/DependentPairs.lean) | Prove the dependent pair optimization for any width and fitting positive bounds. |
| [`Kuno.Sampling.Examples.collect_closed`](Kuno/Examples/DependentPairs.lean) | Preserve the count and buffer together after an adaptive loop. |
| [`Kuno.Sampling.Examples.Table.compress`](Kuno/Examples/Draws.lean) | Halve a weighted table’s ticket range while preserving the label distribution. |
| [`Kuno.Sampling.Examples.recover_law`](Kuno/Examples/Draws.lean) | Use a three-bit wide multiply to recover a weighted answer while retaining the proposal. |

### Internal steps and loop transformations

| Result | Guarantee |
|---|---|
| [`Kuno.Sampling.Resolve.Round.finite`](Kuno/Sampling/Logic/Loops.lean) | Identify the exact exit weights after any finite number of rounds. |
| [`Kuno.Sampling.Resolve.mass_exits`](Kuno/Sampling/Logic/Loops.lean) | Account for both completed and pending mass after each round. |
| [`Kuno.Sampling.Resolve.Round.limit`](Kuno/Sampling/Logic/Loops.lean) | Identify the unbounded loop law even when retries can continue forever. |
| [`Kuno.Sampling.Resolve.Round.resolve`](Kuno/Sampling/Logic/Loops.lean) | Justify a proposed exit law from a recurrence and a progress proof. |
| [`Kuno.Sampling.Resolve.Progress.blocks`](Kuno/Sampling/Logic/Loops.lean) | Establish progress when a block of steps has a uniform chance of finishing. |
| [`Kuno.Sampling.Refines.resolveRight`](Kuno/Sampling/Logic/Loops.lean) | Replace one reference transition with a loop that may take private steps. |
| [`Kuno.Sampling.Cmd.run_group`](Kuno/Sampling/Logic/Loops.lean) | Preserve the complete fresh state law when grouping two guarded iterations. |
| [`Kuno.Sampling.Prefetch.loop`](Kuno/Sampling/Rules/Caching.lean) | Cache the second answer across a possibly randomized first visit. |
| [`Kuno.Sampling.Prefetch.recycle_loop`](Kuno/Sampling/Rules/Caching.lean) | Save a rank across a visit and refill only on the incomplete block if the loop continues. |
| [`Kuno.Sampling.Examples.third_closed`](Kuno/Examples/Loops.lean) | Prove that a retry loop which complements the next coin gives the target one-third probability. |
| [`Kuno.Sampling.Examples.shuffleGrouped_law`](Kuno/Examples/Loops.lean) | Group successive in-place swaps for every initial store. |
| [`Kuno.Sampling.Digits.dependent`](Kuno/Examples/DependentPairs.lean) | Match all six pair probabilities with a four-phase decoder. |
| [`Kuno.Sampling.Digits.prefix_mass`](Kuno/Examples/DependentPairs.lean) | Calculate the exact pending probability at any depth. |

### Expected random words

| Result | Guarantee |
|---|---|
| [`Kuno.Sampling.Amortized.seq`](Kuno/Sampling/Logic/Cost.lean) | Carry a finite expected credit into a continuation and add the expected savings. |
| [`Kuno.Sampling.Amortized.cases`](Kuno/Sampling/Logic/Cost.lean) | Mix input rows, savings and credit with the same probabilities. |
| [`Kuno.Sampling.Amortized.branch`](Kuno/Sampling/Logic/Cost.lean) | Use different transitions and savings under an observable test. |
| [`Kuno.Sampling.Amortized.loop`](Kuno/Sampling/Logic/Cost.lean) | Charge every visited iteration, including unfinished paths. |
| [`Kuno.Sampling.Cmd.work_group`](Kuno/Sampling/Logic/Cost.lean) | Preserve expected consumption when grouping two guarded iterations. |
| [`Kuno.Sampling.Prefetch.work`](Kuno/Sampling/Rules/Caching.lean) | Bound expected words including a possible unmatched final visit. |
| [`Kuno.Sampling.Examples.bitRun_words`](Kuno/Examples/Loops.lean) | Instantiate the pair bound on a generated adaptive buffer loop. |
| [`Kuno.Sampling.Examples.fourBits_lower`](Kuno/Examples/Loops.lean) | Prove almost-sure termination and a four-bit batch bound on lowered word consumption. |
| [`Kuno.Sampling.Resolve.Round.work`](Kuno/Sampling/Logic/Cost.lean) | Use the exit proof’s conditional state law to charge private rounds. |
| [`Kuno.Sampling.Resolve.Progress.work_eq`](Kuno/Sampling/Logic/Cost.lean) | Verify a bounded solution of the expected cost recurrence. |
| [`Kuno.Sampling.Program.lower_words`](Kuno/Sampling/Lowering.lean) | Identify expected physical reads with the lowered cursor for normalized calls. |
| [`Kuno.Sampling.Amortized.improves`](Kuno/Sampling/Lowering.lean) | Deduct initial credit and certify the saving on the lowered entries. |
| [`Kuno.Sampling.Fusion.fuse_words`](Kuno/Sampling/Rules/Fusion.lean) | Compute the exact cost of a fused pair with a state-dependent second bound. |
| [`Kuno.Sampling.Schedule.Plan.Saves.follow`](Kuno/Sampling/Logic/Cost.lean) | Add guaranteed word savings on a shared input domain. |
| [`Kuno.Sampling.Schedule.Plan.Saves.lower`](Kuno/Sampling/Lowering.lean) | Transfer a schedule's cost certificate to checked word programs. |
| [`Kuno.Sampling.Examples.fused_improves`](Kuno/Examples/DependentPairs.lean) | Save 61/75 of a four-bit word on the dependent pair. |
| [`Kuno.Sampling.Examples.third_improves`](Kuno/Examples/Loops.lean) | Save 4/21 of a three-bit word on the one-third coin. |
| [`Kuno.Sampling.Examples.shuffleGrouped_words`](Kuno/Examples/Loops.lean) | Show that grouping shuffle iterations on its own saves no words. |
| [`Kuno.Sampling.Digits.expected_words`](Kuno/Examples/DependentPairs.lean) | Establish the exact mean of 1723/1365 four-bit words for the decoder. |
| [`Kuno.Sampling.Digits.prefix_optimal`](Kuno/Examples/DependentPairs.lean) | Bound the unresolved mass of every deterministic prefix decision meeting the label quotas. |
| [`Kuno.Sampling.Digits.optimal`](Kuno/Examples/DependentPairs.lean) | Sum the prefix bounds to obtain a lower bound on expected reads. |
| [`Kuno.Sampling.Cache.law`](Kuno/Sampling/Rules/Caching.lean) | Preserve the client’s final state law when reusing bits across requests. |
| [`Kuno.Sampling.Cache.adaptive`](Kuno/Sampling/Rules/Caching.lean) | Bound the cost of a client whose stopping decision depends on earlier bits. |
| [`Kuno.Sampling.Cache.empty_words`](Kuno/Sampling/Rules/Caching.lean) | Charge exactly ceil(n/w) words for a fixed number of bits from an empty cache. |

### From bounded draws to assembly

| Result | Guarantee |
|---|---|
| [`Kuno.Lang.fresh_bind_of_exec`](Kuno/Word/Distributions.lean) | Pass a finite implementation's private store and physical cursor to a fresh continuation. |
| [`Kuno.Sampling.Lowering.bounded_exec`](Kuno/Sampling/Lowering.lean) | Match the mathematical scan on every finite tape, including checkpoints and rejected words. |
| [`Kuno.Sampling.Lowering.bounded_words`](Kuno/Sampling/Lowering.lean) | Compute the exact expected physical word count for one positive draw. |
| [`Kuno.Sampling.Program.lower_total`](Kuno/Sampling/Lowering.lean) | Terminate on every finite tape when only lowering introduces loops. |
| [`Kuno.Sampling.Lowering.responsive_total`](Kuno/Sampling/Lowering.lean) | Terminate on every finite tape when each continuing loop visit consumes input. |
| [`Kuno.Sampling.Program.lower_closed`](Kuno/Sampling/Lowering.lean) | Preserve the fresh law of returns, faults and memory through lowering. |
| [`Kuno.Sampling.Program.lower_counting`](Kuno/Sampling/Lowering.lean) | Preserve the counter as well when all positive bounds divide the word range. |
| [`Kuno.Sampling.Contract.Equivalent.lower`](Kuno/Sampling/Lowering.lean) | Carry a closed equivalence proof over to both lowered programs. |
| [`Kuno.Sampling.Examples.delay_improves`](Kuno/Examples/Draws.lean) | Certify an expected saving of half a physical word per fresh call. |
| [`Kuno.Sampling.Program.compiled`](Kuno/Sampling.lean) | Combine a finite-tape specification with Kraken decoding and the abstract fresh law. |
| [`Kuno.Sampling.Contract.Equivalent.compiled`](Kuno/Sampling.lean) | Compile a loop-free optimized program against its reference law under independent refill. |
| [`Kuno.Sampling.Contract.Equivalent.compiled_words`](Kuno/Sampling.lean) | Carry an exact expected word cost through a loop-free optimized program to completed Kraken replies. |
| [`Kuno.Sampling.Examples.six_compiled`](Kuno/Examples/Compilation.lean) | Compile the factor-six dependent pair and account for its single bounded scan. |
| [`Kuno.Sampling.Examples.fused_compiled`](Kuno/Examples/Compilation.lean) | Relate every valid Kraken plan for the 64-bit fused sampler to the two-draw source. |
| [`Kuno.Sampling.Examples.draws_compiled`](Kuno/Examples/Compilation.lean) | Implement both scans exactly on every tape and return a uniform pair under independent refill. |
| [`Kuno.Sampling.Program.compile`](Kuno/Scheduling/Recipe.lean) | Build one checked artifact from sampling and machine schedules. |
| [`Kuno.Sampling.Artifact.correct`](Kuno/Scheduling/Recipe.lean) | Connect the selected Kraken code on each tape to the original fresh-input law. |
| [`Kuno.Sampling.Artifact.correctOfTotal`](Kuno/Scheduling/Recipe.lean) | Discharge finite-tape termination separately for loops with other progress measures. |
| [`Kuno.Sampling.Artifact.Correct.saves`](Kuno/Scheduling/Recipe.lean) | Transfer a proved saving to the expected cursor of completed machine calls. |
| [`Kuno.Sampling.Artifact.correctWithCost`](Kuno/Scheduling/Recipe.lean) | Check that a separately proved cost bound refers to the sampler actually generated. |
| [`Kuno.Sampling.Examples.pairKernel_correct`](Kuno/Examples/Compilation.lean) | Fuse the pair and peel a retry loop while retaining the complete exit frame. |
| [`Kuno.Sampling.Examples.bitKernel_correct`](Kuno/Examples/Compilation.lean) | Carry the four-bit bound through register allocation and private-cell reuse. |

### Replacing one sampler with another

| Result | What to use it for |
|---|---|
| [`Kuno.Lang.Contract.equivalent_iff_transcript`](Kuno/Word/Distributions.lean) | Lift one-call equality to every bounded adaptive client with independent supplies. |
| [`Kuno.Lang.Contract.Equivalent.bind`](Kuno/Word/Contracts.lean) | Run a continuation that sees only the public reply. |
| [`Kuno.Logic.ticket_eq`](Kuno/Word/Contracts.lean) | Drop an independent nonempty ticket coordinate. |
| [`Kuno.Logic.Improves.trans`](Kuno/Word/Contracts.lean) | Add expected word savings under one fixed contract. |
| [`Kuno.Logic.Proves.sound`](Kuno/Word/Logic.lean) | Export a relational proof as an equality of observed laws. |
| [`Kuno.Logic.proves_iff_transcript`](Kuno/Word/Completeness.lean) | Characterize derivability for unrestricted assertions by client indistinguishability. |
| [`RelOL.Generic.Derives.sound`](Kuno/Core/Calculus.lean) | Interpret a command derivation in the outcome semantics. |
| [`RelOL.Generic.Derives.complete`](Kuno/Word/Completeness.lean) | Derive a valid semantic specification using arbitrary outcome assertions. |

### Sampling algorithms

| Result | Guarantee and assumptions |
|---|---|
| [`Kuno.UniformState.step`](Kuno/Word/Recycling.lean) | Preserve uniformity of the residual conditional on the public history, including rejection. |
| [`Kuno.redraw_eq_iff`](Kuno/Word/Recycling.lean) | Characterize exactly when redrawing the private integer preserves the joint law. |
| [`Kuno.Schedule.Pack.compiled_saving`](Kuno/Samplers/Packing.lean) | Save one word on every admitted packed call while hiding the cursor. |
| [`Kuno.Schedule.Pack.four_lanes`](Kuno/Samplers/Packing.lean) | Using all four independent lanes preserves the joint decoded result under a uniform product law. |
| [`Kuno.Shuffle.compiled`](Kuno/Samplers/Shuffle.lean) | Give each permutation of positions equal weight under independent refill. |
| [`Kuno.Subset.compiled`](Kuno/Samplers/Subsets/Reservoir.lean) | Return a uniform unordered subset with reservoir sampling or Floyd’s algorithm. |
| [`Kuno.Subset.Partial.execute`](Kuno/Samplers/Subsets/Selection.lean) | Relate the shuffle suffix and cursor to the complementary reservoir on every tape. |
| [`Kuno.Subset.selected_compiled`](Kuno/Samplers/Subsets/Selection.lean) | Bound the selected workspace and connect scheduled scratch returns to the uniform set law. |
| [`Kuno.Subset.Bits.compiled`](Kuno/Samplers/Subsets/Bitmap.lean) | Use bitmap membership under the workspace and size assumptions. |
| [`Kuno.Lang.Programs.Weighted.Blocks.compiled`](Kuno/Samplers/Weighted/Tables.lean) | Compress the lookup table while preserving finite requests and cursor when thresholds agree. |
| [`Kuno.Alias.compiled`](Kuno/Samplers/Weighted/Alias.lean) | Relate integer alias construction and scheduled lookup to the weighted index law. |
| [`Kuno.Speculative.ranked_compiled`](Kuno/Samplers/Recovery.lean) | Preserve acceptance and token jointly when the proposal is private. |

### Sampling table rows

| Result | Guarantee and assumptions |
|---|---|
| [`Kuno.Database.certify`](Kuno/Applications/Database.lean) | Check coverage using the count and bounds when physical IDs are unique and payloads are stable. |
| [`Kuno.Subset.Projection.keys_valid`](Kuno/Samplers/Subsets/Selection.lean) | Each successful buffer exposes exactly the sampled positions, once each, without scratch words. |
| [`Kuno.Database.equivalent`](Kuno/Applications/Database.lean) | The scan and the ID join give the same distribution of unordered rows on a dense snapshot, including repeated values. |
| [`Kuno.Database.prefix_probability`](Kuno/Applications/Database.lean) | Compute the exact probability that every sampled ID falls within a given prefix. |
| [`Kuno.Database.fixed_quota_ne`](Kuno/Applications/Database.lean) | A fixed count from a suffix cannot be uniform when a nonempty sample can fit in the prefix. |
| [`Kuno.Database.compiled`](Kuno/Applications/Database.lean) | Connect the scheduled Kraken returns to the mathematical join under fresh independent refill. |

### Sampling negative edges

| Result | Guarantee and assumptions |
|---|---|
| [`Kuno.Graph.skip_rank`](Kuno/Applications/Graph.lean) | Recover a missing edge code by skipping sorted forbidden codes, including tied offsets. |
| [`Kuno.Graph.position_edge`](Kuno/Applications/Graph.lean) | Each rank maps to an absent, directed, non-loop edge with the same rank. |
| [`Kuno.Graph.valid`](Kuno/Applications/Graph.lean) | Every reply in the support has exactly the requested number of distinct eligible edges. |
| [`Kuno.Graph.uniform`](Kuno/Applications/Graph.lean) | Every eligible unordered sample has probability one over the number of such samples. |
| [`Kuno.Graph.prefix_ne`](Kuno/Applications/Graph.lean) | Taking a fixed nonempty proper prefix of the missing edges violates uniformity. |
| [`Kuno.Graph.compiled`](Kuno/Applications/Graph.lean) | The scheduled Kraken position sampler followed by mathematical rank lookup implements the edge law under independent refill. |

### Distributed epochs

| Result | Guarantee and assumptions |
|---|---|
| [`Kuno.Distributed.share`](Kuno/Applications/Distributed.lean) | Reading one published permutation gives exactly the rank streams of identical local replays, including padding or dropping. |
| [`Kuno.Distributed.synchronized`](Kuno/Applications/Distributed.lean) | On one immutable snapshot of requests, every rank rejects disagreement or receives its requested stream. |
| [`Kuno.Distributed.balanced`](Kuno/Applications/Distributed.lean) | Every rank receives the same number of positions. |
| [`Kuno.Distributed.multiplicity`](Kuno/Applications/Distributed.lean) | Count all copies of a position even when padding cycles through the data multiple times. |
| [`Kuno.Distributed.drop_probability`](Kuno/Applications/Distributed.lean) | Dropping the shuffled tail keeps a uniform subset of the required size. |
| [`Kuno.Distributed.pad_probability`](Kuno/Applications/Distributed.lean) | The original IDs receiving an extra copy form a uniform subset. |
| [`Kuno.Distributed.compiled`](Kuno/Applications/Distributed.lean) | With independent refill, the scheduled shuffle and mathematical rank lookup induce the joint law of all ordered streams. |

### Token sampling

| Result | Guarantee and assumptions |
|---|---|
| [`Kuno.Tokens.prune`](Kuno/Applications/Tokens.lean) | Keeping all scores at or above a threshold witnessed by k positions preserves the first k under a fixed ranking. |
| [`Kuno.Tokens.nucleus`](Kuno/Applications/Tokens.lean) | With exact real arithmetic, the shortest top-p prefix and the renormalized probabilities can use the same unnormalized prefix sums. |
| [`Kuno.Tokens.crossing`](Kuno/Applications/Tokens.lean) | Compare a ticket with a rounded cut using the strict inverse-CDF test. |
| [`Kuno.Tokens.interval`](Kuno/Applications/Tokens.lean) | Each row receives a half-open interval of tickets. Equal endpoints give an empty interval. |
| [`Kuno.Tokens.error`](Kuno/Applications/Tokens.lean) | Rounding changes the probability of any cumulative interval by less than one part in 2⁵³. |
| [`Kuno.Tokens.valid`](Kuno/Applications/Tokens.lean) | Build a valid weighted table from ordered cumulative probabilities in the unit interval. |
| [`Kuno.Tokens.compiled`](Kuno/Applications/Tokens.lean) | The scheduled Kraken entry consumes one word and returns the grid index. Looking up its token ID gives the uniform-ticket law. |

### Compilation

| Result | Guarantee and assumptions |
|---|---|
| [`Kuno.Compiler.compileWith_decode`](Kuno/Compiler/Correctness.lean) | Decode each terminating source run under a valid layout, input and tag encoding. |
| [`Kuno.Schedule.Artifact.correct`](Kuno/Scheduling/Word.lean) | Apply a checked schedule and keep the original calling convention. |
| [`Kuno.Schedule.Artifact.scratch_correct`](Kuno/Scheduling/Word.lean) | Permit differences in private scalar slots while preserving decoded results. |
| [`Kuno.Schedule.Chain`](Kuno/Scheduling/Word.lean) | Compose calls with different layouts and views under a common supply and budget. |
| [`Kuno.Schedule.Rule.compiled`](Kuno/Scheduling/Word.lean) | Connect an observed finite-input law with the implementation of the replacement. |
<!-- /theorems -->
