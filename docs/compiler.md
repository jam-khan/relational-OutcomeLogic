# From a sampler to x86-64

[`compile`](../Kuno/Compiler/Emit.lean) translates a checked 64-bit [Kuno entry](language.md) into a Kraken x86-64 program. [`compile_decode`](../Kuno/Compiler.lean) proves that a caller recovers the source result from the return registers and final memory on each tape. See the [compiler backlog](compiler-backlog.md) for the next candidate optimizations.

[The proof guide](logic.md) combines this machine theorem with a distributional rewrite. [`modMultiply_compiled`](../Kuno/Samplers/Integers.lean) gives each scheduled multiply-high implementation the full result distribution of the original modulo sampler at every iid buffer length.

For a sampler written with `uniform`, [lower it to a word entry](language.md#lowering-to-words) first. [`draws_compiled`](../Kuno/Sampling.lean) follows two independent draws through that step and the compiler. For any positive 64-bit bounds, the machine implements [`pairReply`](../Kuno/Sampling/Examples.lean) on each tape under the usual layout and input conditions. The limit of completed calls on independent tapes gives a uniform pair. A caller that restarts on exhaustion still needs a proof of its refill policy.

For example, shuffling `[1,2,3]` on the one-word tape `[1]` commits a swap and runs out of input. The caller must see `Prefix(2)`, cursor 1 and array `[3,2,1]`. Restarting from the original array would lose a committed write.

```lean
import Kuno.Compiler
import Kuno.Samplers.Programs
import Kraken.X64.PrintATT
open Kuno.Lang.Programs Kuno.Compiler Kraken.X64

#guard (shuffle 64).run 64 [3] [1] #[#[1,2,3]] ==
  some ⟨.need "Prefix" [2], #[#[3,2,1]], 1⟩
#guard frameWords (shuffle 64) == 12
#eval IO.println (toATT (compile "example_mul" (mul 64)))
```

Read [Emit](../Kuno/Compiler/Emit.lean) from the frame and register conventions through expressions and operations to control flow. The final definitions build a complete procedure and its entry point.

## What the proof covers

For every [lowering plan](evaluation/plans.md) and every finite derivation `Exec f.body start finish`, a machine initialized according to `Input` reaches the caller’s return address under **every well-formed Kraken layout**. This includes every possible choice of undefined arithmetic flags. The result satisfies `Final`. With enough status codes for the signature, `decode` returns `some finish.result`. The proof uses the derivation directly, so the evaluator and executor step limits in the tests play no role.

| Proof | What it establishes |
|---|---|
| [Machine](../Kuno/Compiler/Machine.lean) | Prove instruction steps and jumps under Kraken’s `step1`. Relate slots, arrays, tape and return address to byte memory and preserve bytes outside permitted writes. |
| [Registers](../Kuno/Compiler/Registers.lean) | Keep up to six scalar values and a buffer descriptor in registers. Restore the frame on reallocation and the caller’s registers on every exit. |
| [Expressions](../Kuno/Compiler/Expressions.lean) | Prove when a right operand can stay in RCX, when an instruction can read a frame cell directly and when a spill is needed. Preserve earlier spills and output fields. |
| [Bounds](../Kuno/Compiler/Bounds.lean) | Prove loop invariants and bounds for midpoints, products, ranks and divisors. Use the resulting facts to justify removing checks. |
| [Instructions](../Kuno/Compiler/Instructions.lean) | Verify destinations, arithmetic, loads, conditional moves, short-circuiting and returns. Fused draws forward the low product to the rejection test and preserve the cursor and checkpoint. |
| [Compiler](../Kuno/Compiler.lean) | Prove control-flow simplifications, then induct on the execution. `compileWith_decode` recovers the exact tag, fields, cursor and arrays. [`Entry.exit_declared`](../Kuno/Lang/Execution.lean) excludes undeclared exits. |
| [`Artifact.scratch_correct`](../Kuno/Schedule.lean) and [`place_correct`](../Kuno/Schedule/Liveness.lean) | Discard dead scalar computations, share cells between disjoint lifetimes and omit final scalar stores when the caller keeps those cells private. Preserve the decoded result on the same tape. |

[`finite_correct`](../Kuno/Schedule.lean) connects a total tape specification to the finite input law. [`rank_fused`](../Kuno/Samplers/Integers.lean) applies it to division elimination on a product-bound pair. [`Speculative.compiled_law`](../Kuno/Samplers/Recovery.lean) gives the target token law for equal-total integer draft and target tables.

The default `compile` uses `Plan.fast`. The general `compileWith_decode` accepts every `Plan`. A [schedule](evaluation/schedules.md#archived-comparisons) can cache two scalar slots in R11 and R10 and borrow R14, R15, RBX and RBP for four more. R12 and R13 can hold a pointer and a length or two pointers. A nested loop may delay acquisition, change assignments and restore the enclosing allocation on normal exit. The compiler saves the caller's registers in the frame cells of the resident scalars. No additional stack space or frame words are required.

The [instruction selection passes](evaluation/schedules.md#archived-comparisons) can keep a buffer length in RDX alongside those two pointers. The entry has already copied the tape count to R8. `keepsLimit` checks which operations leave RDX intact. A wide multiply, division or generic checked memory access borrows RDX and reloads the bound before continuing. Every return still puts the exact cursor in RDX.

[Register scheduling](evaluation/schedules.md#archived-comparisons) uses the emitted fragments to check when RCX is free. Two consecutive products can pass the low half through RAX when the second product overwrites the same low slot and its other factor is independent of that slot. The [proof](../Kuno/Compiler/Instructions.lean) accounts for the first high-word assignment before evaluating the next factor. This path also preserves the full frame.

[Sampler analysis](evaluation/schedules.md#results) checks each candidate index before using it, including on rejected draws. It can drop the checks on both swaps in a paired shuffle. An inverse table loaded from a caller still needs a bounds check because the input signature does not relate the supplied total to the array length.

The pair theorem assumes positive bounds whose product fits in one word. The two compiled pair samplers can use different layouts and workspaces. Their common result includes `PairStart` on exhaustion. The separate-draw algorithm can exhaust at a different cursor and needs a different theorem. See [the four-bit example](language.md).

## Inspecting lowering overhead

The [lowering pass](../Kuno/Sampling/Lowering.lean) reserves three private slots shared across draw sites. Under the default `Plan.fast`, copying an accepted value into a source slot takes two moves. The table counts static x86-64 instructions and workspace words for the same four routines as [CompilerGate](../tests/CompilerGate.lean). These counts measure code size and storage. Runtime also depends on the paths taken and the selected schedule.

| Sampler | Handwritten word entry | Lowered entry | Frame words, handwritten → lowered |
|---|---:|---:|---:|
| Bounded integer | 51 | 53 | 8 → 8 |
| Independent pair | 101 | 105 | 11 → 11 |
| In-place shuffle | 103 | 105 | 12 → 13 |
| Geometric | 42 | 42 | 4 → 7 |

For a raw-word program such as `zeros`, `toEntry?` recovers the original four-word frame. To reproduce the counts, evaluate the following expressions. Each reports the instruction count and frame size for both entries.

```lean
import Kuno.Sampling
open Kuno.Lang Kuno.Compiler Kuno.Sampling.Examples
open scoped Kuno.Sampling

kuno sampler inPlace (n : Word) given 64 returns Sample(Word) where
  n ← uniform(n)
  return Sample(n)

def sizeOfCode {g : Shape} (e : Entry 64 g) : Nat × Nat :=
  ((compile "sample" e).countP (· matches .instr _), frameWords e)

#eval (sizeOfCode (Programs.below 64), sizeOfCode (inPlace.lower (some "Restart")))
#eval (sizeOfCode (Programs.separate 64), sizeOfCode draws.lower)
#eval (sizeOfCode (Programs.shuffle 64), sizeOfCode shufflePrefix.lower)
#eval (sizeOfCode Programs.geo, sizeOfCode zeros.lower)
```

## Calling from a System V x86-64 client

The generated leaf function takes `(uint64_t *frame, const uint64_t *tape, uint64_t count)` in RDI, RSI and RDX. The return is a two-word struct `{ uint64_t status, cursor; }` in RAX and RDX. The count and cursor measure words. The caller owns all memory and supplies the tape. RSP advances by eight on return, the direction flag stays clear and RBX, RBP and R12–R15 retain their initial values.

For `S` scalar slots and `B` buffers, allocate `frameWords f` writable words. Initialize the first `g.args` slots with arguments and zero the unused scalar slots to match `Lang.start`. All work cells must be mapped. The initial contents of outputs and spills are arbitrary.

| Word index | Contents |
|---|---|
| `0 .. S-1` | Arguments and local slots |
| `S + a` | Length of array `a` in words |
| `S + B + a` | Pointer to the first word of array `a` |
| `S + 2*B + 2*i` | Result or checkpoint field `i` |
| `S + 2*B + 2*i + 1` | Scratch for nested expressions |

**Choose the exit contract when compiling.** The default `Artifact.code` restores the final source values of all scalar slots, including on faults and short tapes. With `Artifact.scratchCode`, treat words `0 .. S-1` as private workspace after every exit. They may contain saved register values. Keep them out of any shared or serialized result and reinitialize them before the next `Lang.start` call. Read restart data from the returned checkpoint fields. Both contracts preserve the same status, payload, cursor, buffer effects, unread tape and System V guarantees.

Status 1 is division by zero, 2 is a zero trailing-count operand, 3 is an out-of-bounds access and 4 is a read-only store. Status 0 is reserved for fall-through. Result tags start at 5 in declaration order. Request tags follow the result tags. A sample can use every bit pattern, including all ones.

For `kuno_gen_mul`, allocate six words and set slots 0 and 1 to the bound and threshold. On the tape `[0, UINT64_MAX]` at bound 10 and threshold 6, the procedure consumes both words, returns status 5 and writes 9 to frame word 4. Status 6 means `Restart` with no fields. Only fields belonging to the returned tag are meaningful.

### Preconditions and trust

- The initial state is running at cursor zero. `Image` requires matching scalar, buffer and tape values, readable mapped cells, distinct live byte ranges, representable lengths and a valid return cell. The System V entry alignment and clear direction flag are required. The writable frame has room for `budget f.body` pairs of output and scratch cells.
- `TagsFit` requires at most `2^64 - 5` result and request tags in total. Kraken’s `WellFormedLayout` requires unique labels, positive instruction sizes and a total program size below `2^64`. Use distinct assembler symbols and encodable frame displacements when emitting text.
- The theorem is conditional on a terminating source execution. It does not prove termination, statistical correctness of arbitrary source algorithms, or that a client's random generator supplies independent uniform words. The finite distribution theorem explicitly assumes the iid tape model.
- The verified target is Kraken’s instruction semantics. Printing, instruction encoding, linking, hardware and the supplied random source are outside the Lean proof. Object emulation is an additional check. It supplies no native speed measurement.

## Reproduce the checks

```sh
./scripts/check.sh
# To regenerate just the assembly and rerun the differential tests
lake build CompilerTests
lake env lean --run tests/CompilerGate.lean
```

[CompilerGate](../tests/CompilerGate.lean) runs 655 comparisons. Ten entries use the original [three proved routines](../Kuno/X64/Kernels.lean) and [seven additional hand translations](../tests/KunoReference.S). Five more entries use those routines with caller-side thresholds, rank splitting or sequential calls on the unread suffix. The gate checks the complete decoded result and private slot contents against the source, then compares the projection exposed by the hand ABI. The [five library samplers](samplers/library-ports.md) add 358 calls checked against the source. Ten additional tests cover faults, nested spills, two buffers, short circuiting and shift distances 0 and 63.

The gate checks that every generated program admits a well-formed layout. It round-trips the default AT&T text through Kraken’s parser, emits the [plan catalog](evaluation/plans.md) and writes `kuno-compiled-x64.S`, `kuno-compiled.jsonl` and the C header `kuno-ports.h` under `.lake/build`. The default assembly exports 20 functions. Define `KUNO_TUNED` to include the [six hand-optimized entries](evaluation/kernels.md) when linking the [epoch client](samplers/shuffle.md). With Clang available, `check.sh` cross-assembles them and compiles the [epoch client](../clients/epoch.c) to x86-64 Linux objects.

The optional [byte-level check](../scripts/check-x64.py) enables the tuned entries and two additional test functions with `KUNO_TEST`, rejects unresolved text relocations and executes all 1,367 vectors using Unicorn. It requires Clang and a host that allows the emulator to allocate executable memory.

```sh
uv run --no-project --with unicorn==2.1.4 --with pyelftools==0.32 python scripts/check-x64.py
```
