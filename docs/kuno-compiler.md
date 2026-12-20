# Kuno Phase 5 — From a sampler to x86-64

[`compile`](../Kuno/Compiler/Emit.lean) translates a checked 64-bit [Kuno entry](kuno-language.md) into a Kraken x86-64 program. [`compile_decode`](../Kuno/Compiler/Decode.lean) proves that a caller recovers the source result from the return registers and final memory on each tape. See the [compiler backlog](kuno-compiler-backlog.md) for the next candidate optimizations.

[Phase 11](kuno-logic.md) combines this machine theorem with a distributional rewrite. [`modMultiply_compiled`](../Kuno/Schedule/Law.lean) gives each scheduled multiply-high implementation the full result distribution of the original modulo sampler at every iid buffer length.

For example, shuffling `[1,2,3]` on the one-word tape `[1]` commits a swap and runs out of input. The caller must see `Prefix(2)`, cursor 1 and array `[3,2,1]`. Restarting from the original array would lose a committed write.

```lean
import Kuno.Compiler.Law
import Kraken.X64.PrintATT
open Kuno.Lang.Programs Kuno.Compiler Kraken.X64

#guard (shuffle 64).run 64 [3] [1] #[#[1,2,3]] ==
  some ⟨.need "Prefix" [2], #[#[3,2,1]], 1⟩
#guard frameWords (shuffle 64) == 12
#eval IO.println (toATT (compile "example_mul" (mul 64)))
```

## What the proof covers

For every [lowering plan](kuno-plans.md) and every finite derivation `Exec f.body start finish`, a machine initialized according to `Input` reaches the caller’s return address under **every well-formed Kraken layout**. This includes every possible choice of undefined arithmetic flags. The result satisfies `Final`. With enough status codes for the signature, `decode` returns `some finish.result`. The proof uses the derivation directly, so the evaluator and executor step limits in the tests play no role.

| Proof | What it establishes |
|---|---|
| [Instruction rules](../Kuno/Compiler/Step.lean) | Split a program into fragments, resolve jumps using unique labels, and prove arithmetic, memory and return steps under Kraken’s `step1`. |
| [Memory](../Kuno/Compiler/Memory.lean) | Relate source slots, arrays, remaining tape and return address to individual little-endian cells. Preserve every byte outside permitted writes. |
| [Register allocation](../Kuno/Compiler/Allocation.lean) and [saved registers](../Kuno/Compiler/Bank.lean) | Keep up to six scalar values and a buffer descriptor in registers. Restore the frame on reallocation and the caller's registers on every exit. |
| [Expressions](../Kuno/Compiler/Expr.lean) | Prove when a right operand can stay in RCX, when an instruction can read a frame cell directly and when a spill is needed. Preserve earlier spills and output fields. |
| [Destinations](../Kuno/Compiler/Destination.lean) | Read a word directly into its assigned register and use that register for an in-place update only when it is the unique writable copy. |
| [Bounds facts](../Kuno/Compiler/Bounds.lean) and [instruction selection](../Kuno/Compiler/Select.lean) | Check loop invariants and binary-search midpoint bounds, remove redundant checks and reloads, and replace a scalar branch with conditional moves. |
| [Sampler arithmetic](../Kuno/Compiler/Range.lean) | Bound both words of a product, split a rank into two in-range indices, and prove that a divisor is nonzero before omitting its fault path. |
| [Draw and retry](../Kuno/Compiler/Draw.lean) | Forward the tape word to the multiplier and the low product to the rejection test. Prove the shared retry loop preserves the cursor and checkpoint on every read. |
| [Branch simplification](../Kuno/Compiler/Flow.lean) | Use known guards, omit jumps over empty alternatives and carry a computed threshold from a comparison to a subtraction. |
| [Control flow](../Kuno/Compiler/Control.lean) and [operations](../Kuno/Compiler/Operations.lean) | Implement comparisons, short circuiting, checked arithmetic, bounds, requests and all exits. |
| [`simulate`, `compileWith_spec` and `compile_correct`](../Kuno/Compiler/Correct.lean) | Induct on the source execution, including retries. A return inside a nested loop exits the whole procedure. |
| [`compileWith_decode`, `compile_decode` and `implements_of_run`](../Kuno/Compiler/Decode.lean) | Recover the exact tag, fields, cursor and arrays. [`Entry.exit_declared`](../Kuno/Lang/Run.lean) excludes fall-through and undeclared exits. |
| [`Artifact.scratch_correct`](../Kuno/Schedule/Program.lean) and [`place_correct`](../Kuno/Schedule/Dead.lean) | Discard dead scalar computations, share cells between disjoint lifetimes and omit final scalar stores when the caller keeps those cells private. Preserve the decoded result of the original entry on the same tape. |
| [`finite_correct` and `rank_fused`](../Kuno/Compiler/Law.lean) | Lift a total tape specification to the pRelOL finite law. The rank sampler and the division-eliminating rewrite compile to functions with the same decoded answer on every representable tape. |
| [`Speculative.compiled_law`](../Kuno/Compiler/Speculative.lean) | For equal-total integer draft and target tables, uniform input triples give the target token law under the generated call. |

The default `compile` uses `Plan.fast`. The general `compileWith_decode` accepts every `Plan`. A [schedule](kuno-schedules.md#phase-911-loop-optimizations) can cache two scalar slots in R11 and R10 and borrow R14, R15, RBX and RBP for four more. R12 and R13 can hold a pointer and a length or two pointers. A nested loop may delay acquisition, change assignments and restore the enclosing allocation on normal exit. The compiler saves the caller's registers in the frame cells of the resident scalars. No additional stack space or frame words are required.

The [instruction selection passes](kuno-schedules.md#phase-912-instruction-selection) can keep a buffer length in RDX alongside those two pointers. The entry has already copied the tape count to R8. `keepsLimit` checks which operations leave RDX intact. A wide multiply, division or generic checked memory access borrows RDX and reloads the bound before continuing. Every return still puts the exact cursor in RDX.

[Register scheduling](kuno-schedules.md#phase-913-register-allocation-and-scheduling) uses the emitted fragments to check when RCX is free. Two consecutive products can pass the low half through RAX when the second product overwrites the same low slot and its other factor is independent of that slot. The [proof](../Kuno/Compiler/Select.lean) accounts for the first high-word assignment before evaluating the next factor. This path also preserves the full frame.

[Sampler analysis](kuno-schedules.md#phase-914-sampler-optimizations) checks each candidate index before using it, including on rejected draws. It can drop the checks on both swaps in a paired shuffle. An inverse table loaded from a caller still needs a bounds check because the input signature does not relate the supplied total to the array length.

The pair theorem assumes positive bounds whose product fits in one word. The two compiled pair samplers can use different layouts and workspaces. Their common result includes `PairStart` on exhaustion. The separate-draw algorithm can exhaust at a different cursor and needs a different theorem. See [the four-bit example](kuno-language.md).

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
# To rerun just the differential tests and regenerate the assembly after building
lake env lean --run scripts/CompilerGate.lean
```

[CompilerGate](../scripts/CompilerGate.lean) runs 655 comparisons. Ten entries use the original [three proved routines](../Kuno/X64/Program.lean) and [seven additional hand translations](../scripts/KunoReference.S). Five more entries use those routines with caller-side thresholds, rank splitting or sequential calls on the unread suffix. The gate checks the complete decoded result and private slot contents against the source, then compares the projection exposed by the hand ABI. The [five library samplers](kuno-ports.md) add 358 calls checked against the source. Ten additional tests cover faults, nested spills, two buffers, short circuiting and shift distances 0 and 63.

The gate checks that every generated program admits a well-formed layout. It round-trips the default AT&T text through Kraken’s parser, emits the [plan catalog](kuno-plans.md) and writes `kuno-compiled-x64.S`, `kuno-compiled.jsonl` and the C header `kuno-ports.h` under `.lake/build`. The default assembly exports 20 functions. Define `KUNO_TUNED` to include the [six hand-optimized entries](kuno-tuning.md) when linking the [epoch client](kuno-shuffle.md). With Clang available, `check.sh` cross-assembles them and compiles the [epoch client](../clients/epoch.c) to x86-64 Linux objects.

The optional [byte-level check](../scripts/check-x64.py) enables the tuned entries and two additional test functions with `KUNO_TEST`, rejects unresolved text relocations and executes all 1,367 vectors using Unicorn. It requires Clang and a host that allows the emulator to allocate executable memory.

```sh
uv run --no-project --with unicorn==2.1.4 --with pyelftools==0.32 python scripts/check-x64.py
```
