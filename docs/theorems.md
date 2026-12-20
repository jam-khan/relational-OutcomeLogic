# Verified guarantees

These names resolve after `import Kuno`. The [documentation check](../tests/DocGate.lean) checks the declaration and its source file in Lean.

## Replacing one sampler with another

| Result | What to use it for |
|---|---|
| [`Kuno.Lang.Contract.equivalent_iff_transcript`](../Kuno/Lang/Distributions.lean) | Lift one-call equality to every bounded adaptive client with independent supplies. |
| [`Kuno.Lang.Contract.Equivalent.bind`](../Kuno/Rewrite.lean) | Run a continuation that sees only the public reply. |
| [`Kuno.Logic.ticket_eq`](../Kuno/Rewrite.lean) | Drop an independent nonempty ticket coordinate. |
| [`Kuno.Logic.Improves.trans`](../Kuno/Rewrite.lean) | Add expected word savings under one fixed contract. |
| [`Kuno.Logic.Proves.sound`](../Kuno/Logic.lean) | Export a relational proof as an equality of observed laws. |
| [`Kuno.Logic.proves_iff_transcript`](../Kuno/Completeness.lean) | Characterize derivability for unrestricted assertions by client indistinguishability. |
| [`RelOL.Generic.Derives.sound`](../Kuno/Core/Calculus.lean) | Interpret a command derivation in the outcome semantics. |
| [`RelOL.Generic.Derives.complete`](../Kuno/Completeness.lean) | Derive a valid semantic specification using arbitrary outcome assertions. |

## Sampling algorithms

| Result | Guarantee and assumptions |
|---|---|
| [`Kuno.UniformState.step`](../Kuno/Samplers/Recycling.lean) | Preserve uniformity of the residual conditional on the public history, including rejection. |
| [`Kuno.redraw_eq_iff`](../Kuno/Samplers/Recycling.lean) | Characterize exactly when redrawing the private integer preserves the joint law. |
| [`Kuno.Schedule.Pack.compiled_saving`](../Kuno/Samplers/Packing.lean) | Save one word on every admitted packed call while hiding the cursor. |
| [`Kuno.Shuffle.compiled`](../Kuno/Samplers/Shuffle.lean) | Give each permutation of positions equal weight under independent refill. |
| [`Kuno.Subset.compiled`](../Kuno/Samplers/Subset.lean) | Return a uniform unordered subset with reservoir sampling or Floyd’s algorithm. |
| [`Kuno.Subset.Partial.execute`](../Kuno/Samplers/Selection.lean) | Relate the shuffle suffix and cursor to the complementary reservoir on every tape. |
| [`Kuno.Subset.selected_compiled`](../Kuno/Samplers/Selection.lean) | Bound the selected workspace and connect scheduled scratch returns to the uniform set law. |
| [`Kuno.Subset.Bits.compiled`](../Kuno/Samplers/Bitmap.lean) | Use bitmap membership under the workspace and size assumptions. |
| [`Kuno.Lang.Programs.Weighted.Blocks.compiled`](../Kuno/Samplers/Weighted.lean) | Compress the lookup table while preserving finite requests and cursor when thresholds agree. |
| [`Kuno.Alias.compiled`](../Kuno/Samplers/Alias.lean) | Relate integer alias construction and scheduled lookup to the weighted index law. |
| [`Kuno.Speculative.ranked_compiled`](../Kuno/Samplers/Recovery.lean) | Preserve acceptance and token jointly when the proposal is private. |

## Compilation

| Result | Guarantee and assumptions |
|---|---|
| [`Kuno.Compiler.compileWith_decode`](../Kuno/Compiler.lean) | Decode each terminating source run under a valid layout, input and tag encoding. |
| [`Kuno.Schedule.Artifact.correct`](../Kuno/Schedule.lean) | Apply a checked schedule and keep the original calling convention. |
| [`Kuno.Schedule.Artifact.scratch_correct`](../Kuno/Schedule.lean) | Permit differences in private scalar slots while preserving decoded results. |
| [`Kuno.Schedule.Chain`](../Kuno/Schedule.lean) | Compose calls with different layouts and views under a common supply and budget. |
| [`Kuno.Schedule.Rule.compiled`](../Kuno/Schedule.lean) | Connect an observed finite-input law with the implementation of the replacement. |

The [compiler guide](compiler.md) describes the machine assumptions. A distributional rewrite can return different results on a fixed tape. Each compiled entry must still implement its own source for that tape.
