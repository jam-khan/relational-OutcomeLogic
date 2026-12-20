# Kuno Phase 11 — Proving sampler optimizations

A sampler optimization can change the output on one tape and preserve the distribution even when a caller counts every word. The proof must explain which random inputs correspond, why the observable exits match and whether the optimized code consumes less randomness.

Use `import Kuno.Rewrite` for the [public contract and composition rules](kuno-proof-interface.md). `import Kuno.Logic` adds the pRelOL source rules and metatheory. `import Kuno` includes scheduling and machine proofs.

## Example 1. Replace remainder with multiply-high

The [two bounded samplers](../Kuno/Lang/Programs.lean) receive a positive bound $n$ and a threshold $r = 2^w \bmod n$. Let $M = 2^w$. Each trial consumes one independent uniform word $x$.

| Program | Retry when | Otherwise return |
|---|---|---|
| `mod` | $x < r$ | $x \bmod n$ |
| `mul` | $xn \bmod M < r$ | $\lfloor xn/M \rfloor$ |

Both reject exactly $r$ words. For each value below $n$, both accept exactly $\lfloor M/n \rfloor$ words. The [counting proof](../Kuno/Logic/Trial.lean) therefore couples the trials on the same rejection decision or the same accepted value. It does this by conditioning on the decision, without constructing a permutation of all $2^{64}$ words.

The [program proof](../Kuno/Logic/ModMul.lean) uses that coupling in two ways. A finite buffer starts with a pair of related tapes. A fresh call couples one read from each program at every trial. Rejection restores the relation on the remaining inputs. Success and exhaustion give equal exit records, including the cursor.

```lean
import Kuno.Schedule.Law
open Kuno.Lang Kuno.Lang.Programs Kuno.Logic

example (s : Store 64 drawSig) (h : ModMul.Valid s) (k : Nat) :
    finiteLaw (mod 64).body s k = finiteLaw (mul 64).body s k :=
  ModMul.law s (.finite k) h

#guard (mod 4).run 32 [3,1] [1] == some ⟨.done "Sample" [1], #[], 1⟩
#guard (mul 4).run 32 [3,1] [1] == some ⟨.done "Sample" [0], #[], 1⟩
```

The example shows the limit of the theorem. A caller that supplies a specific tape can distinguish the programs. A caller that sees the cursor under iid input cannot. This rewrite removes a division on acceptance and preserves the word-count distribution. It makes no claim about elapsed time.

[`modMultiply_compiled`](../Kuno/Schedule/Law.lean) connects this proof to Kraken. Each unsuccessful trial consumes a word or exits on an empty tape, so [`target_total`](../Kuno/Logic/ModMul.lean) discharges the finite-tape termination obligation. For any verified schedule of the multiply-high entry, the decoded answers have the original modulo entry’s law at every iid capacity. The machine part quantifies over [valid calls and well-formed layouts](kuno-compiler.md).

## Proof rules

[Phase 10](kuno-observations.md) defines the observation contract $I$. A statement alignment is a pRelOL derivation between the [structural interpretations](../Kuno/Lang/Semantics.lean) of two Kuno programs. The precondition and postcondition assert the existence of a joint distribution supported on the specified state relation.

$$
\frac{\{R\}\;P_1 \sim Q_1\;\{S\} \qquad \{S\}\;P_2 \sim Q_2\;\{T\}}
     {\{R\}\;P_1\mathbin{;}P_2 \sim Q_1\mathbin{;}Q_2\;\{T\}}
\quad \text{Seq}
$$

The intermediate relation $S$ must describe enough of both states for the suffixes, including any unread input that they can use. Hiding a cursor at the entry boundary gives no general permission to forget it inside a sequence.

| Rule | Local proof obligation |
|---|---|
| [`Align.update`](../Kuno/Logic/Rules.lean) | Substitute the two deterministic blocks into the postcondition. They can have different lengths. |
| [`Align.draw`](../Kuno/Logic/Rules.lean), [`Align.fuse`](../Kuno/Logic/Draw.lean) | Couple two live reads, or justify two reads against one by a permutation of word pairs. |
| [`inputs_iid`, `inputs_pair`](../Kuno/Logic/Draw.lean) | Lift a trial coupling to a buffer, or permute just its first two words. |
| [`Align.branch`, `Align.loop`, `Align.retry`](../Kuno/Logic/Rules.lean) | Synchronize guards. For retry, restore the invariant on rejection and establish the exit relation on every other path. |
| [`Claim.of_align`](../Kuno/Logic/Judgment.lean) | Supply the input coupling, align the statements and establish the relation on exit records. |
| [`Rule.ofEquivalent`, `Rule.ofProof`](../Kuno/Schedule/Law.lean) | Export the finite fragment of an observed equality or pRelOL proof to the scheduler with the same input restrictions. |

[`Proves.sound`](../Kuno/Logic/Judgment.lean) turns these derivations into equality of observable subdistributions. [`proves_iff_transcript`](../Kuno/Logic/Completeness.lean) also gives the converse for every bounded adaptive client admitted by the contract. The converse uses [conditional sampling](../RelationalOutcomeLogic/Prob/Observation.lean) and pRelOL’s relative completeness for unrestricted assertions. It says nothing about automatic proof search or completeness of the smaller set of convenient rules in the table.

## Example 2. Pack two draws into one

[`Pack.derivation`](../Kuno/Schedule/Pack.lean) proves joint equality of the returned pair and memory with cursors two and one respectively. It admits fresh draws and independent buffers of at least two words. A one-word buffer exposes a different checkpoint. A caller must be unable to inspect the cursor or reuse the remaining tape.

[`Improves.ofCoupling`](../Kuno/Rewrite.lean) converts a cursor inequality in a coupling into an expected saving. [`Improves.of_claim`](../Kuno/Logic/Judgment.lean) supplies the coupling from a pRelOL proof. Both require a normalized source law with finite expected word consumption. The target inherits both properties. Consecutive improvements under the same contract add their savings.

For finite buffers, [`Artifact.compiledImprovement`](../Kuno/Schedule/Law.lean) transfers the same bound to the cursor in the decoded machine answer. [`Pack.compiled_saving`](../Kuno/Schedule/Pack.lean) applies it to the packed pair. The wrapper must keep that cursor private. The bound counts words consumed, so it does not predict execution time or the cost of filling a buffer in advance.

For a client that stops early, the saving scales with the expected number of calls it issues. [The adaptive theorem](../Kuno/Logic/Adaptive.lean) applies even after scheduling the packed entry.

```lean
import Kuno.Logic.Adaptive
import Kuno.Schedule.Pack
open Kuno.Logic Kuno.Schedule Kuno.Schedule.Pack

example (a : Artifact packed) (client : contract.Client) (n : Nat) :
    expectedWords a.entry.body client n [] + expectedCalls original.body client n [] ≤
      expectedWords original.body client n [] := by
  simpa only [one_mul] using (a.preserves improves).adaptive client n []
```

## Private randomness and refill

Two [kernel rules](../Kuno/Logic/Kernels.lean) cover situations where the source of randomness has its own contract.

- **Recycle a residual.** [`redraw_eq_iff`](../Kuno/Recycle.lean) proves that a fresh redraw preserves the joint history and residual law exactly when the residual is uniform conditional on each history. `reuse_after_split` eliminates the redraw after either acceptance or rejection. Knowing the marginal distribution alone is insufficient.
- **Batch two bounded draws.** `batch` uses pRelOL’s costed kernels. When the positive bounds have product at most the radix, unlimited independent refill gives strict expected savings through any common continuation with finite expected charge. The [four-bit counterexample](kuno.md) explains why this argument cannot authorize arbitrary finite buffers.

The kernel rules leave the concrete refill provider and machine implementation to a separate proof. The two checked entry rewrites above use the [finite-buffer compiler interface](kuno-schedules.md#changing-the-randomness-contract).

[Phase 12](kuno-rewrites.md) derives a finite ticket compression rule and applies it to ranked speculative recovery and weighted inverse tables.

## Checks

Run `./scripts/check.sh`. The [derivation audit](../scripts/DerivationGate.lean) checks that the packing, bounded-integer and recycling derivations use the advertised rules and avoid semantic completeness. It also checks that a one-word buffer invalidates packing and that a public copy of a fair bit invalidates recycling. The [source checks](../scripts/LanguageGate.lean) compare full exit counts for all 15 positive four-bit bounds at capacities zero through two. They include a deliberately invalid threshold and a replay counterexample.
