# What a Kuno rewrite must prove

**The public contract is equality of observed distributions.** A proof can establish the equality directly, construct a coupling, or use pRelOL and apply soundness. Kuno keeps the existing weighted semantics and Kraken compiler.

## Using the interface

Choose the admissible inputs and the public result in a [contract](contracts.md). For each permitted store and randomness supply, `I.Equivalent a b` compares the two exit laws after applying `I.observe`. It includes the probability of termination. For programs with different input representations, compare the two projected laws with their respective input encodings.

[`Kuno.Rewrite`](../Kuno/Rewrite.lean) supports the following steps.

- Compose replacements under a fixed contract with `trans`. Apply `map` to hide more fields or `bind` to feed the reply to a randomized continuation. The continuation receives only the public reply.
- Use `transcript` for bounded adaptive callers with independent supplies. Carry a separate invariant if later requests use hidden randomness from an earlier call.
- Use `reindex` for a permutation of uniform tickets and `ticket_eq` to discard an independent nonempty coordinate. `Equivalent.ofCoupling` accepts a joint distribution whose paired replies agree.
- For a word saving, prove `Improves` with a normalized source and finite expected cost. `Improves.ofCoupling` turns a pathwise cursor bound into an expected saving. `Improves.trans` adds savings.

For example, drawing a ticket below $md$ and dividing by $d$ gives the same label distribution as drawing below $m$. The remainder is the discarded coordinate.

```lean
import Kuno.Rewrite
open Kuno.Logic RelOL.Prob

example (m d : ℕ) (hd : 0 < d) (label : ℕ → ℕ) :
    pushforward (fun i : Fin (m * d) => label (i.val / d)) (flat _) =
      pushforward (fun j : Fin m => label j) (flat _) := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact ticket_eq (C := Fin d) finProdFinEquiv.symm (fun _ => rfl)
```

Moving from accepted tickets to [finite weighted calls](../Kuno/Samplers/Weighted.lean) still requires equal rejection probabilities when refill requests are visible. With independent unlimited refill and a private cursor, `fresh_equivalent_of_law` needs only valid tables and the ticket equality.

[`Rule.ofEquivalent`](../Kuno/Schedule.lean) exports the finite cases to the scheduler with the same input restrictions. A [pRelOL proof](logic.md) reaches this interface through `Proves.sound`. A scheduled implementation must still meet the compiler’s per-tape guarantee. The [checks](../tests/DerivationGate.lean) exercise both routes and reject word packing with a public cursor or an undersized buffer.

## Why this interface

In the [four ticket comparisons](evaluation/proof-study.md), pRelOL saved three theorem lines across four rewrites. The equational prototype required another certificate language for almost the same local obligations. It remains in the benchmark. We also tested a loop in which the caller’s earlier replies determine how the sampler uses future randomness.

### Recycling across requests

The [reference and optimized loops](../bench/proofs/ProofStudy/Reservoir.lean) return a history of replies including rejections, plus the remaining range size. The caller can stop, change the next bound or replenish the range. The reference draws a fresh uniform integer for each request. The optimized loop retains a private integer and appends an independent digit in a caller-chosen radix. Radix one adds no randomness.

For instance, start with 14 tickets and ask for four choices. Twelve tickets succeed, leaving three possible residuals per choice. Two tickets reject. The example asks for three choices after success, with no refill. After rejection it appends a random byte to the two remaining possibilities and asks for five choices from a range of 512.

**Both proofs establish a joint law.** At exit, the optimized state has the reference history and size distribution followed by a uniform private draw in that size. The private integer is uniform conditional on the entire public history. Projecting it away gives the same visible transcript for positive initial size. A finite request budget guarantees termination with probability one. For an unrestricted policy the equality compares exit subdistributions, allowing divergence.

**Checking individual replies misses a bug.** Take a uniform integer below four and request two bits. Copying the first bit into the reservoir gives each reply the correct marginal. Correct recycling produces the ordered pair `(0, 1)` with positive probability. Copying makes it impossible. Lean proves both marginal equalities and separates the joint laws.

### What the two proofs cost

Direct Lean uses the existing semantic theorem `bind_loopSem_reconstruction`. The pRelOL proof sequences two `lifted_act` derivations and uses a new rule derived from `while_closed`, then applies soundness. The [audit](../bench/proofs/CheckProofs.lean) requires both proofs to establish the same goal using the same guard, growth and splitting lemmas. It excludes pRelOL derivations from the direct route and the semantic loop theorem and completeness from the relational route.

| Measured declarations | Theorem lines | Proof nodes | Median kernel ms |
|---|---:|---:|---:|
| Direct loop proof | 8 | 303 | 0.447 |
| pRelOL loop proof and interpretation | 5 | 273 | 0.708 |
| New reusable pRelOL loop rule | 24 | 934 | 0.785 |
| pRelOL including the new rule | 29 | 1,207 | 1.494 |
| Shared support, guard and two steps | 32 | 1,917 | 1.663 |
| Shared progress, visible transcript and termination | 47 | 2,030 | 1.677 |
| Shared counterexample | 12 | 461 | 1.488 |

These are incremental costs given the existing library. Reusing the new rule saves three local lines. Both methods still need the same conditional uniformity argument. This evidence supports letting the author choose the proof method. We replaced redundant ticket derivations in [recovery](../Kuno/Samplers/Recovery.lean) and [shuffle](../Kuno/Samplers/Shuffle.lean) with `reindex`. The rank exchange, paired draws and retry loop retain their relational proofs.

The stateful comparison uses mathematical integers and probabilistic commands. It does not cover machine overflow, compilation of this loop or sampler speed. The four earlier comparisons retain their machine contracts.

## Reproduction

```sh
python3 bench/proofs/run.py --reservoir --check
python3 bench/proofs/run.py --reservoir --report bench/results/reservoir-proofs
python3 bench/proofs/run.py --reservoir --output .lake/build/reservoir-proofs
```

The archive uses the sources at `4c184e4`. The reorganized checkout has a different fingerprint. The [recorded run](../bench/results/reservoir-proofs/run.json) uses Lean 4.37.0 on Darwin arm64. After one warmup, 39 rounds rotate over 13 declarations. The [summary](../bench/results/reservoir-proofs/summary.csv) reports medians and quartiles of per-round sums. The [counting method](evaluation/proof-study.md#reproduction) excludes imports, elaboration, tactic search and previously checked dependencies. These measurements do not estimate author effort or agent tokens.
