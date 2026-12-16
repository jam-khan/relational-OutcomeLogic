# Probabilistic Relational Outcome Logic

This Lean 4 library formalizes probabilistic Relational Outcome Logic (pRelOL).
The judgment `quad P k l Q` says that running two programs from any pair of
input outcomes satisfying `P` produces outcomes satisfying `Q`. In the `Set`
model, outcomes are sets of reachable states. In `Prob`, they are discrete
weights, so assertions can distinguish programs with the same possible results
but different probabilities.

The [theorem index](docs/theorem-index.md) links to the rules, examples and
[renames](docs/theorem-index.md#renames). The package is `RelationalOutcomeLogic`.
Most declarations live in `RelOL`, with unary Outcome Logic in `OL`.

## Build and check

With Lean managed by Elan, run these commands from the repository root.
The [toolchain](lean-toolchain) and [Lake manifest](lake-manifest.json) pin the
versions. Fetch the Mathlib cache on a fresh checkout.

```sh
lake exe cache get
./scripts/check.sh
```

`./scripts/check.sh` runs the same checks as CI. It verifies the import graph,
runs `lake build`, rejects `sorry` and `admit`, and allows only `propext`,
`Classical.choice` and `Quot.sound` as axioms. It also checks docstrings on
public library definitions, rules, characterizations and indexed theorems,
then asks Lean to resolve the indexed names and rename targets.

## A first proof

Import a single module for a focused development, or use
`import RelationalOutcomeLogic` for the whole library including examples.
Here both programs sample from the same Boolean kernel and the left program
negates its result. Starting from equal input weights, we couple each output
on the right with its negation on the left.

```lean
import RelationalOutcomeLogic.Prob.Language

open RelOL RelOL.Prob

example (k : Bool → Weight Bool) :
    quad (couple Eq) (fun b => pushforward Bool.not (k b)) k
      (couple (fun x y => x = !y)) := by
  apply quad_couple
  rintro b _ rfl
  exact Coupled.of_pushforward Bool.not rfl (fun _ _ => rfl)
```

`quad_couple` reduces the judgment to a coupling for each pair of related
inputs. `Coupled.of_pushforward` pairs a sample with a function of that sample.

## Worked examples

| Start here | What the proof shows |
| --- | --- |
| [Set basics](RelationalOutcomeLogic/Examples/Set/Basics.lean) | Split a nondeterministic choice and align two countdowns with different strides. |
| [Probability basics](RelationalOutcomeLogic/Examples/Probability/Basics.lean) | Refute an equality coupling of two coins using the mass of one event. |
| [Search](RelationalOutcomeLogic/Examples/Probability/Search.lean) | Early exit preserves the answer law. Reusing one random draw can change it. |
| [Rejection sampling](RelationalOutcomeLogic/Examples/Probability/RejectionSampling.lean) | A loop contract relates accepted values and budgets for the number of proposals. |
| [Prefetching](RelationalOutcomeLogic/Examples/Probability/Prefetching.lean) | Reconstruct the reference law through silent steps and retries. |
| [Speculative decoding](RelationalOutcomeLogic/Examples/Probability/SpeculativeDecoding/Case.lean) | Verify the output law and work budget, then see how packet sizes can reveal the draft model. |
| [Parallel sampling](RelationalOutcomeLogic/Examples/Probability/ParallelSampling/Case.lean) | Prove the population law and expected work for launch-order collection. Committing in completion order can bias the answer. |

In the two larger studies, `Case.lean` summarizes the results and assumptions.
Read `Programs`, `Spec` and `Proof` for the derivation, then `Faults` for checked
counterexamples. Speculative decoding starts with `Sampler` and develops
the acceptance and emission laws in `RoundLaw`.

## Layout

`Algebra` supports the generic rules. `Set` and `Prob` each instantiate those
rules without importing one another. `Subsumption` connects the models to
other logics. Only examples and the root module can import examples.

```text
Algebra/      Outcome      outcome and iteration models, countable sums
              Semiring     summation semirings
              Weighted     semiring weights, monad laws, mass, limits, events, pushforward
              Coupling     couplings of weights
              Instances    reachability, probability, counting, tropical, languages
Generic/      Assertions   relational assertions, ⊕
              Rules        the judgment, structural rules, finite cases
              Loops        loop semantics, the outcome-family rule, bounded recursion
              Language     commands and their rules
              Coupling     couplings as assertions, pRHL
              Refutation   falsification, denial, mass-deficit and bug certificates
              Reconstruction  lifted assertions, ranked observation
              Asynchronous    asynchronous and synchronous loop couplings
Set/          Model        powerset outcomes, sets as Boolean weights, exceptions
              Assertions   atoms and couplings
              Language     commands, the judgment notation, `symexec`
              Rules        Set-only rules, coupling rules, asynchronous loops
              Metatheory   failure modes, certificates, completeness of sequencing
Prob/         Model        probability weights, expectation, restriction
              Assertions   mass and expectation, couplings, limit closure
              Language     sampling, normalization, one-sided rules
              Cost         expected cost, potential bounds and equalities, termination, CostQuad
              Reconstruction  almost-sure silent phases
Subsumption   OL, RHL and pRHL embeddings
Examples/     Semirings, Set/{Basics, Noninterference, Translation, Compiler},
              Probability/{Basics, Loops, RejectionSampling, Prefetching, Boundaries, Search,
              SpeculativeDecoding/, ParallelSampling/}
```

## Scope

- Scalar models use total semirings with a chosen summation. Loop rules need
  complete lattices and increasing sequential limits. They do not require
  preservation of arbitrary directed suprema.
- A weight is a function with no countable-support field. Probability uses
  `ℝ≥0∞`. Normalized commands preserve subprobability. Generic addition can
  exceed mass one.
- Asynchronous couplings decrease a natural-number rank on unilateral steps.
  For probabilistic reconstruction, `quad_reconstruct_while_probabilistic`
  allows silent phases that terminate almost surely.
- `CostQuad` accounts for modeled operations. Loop costs include work on
  nonterminating executions. Physical runtime requires a separate model.
- Finite-event refutation certificates need a strict gap in the scalar order.
- The library omits partial addition, mixed probabilistic and demonic choice,
  continuous distributions and infinite traces.
