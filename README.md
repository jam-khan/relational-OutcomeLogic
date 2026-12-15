# Probabilistic Relational Outcome Logic

A Lean 4 mechanization of probabilistic Relational Outcome Logic (pRelOL).

A quadruple `⟨R⟩ c ∼ c' ⟨S⟩` relates two programs over an outcome model:
sets for nondeterminism, weights for probability, counting, cost, or traces.
The same judgment proves relational specifications, such as couplings,
refinement, and noninterference, and refutes them with checked certificates.
The library is generic over the outcome model. Reachability (`Set`) and
probability (`Prob`) are its two main instances.

Lean namespace: `RelOL`. Package and import prefix: `RelationalOutcomeLogic`.

## Build and check

```sh
lake exe cache get
lake build
./scripts/check.sh
```

`check.sh` is the CI gate. It checks the module layering, builds everything,
rejects `sorry`/`admit`, allows only the standard axioms (`propext`,
`Classical.choice`, `Quot.sound`), and checks that every name in the theorem
index exists.

## Layout

| Directory | Contents |
| --- | --- |
| `Algebra/` | Outcome and iteration models, summation semirings, weights, couplings, instances |
| `Generic/` | Assertions, judgment, rules, couplings (pRHL), refutation, loops |
| `Set/` | Reachability instance: language, rules, couplings, metatheory |
| `Prob/` | Probability instance: sampling, mass and expectation, termination, cost, observation |
| `Subsumption/` | Embeddings of OL, RHL, and pRHL |
| `Bridges/` | Agreement of `Set`/`Prob` with the generic layer (to be removed) |
| `Tactic/` | `symexec` |
| `Examples/` | Small examples and case studies: search, speculative decoding, parallel sampling |

Imports go Algebra → Generic → {Set, Prob} → Subsumption → Examples.

The [theorem index](docs/theorem-index.md) lists the headline declarations by
module.

## Scope

- Weights form total semirings with a chosen summation. Loops need a complete
  lattice and increasing sequential limits; this is not full directed-set
  Scott continuity.
- Probability weights live in `ℝ≥0∞`. The `Prob` language checks normalized
  sampling and proves subprobability; generic addition can exceed mass one.
- Generic weights are arbitrary functions, with no countable-support field.
- Not covered: partial addition, mixed probabilistic and demonic choice,
  continuous distributions, infinite traces.
- Asynchronous loop rules need a natural-number rank that every unilateral
  step decreases. In `Prob`, the reconstruction rule
  `quad_reconstruct_while_probabilistic` replaces the rank by almost-sure
  termination of silent phases.
- Finite-event refutation certificates need a strict gap in the scalar order.
