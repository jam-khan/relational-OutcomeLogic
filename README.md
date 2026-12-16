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

Each module is one topic and reads top to bottom. `Set` and `Prob` have the same
shape: the outcome model, then assertions, the language, and what is specific to
the model.

```text
Algebra/      Outcome      outcome and iteration models, countable sums
              Semiring     summation semirings
              Weighted     weights over a semiring: monad, mass, limits, events, pushforward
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
              Cost         expected cost, potentials, almost-sure termination, cost contracts
              Reconstruction  almost-sure silent phases
Subsumption   OL, RHL and pRHL embeddings
Examples/     Semirings, Set/{Basics, Noninterference, Translation, Compiler},
              Probability/{Basics, Loops, RejectionSampling, Prefetching, Boundaries, Search,
              SpeculativeDecoding/, ParallelSampling/}
```

Imports go Algebra → Generic → {Set, Prob} → Subsumption → Examples. Set and Prob
do not import each other. The two case-study folders end in `Case.lean`, which
states the headline results and what is not modeled.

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
