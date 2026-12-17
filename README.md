# Probabilistic Relational Outcome Logic

This Lean 4 library formalizes probabilistic Relational Outcome Logic (pRelOL).
The judgment `quad P k l Q` says that running two programs from any pair of
input outcomes satisfying `P` produces outcomes satisfying `Q`. In the `Set`
model, outcomes are sets of reachable states. In `Prob`, they are discrete
weights, so assertions can distinguish programs with the same possible results
but different probabilities.

Read the [proof walkthrough](docs/walkthrough.md) to follow a goal from the
first tactic to a checked result. The [ML systems examples](docs/walkthrough.md#ml-systems)
compare training and inference policies under different observations. The
[theorem index](docs/theorem-index.md) links to the rules, examples and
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
`Classical.choice` and `Quot.sound` as axioms. It also checks the proof
dependencies of selected derivations, exercises the tactics, verifies public
docstrings and resolves indexed names and rename targets.

## A first proof

Import a single module for a focused development, or use
`import RelationalOutcomeLogic` for the whole library including examples.
Here both programs sample from the same Boolean kernel and the left program
negates its result. Starting from equal input weights, we couple each output
on the right with its negation on the left.

```lean
import RelationalOutcomeLogic.Tactics

namespace RelOL.Prob

theorem negate_sample (k : Bool → Weight Bool) :
    Generic.Derives (couple Eq)
      (.seq (.act k) (.assign Bool.not))
      (.seq (.act k) (.assign id))
      (couple (fun x y => x = !y)) := by
  rol_step
  rol_sample fun a b hab => by
    subst b
    exact (Coupled.refl (k a)).mono fun _ _ h => congrArg Bool.not h

example (k : Bool → Weight Bool) :
    quad (couple Eq)
      (sem (.seq (.act k) (.assign Bool.not)))
      (sem (.seq (.act k) (.assign id)))
      (couple (fun x y => x = !y)) :=
  (negate_sample k).sound

end RelOL.Prob
```

`rol_step` works backward through the two final assignments. It infers that
the sampled values must have equal negations. `rol_sample` supplies the joint
that draws the same value on both sides. The last line uses soundness to
obtain the semantic contract.

## Proof system

[`Generic.Derives P c d Q`](RelationalOutcomeLogic/Generic/ProofSystem.lean)
is an inductive judgment over two commands. For any outcome model with an
iteration model, [`Generic.derives_iff_quad`](RelationalOutcomeLogic/Generic/Completeness.lean)
establishes

```text
Derives P c d Q ↔ quad P (sem c) (sem d) Q
```

`Derives.sound` proves the forward direction. `Derives.complete` proves the
reverse by deriving exact runs, pairing them and weakening the result.
Completeness is **relative to semantic assertions**. Assertions may be arbitrary
Lean predicates on outcomes. The final entailment can carry the full mathematical
difficulty of the specification. The theorem gives no bound on proof search.

`Derives.seq_iff` guarantees an intermediate assertion at each paired sequence.
The [Set counterexample](RelationalOutcomeLogic/Set/Metatheory.lean)
`derives_seq_couple_incomplete` shows that requiring a single coupling as the
intermediate assertion can prevent such a decomposition.

| Kind | How to use it |
| --- | --- |
| Core rules | Use the constructors of `Derives`. For example, `seq` threads an intermediate assertion, `while_fam` checks each round and the sum of its exits, and `fuel` transfers an `oplus Q rtop` witness from bounded unfoldings. |
| Derived rules | Build another `Derives` proof. Examples include `ite`, `act_left`, `choice_left_exact`, `couple_act`, `couple_set_act`, `lifted_act`, `split_set` and `split_weights`. |
| Semantic extensions | Use a separate validity theorem. Examples include `quad_couple_while_async` for schedules, `quad_reconstruct_while_ranked` and `quad_reconstruct_while_probabilistic` for observers, and `prhl_while_left` for lossless loops. `CostQuad.of_derivation` adds potential bounds to a derivation. |

When commands have different shapes, `pair` combines two independent proofs
from exact inputs to exact outputs. For example, `choice_left_exact` adds the
two left outputs while keeping one copy of the right input. Duplicating that
input would change its mass in the weighted model.

## Building proofs with the rules

Import [`RelationalOutcomeLogic.Tactics`](RelationalOutcomeLogic/Tactics.lean)
for both models. Use the `RelOL.Prob` namespace for weighted examples to keep
the two meanings of `couple` distinct. The tactics do not import completeness.

| Tactic | Role |
| --- | --- |
| `rol_step` | Apply one rule based on the commands and assertions. |
| `rol` | Repeat rule applications and try to solve the resulting side conditions. |
| `rol_vcg` | Generate conditions for `Derives`, `quad`, `quadSem` and `CostQuad`. On unmatched loop-free commands it computes the two fragments independently. |
| `rol_quad` | Take one kernel, transformer or cost rule and simplify its local obligations. |
| `rol_compute` | Go directly to the obligations on the two computed kernels. |
| `symexec [defs]` | Simplify semantic goals about concrete stores or weighted outcomes. |
| `rol_seq I` | Supply an intermediate assertion when the suffix needs a hint. |
| `rol_sample proof` | Supply a statewise coupling for a pair of samples. |
| `rol_rnd e` | Pair draws with a bijection. Prove that weights match and the outputs are related on the support. |
| `rol_assign` | Substitute both assignments into a strong or weak postcondition and simplify store reads. |
| `rol_frame L R` | Keep a common conjunct using the two finite write sets. |
| `rol_modifies`, `rol_stable` | Check a command's writes and the independence of a framed predicate. |
| `rol_while active exits` | Give the two indexed families. Prove the guard conditions, body and any unresolved exit sum. |
| `rol_fuel n m` | Transfer an underapproximation from two finite unfoldings. |
| `rol_entail` | Solve structural implications between assertions. |
| `rol_support [defs]` | Simplify guards on restricted, scaled, summed or mapped inputs. |
| `rol_normalize [defs]` | Simplify local outcome algebra, masses and expectations. |
| `rol_num` | Check closed arithmetic on finite `ℝ≥0∞` values, including ratios and powers. |
| `rol_converges` | Combine closure rules and reduce named totals to equalities or budget inequalities. |

Use `both P Q` for two facts about the same outcomes and `oplus P Q` for two
additive pieces. `existsA` hides a shared witness. `onSupport` bounds every
reachable state. `Prob.expectationLe` bounds terminal expectations separately
on each side. Its bounds scale with the weights.

When each side has its own support invariant, `Derives.while_support` splits
both inputs by their guards. The guards can disagree. For a synchronized
probability loop, `Derives.couple_while` needs guard
agreement and a derivation for the body. For loops with different stopping
times, `Derives.while_ranked` verifies a proposed output law using a local
recurrence and a strictly decreasing natural number. The family rule also
works for unbounded retries.

[The derivation check](scripts/DerivationGate.lean) follows the Lean dependencies
of 27 example proofs, including their helper lemmas. It rejects
dependencies on the completeness module, `Derives.sound`, `sem`, `loopSem` and
`loopIter`. The examples use soundness afterwards to expose semantic contracts.

### Generating verification conditions

`rol_vcg` uses [execution certificates](RelationalOutcomeLogic/Generic/Execution.lean)
to handle different command shapes. For coupling goals it suffices to check
the results on related states. The [grammar example](RelationalOutcomeLogic/Examples/Probability/SpeculativeDecoding/Structured.lean)
reduces a direct sample against a sample followed by a conditional to an
equality of weights. The remaining proof splits the input by the guard.

For synchronized probability loops, give the relation at the guard test.
Here equality suffices even though the precondition also bounds the counter.

```lean
import RelationalOutcomeLogic.Tactics
open RelOL

example :
    Generic.Derives (Generic.couple (fun a b : ℕ => a = b ∧ a ≤ 10) : Prob.RAssn ℕ ℕ)
      (.while (· > 0) (.assign (· - 1))) (.while (· > 0) (.assign (· - 1)))
      (Generic.couple fun a b => a = 0 ∧ b = 0) := by
  rol_vcg (invariant := Eq)
```

For the family rule use `rol_vcg (active := φ) (exits := ψ)`. The tactic
checks the body and tries the closure rules. Any remaining guard, coupling
or convergence goals need proofs. Use `rol_seq` to separate multiple loops.
`relol`, `relol_step` and `relol_vcg` are the long spellings.

### Proofs about kernels

A sampler may take a history and return a trace. Use `Generic.quad` when the
output types change. For `lifted B` the right input is reconstructed from the
left by `B`. In this example the proof reduces to one equation for each
Boolean input. The output type is a natural number.

```lean
import RelationalOutcomeLogic.Tactics
open RelOL

example (B : Bool → Weight Unit) (f : Bool → Weight ℕ) (g : Unit → Weight ℕ)
    (step : ∀ b, Weight.bind (B b) g = f b) :
    Generic.quad (Generic.lifted B) f g (Generic.lifted Weight.pure) := by
  rol_vcg
```

[Parallel sampling](RelationalOutcomeLogic/Examples/Probability/ParallelSampling/Proof.lean)
uses both proof styles. `accounting_derivation` verifies the two loops as
commands. `run_quad` uses a ranked observation to relate the entire output
laws. The [walkthrough](docs/walkthrough.md#parallel-sampling) explains where
the two facts meet.

### Loop exits

[`Admissible P`](RelationalOutcomeLogic/Generic/Loops.lean) preserves `P` at
the supremum of an increasing sequence. `SumClosed P` preserves it when adding
fresh exit pieces. A fixed upper bound on expectation is admissible. Adding
two pieces with budget one each can cost two. The [unit-mass example](RelationalOutcomeLogic/Examples/Probability/Boundaries.lean)
proves that repeating a unit exit at every round gives infinite total mass.

`Derives.while_closed` infers sum closure for constant exit assertions such as
couplings, support conditions, reconstruction laws and their conjunctions.
For indexed exits, `rol_while` tries `rol_converges` automatically. Exact
outcomes, masses, expectation budgets and mismatch budgets accumulate by
summation. A named target can still require a mathematical proof of the sum.

### Framing variables

The [frame rule](RelationalOutcomeLogic/Set/Frame.lean) checks each command's
writes and keeps facts about untouched variables. For instance, each program
updates a different counter and preserves its owner.

```lean
import RelationalOutcomeLogic.Tactics
open RelOL

example : Generic.Derives ⌈x = y' ∧ owner = owner'⌉
    (x ::= x + 1) (y ::= y + 1) ⌈x = y' ∧ owner = owner'⌉ := by
  rol_frame {"x"} {"y"}
  rol_assign
```

The preimage `⌈x = y'⌉[x ↦ x + 1 | y ↦ y + 2]` evaluates each expression in
its own original store. Weak atoms use `⌈…⌉ʷ`. For an arbitrary kernel, prove
the write bound on all possible outputs. A spliced predicate may require a
separate proof that the writes preserve it.

### Samples and failure events

[`Cmd.draw`](RelationalOutcomeLogic/Prob/Sampling.lean) draws a value and
updates a store. `Derives.rnd_map` accepts a weight-preserving bijection chosen
from related stores. `Derives.swap_samples` reorders independent draws when
the resulting stores are related for every supported pair of values.

[`approxCouple δ R`](RelationalOutcomeLogic/Prob/Approximate.lean) requires
exact marginals and at most δ joint mass outside `R`. Zero recovers exact
coupling. `Derives.up_to_bad` charges a left failure event for violations of
`R`. `Derives.event_gap` then bounds the probability difference for any two
events that agree on related outputs. Under lossless sampling, a local error
ε adds at most ε for subprobability inputs and scales by mass for raw weights.

In the [duplicate-delivery model](RelationalOutcomeLogic/Examples/Probability/ParallelSampling/Faults.lean),
the second result is replaced by the first with probability δ. For independent
Boolean draws with success probability θ, every event changes in probability
by at most `2δθ(1 − θ)`. The event that the two results differ attains this
bound. With θ and δ both 1/2, its probability falls from 1/2 to 1/4.

## Refuting a judgment

[`Generic.not_derives_iff`](RelationalOutcomeLogic/Generic/Completeness.lean)
gives a counterexample for every underivable judgment. There is a pair of inputs
satisfying the precondition from which the rules derive the negated postcondition.
This is a theorem about derivability. A tactic timeout gives no such evidence.

For a coupling, a `MassDeficitCert` exhibits finite events `A` and `B`. Every
allowed match for a state in `A` lies in `B`, yet `μ(A) > ν(B)`. For example,
when matching a fair coin to a coin biased toward true along equality, take
`A = B = {false}`. The left mass is 1/2 and the right mass is 1/4.

The [weighted Hall theorem](RelationalOutcomeLogic/Prob/FiniteCoupling.lean)
proves that these certificates are complete under the following hypotheses.

| Outcomes | Evidence that a coupling fails |
| --- | --- |
| Probability distributions on finite state spaces | One forward `MassDeficitCert` for the original relation. |
| Finite-support probabilities on arbitrary state spaces | One forward certificate after removing edges incident to a zero weight. |
| Arbitrary finite-support weights in `ℝ≥0∞` | A certificate in either direction on the restricted relation. |

For commands with finite state spaces and probability outputs on related inputs,
[`not_derives_couple_iff_bugCert`](RelationalOutcomeLogic/Expressivity.lean)
adds a related input pair to the certificate. The
[examples](RelationalOutcomeLogic/Examples/Expressivity.lean) show why
divergence can require a reverse certificate and why infinitely many
zero-weight neighbors can defeat an unrestricted finite cover.

## Running finite programs and checking witnesses

[`Prob.Finite.Program`](RelationalOutcomeLogic/Prob/Finite.lean) uses finite
state spaces, Boolean guards and exact nonnegative rational weights. `run`
computes a row from one state. `executes` derives the action of `toCmd` on
every input weight. Choice adds rows. `truncate` counts guard tests and drops
unfinished paths, so its result describes only the bounded unfolding.

In the [three-token example](RelationalOutcomeLogic/Examples/Probability/SpeculativeDecoding/Structured.lean)
the grammar forbids token 2. Accepting token 0 already fills its target
probability of 1/2. Redrawing from the target on a forbidden proposal leaves
token 1 with only 1/4. Both outputs still have unit mass and the same support.
This models one branch of [vLLM issue 60451](https://github.com/vllm-project/vllm/issues/60451).
The general theorem `guard_correct_iff` assumes that the target gives forbidden
tokens zero mass and the draft gives each allowed token at most its target
mass. In this case, any positive chance of rejection forces the fallback to
be the normalized residual. With zero rejection mass the fallback is irrelevant.

```lean
import RelationalOutcomeLogic.Examples.Probability.SpeculativeDecoding.Structured
open RelOL.Prob.Speculative.Structured

#eval compareOutputs faulty
-- deficit — left [1] has mass 1/2, right [1] has mass 1/4
#eval compareOutputs corrected
-- joint [(0, 0) ↦ 1/2, (1, 1) ↦ 1/2]
```

[`search R μ ν xs ys`](RelationalOutcomeLogic/Prob/CertificateSearch.lean)
tries a greedy joint in the supplied order, then searches subsets of the
first eight entries per list by default for a deficit in either direction.
It checks both marginals, support and event covers against the full state
spaces. A poor order or a small search budget can give `unknown`.
Use `Result.coupled` or `Result.refutes` with `by decide +kernel` to turn a
verdict into a proof. The search is incomplete even on finite inputs.

## Expressivity

[The embedding theorems](RelationalOutcomeLogic/Expressivity.lean) relate
validity in each fragment to derivability in the command calculus.

| Fragment | How the judgment represents it |
| --- | --- |
| Unary Outcome Logic | Ignore the second outcome and run `skip` on that side. |
| Hoare Logic and Incorrectness Logic | Require the reachable set to be contained in the post-set, or to contain it, respectively. |
| Hyper Hoare Logic | Carry an immutable valuation of logical variables with each state, including through loops. |
| Relational Hoare Logic | Require the postrelation for every reachable pair via `atomW`. |
| Relational incorrectness | Each required output pair must come from related inputs. A shared logical variable keeps the runs paired. |
| Refinement and generalized noninterference (∀∃) | Use `coupleL` to match each left result with some right result. |
| Violations (∃∃) | Split off one reachable pair satisfying the bad relation. |
| Exact pRHL | Use coupling assertions for both the precondition and postcondition. |
| Expectations and costs | Bound terminal expectations. For cost, fix the input pair and charge expected work plus the terminal potential. |

Three separation results specify which observations matter. Two independent
unary postconditions cannot express equality of Boolean results. A predicate
that sees only the two supports cannot test equality of distributions. Even on
normalized outcomes, a single pRHL postrelation cannot require both coins to
assign at least half their mass to false. The additive assertion
`commonMassAt false (1 / 2)` expresses that requirement.

## Worked examples

| Start here | What the proof shows |
| --- | --- |
| [Set basics](RelationalOutcomeLogic/Examples/Set/Basics.lean) | Derive an early loop exit with two guard tests and align countdowns with different strides. |
| [Probability basics](RelationalOutcomeLogic/Examples/Probability/Basics.lean) | Derive equality after negating a fair coin and exclude an equality derivation for coins with different biases. |
| [Search](RelationalOutcomeLogic/Examples/Probability/Search.lean) | Derive the exact success and failure weights for full and early-exit scans. Reusing one draw can change the answer law. |
| [Rejection sampling](RelationalOutcomeLogic/Examples/Probability/RejectionSampling.lean) | Derive the joint law of retry counts and accepted values once, then reuse it for two cost budgets. |
| [Prefetching](RelationalOutcomeLogic/Examples/Probability/Prefetching.lean) | Reconstruct the reference law through silent steps and retries. |
| [Speculative decoding](RelationalOutcomeLogic/Examples/Probability/SpeculativeDecoding/Case.lean) | Verify the output law and work budget, then see how packet sizes can reveal the draft model. |
| [Grammar masks](RelationalOutcomeLogic/Examples/Probability/SpeculativeDecoding/Structured.lean) | Find a biased fallback and certify the corrected sampler. |
| [Parallel sampling](RelationalOutcomeLogic/Examples/Probability/ParallelSampling/Case.lean) | Prove the population law and expected work for launch-order collection. Committing in completion order can bias the answer. |
| [MoE expert capacity](RelationalOutcomeLogic/Examples/Probability/ExpertCapacity.lean) | Compute the smallest mismatch probability for fixed shard quotas. Recover the global sample law with randomized quotas. |
| [Rollout filtering](RelationalOutcomeLogic/Examples/Probability/RolloutFiltering.lean) | Determine when a group filter preserves the prompt law, and how completion order changes retries and training data. |
| [Dual-pivot top-p](RelationalOutcomeLogic/Examples/Probability/NucleusSampling.lean) | Verify the output law, expected passes and a safe cap. A premature fallback changes token probabilities. |
| [Dropout replay](RelationalOutcomeLogic/Examples/Probability/DropoutReplay.lean) | Couple saved masks to a stack of stream offsets. Redrawing can preserve both marginals and bias the gradient. |
| [Importance correction](RelationalOutcomeLogic/Examples/Probability/ImportanceCorrection.lean) | Split the target into covered and missing weight. Derive the exact clip needed to repair the rollout example. |

In speculative decoding and parallel sampling, `Case.lean` summarizes the results and assumptions.
Read `Programs`, `Spec` and `Proof` for the derivation, then `Faults` for checked
counterexamples. Speculative decoding starts with `Sampler` and develops
the acceptance and emission laws in `RoundLaw`.

## Layout

`Algebra` supports the generic rules. `Set` and `Prob` each instantiate those
rules without importing one another. `Subsumption` and `Expressivity` connect
the models to other logics. Only examples and the root module can import examples.

```text
Algebra/      Outcome      outcome and iteration models, countable sums
              Semiring     summation semirings
              Weighted     semiring weights, monad laws, mass, limits, events, pushforward
              Coupling     couplings of weights
              Instances    reachability, probability, counting, tropical, languages
Generic/      Assertions   relational assertions, ⊕
              Rules        the judgment, structural rules, finite cases
              Loops        loop semantics, the outcome-family rule, bounded recursion
              Language     commands and their rules, shared `symexec` tactic
              ProofSystem  inductive derivations, soundness and derived rules
              Execution    exact kernels derived by syntax-directed rules
              Completeness exact runs, relative completeness and derivable counterexamples
              Coupling     couplings as assertions, pRHL
              Refutation   falsification, denial, mass-deficit and bug certificates
              Reconstruction  lifted assertions, ranked observation
              Asynchronous    asynchronous and synchronous loop couplings
Set/          Model        powerset outcomes, sets as Boolean weights, exceptions
              Assertions   atoms and couplings
              Language     commands, the judgment notation and store syntax
              Rules        Set instances of derived rules, coupling rules, asynchronous loops
              Frame        write sets, stable predicates and paired assignment substitution
              Metatheory   failure modes, certificates, completeness of sequencing
Prob/         Model        probability weights, expectation, restriction
              Assertions   mass and expectation, couplings, limit closure
              FiniteCoupling  weighted Hall theorem and complete finite-support certificates
              Language     sampling, normalization, synchronized and ranked loop rules
              Finite       executable rational programs and their interpretation
              CertificateSearch  checked joints and finite event deficits
              Sampling     shared draws, bijections and independent sample reordering
              Approximate  additive couplings, failure events and probability gaps
              Conditioning  normalized branches, conditional samples and optimal mismatch
              Cost         expected cost, potential bounds and equalities, termination, CostQuad
              Reconstruction  almost-sure silent phases
              Retry        adaptive rejection and exact work for independent retries
Subsumption   OL, RHL and pRHL embeddings
Expressivity  derivability characterizations, logical variables and separations
Tactics       syntax-directed rules, entailment, support and outcome algebra
Examples/     Semirings, Expressivity, Set/{Basics, Noninterference, Translation, Compiler},
              Probability/{Basics, Loops, RejectionSampling, Prefetching, Boundaries, Search,
              SpeculativeDecoding/, ParallelSampling/, ExpertCapacity, RolloutFiltering,
              NucleusSampling, DropoutReplay, ImportanceCorrection}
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
  Their completeness theorem for probability weights assumes finite supports.
- The library omits partial addition, mixed probabilistic and demonic choice,
  continuous distributions and infinite traces.
