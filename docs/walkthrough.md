# A proof walkthrough of Relational Outcome Logic

Start with the three-token sampler below. It shows why the choice of
postcondition matters even for a single proposal and a guard test.
Then follow the same idea from a single draw to an entire decoder or a pool of workers.

| Goal | Start here |
| --- | --- |
| Understand what `rol_vcg` proves | [A three-token failure](#a-three-token-failure) and [Choosing the judgment](#choosing-the-judgment) |
| Write a proof | [Command proofs](#command-proofs), [Kernel proofs](#kernel-proofs) and [Loops](#loops) |
| Understand the metatheory | [Models and assertions](#models-and-assertions) and [What the metatheory guarantees](#what-the-metatheory-guarantees) |
| Study the examples | [Sets](#sets), [Weights and probability](#weights-and-probability) and [ten case studies](case-studies.md) |
| Follow a training or inference failure | [ML systems](case-studies.md#ml-systems) covers expert routing, rollout bias, top-p sampling, checkpoint replay and importance weighting. |
| Check a result | [Reproducing the checks](#reproducing-the-checks) and the [theorem index](theorem-index.md) |

## A three-token failure

The [structured sampler](../RelationalOutcomeLogic/Examples/Probability/SpeculativeDecoding/Structured.lean)
has target weights `(1/2, 1/2, 0)` and draft weights `(1/2, 0, 1/2)`.
The grammar forbids token 2. Keep any allowed proposal. What should the
sampler do with the rejected half of the draft?

| Output | Target | Kept draft | Redraw from target gives | Redraw from residual gives |
| --- | --- | --- | --- | --- |
| 0 | 1/2 | 1/2 | 1/2 + 1/4 = 3/4 | 1/2 |
| 1 | 1/2 | 0 | 0 + 1/4 = 1/4 | 1/2 |
| 2 | 0 | 0 | 0 | 0 |

Both implementations return only allowed tokens and have total mass one.
An equality coupling must put every pair on the diagonal. Token 1 needs
1/2 of the mass there, and the faulty program can supply only 1/4.
`faulty_passes_support_checks`, `second_token_bias` and `faulty_refuted`
separate these claims. `corrected_derivation` proves the repaired program.

```lean
import RelationalOutcomeLogic.Examples.Probability.SpeculativeDecoding.Structured
open RelOL.Prob.Speculative.Structured

#eval compareOutputs faulty
#eval compareOutputs corrected
#check faulty_refuted
#check corrected_derivation
```

There are two proof paths here. The finite checker finds a deficit or joint
for concrete rows. The symbolic theorem `guard_correct_iff` works for arbitrary
discrete distributions under two hypotheses. Forbidden tokens have zero
target mass, and each allowed draft weight is at most its target weight.
`rol_vcg` handles the different command shapes. The remaining equation is

```text
target = kept draft + rejection mass • fallback
```

The proof identifies the kept part with the pointwise minimum. If the
rejection mass is positive, cancellation fixes the fallback uniquely. When
it is zero, every fallback gives the same output. Outside the two hypotheses,
accepting every allowed proposal needs a fresh argument.

## Choosing the judgment

An outcome is the entire weighted distribution or set of possible results.
A relational assertion `P x y` describes a pair of outcomes. Always check the
types of the inputs and outputs first.

| Goal in Lean | What a proof establishes | First step |
| --- | --- | --- |
| `Generic.Derives P c d Q` | A proof built from the command rules. Each side keeps its own state type. | `rol_vcg` or `rol_step` |
| `Generic.quad P k l Q` | For all related input outcomes, binding them through the two kernels produces outcomes satisfying `Q`. Output types may change. | `rol_quad`, `rol_vcg` or a composition rule |
| `Generic.quadSem F G P Q` | The same implication for arbitrary transformations of whole outcomes. | Use the exact-input rule or a transformer rule |
| `Prob.CostQuad P F G Q V W V' W'` | An outcome judgment and two expected potential inequalities. | Reuse a proof with `of_derivation`, compose with `seq` or try `rol_quad` |
| `Q μ ν` | A fact about this pair of outputs. | Use the assertion's introduction or elimination lemma |

The [language](../RelationalOutcomeLogic/Generic/Language.lean) gives each
command `c` a kernel `sem c`. The [kernel rules](../RelationalOutcomeLogic/Generic/Rules.lean)
give `quad` its precise meaning. For inputs `x` and `y` satisfying `P`, the
goal is `Q (bind x k) (bind y l)`. A decoder takes a history and returns a
trace on one side. A command proof fits a loop that updates a collector state.
The decoder's changing types call for a kernel proof.

## Models and assertions

1. [Outcome](../RelationalOutcomeLogic/Algebra/Outcome.lean) gives pure outcomes,
   empty outcomes, addition and sequencing. Filtering splits a guard into its
   passing and failing parts. `IterationModel` adds the order laws used at loops.
2. [Semiring](../RelationalOutcomeLogic/Algebra/Semiring.lean) specifies summation
   and its interaction with the scalar operations. [Weighted](../RelationalOutcomeLogic/Algebra/Weighted.lean)
   makes an outcome a function from states to scalars. A transition multiplies
   the incoming weight by the edge weight in that order. Alternatives add.
3. [Instances](../RelationalOutcomeLogic/Algebra/Instances.lean) and
   [the semiring examples](../RelationalOutcomeLogic/Examples/Semirings.lean)
   let one calculation mean reachability, path count, probability, minimum cost
   or finite traces. In `routes_derivation` the direct route competes with a
   two-edge path. The logic computes both command trees and `routes_sem`
   supplies `direct + first * second`. Dropping a route may preserve reachability
   and change the path count. `swapped_logs_not_coupled` tests the order of effects.
4. [Coupling](../RelationalOutcomeLogic/Algebra/Coupling.lean) defines a joint
   weight with given marginals supported on a relation. [Generic coupling](../RelationalOutcomeLogic/Generic/Coupling.lean)
   lifts that construction to assertions and proves `prhl_iff_quad`. One can
   reason on related states and obtain a judgment for arbitrary coupled inputs.

The [assertion language](../RelationalOutcomeLogic/Generic/Assertions.lean) is
ordinary Lean predicates with reusable connectives. The difference between
the next two rows is central to the case studies.

| Assertion | How to read it |
| --- | --- |
| `both P Q` | Establish both facts on the same pair of outcomes. A branch can carry both a token coupling and a mass bound. |
| `oplus P Q` | Decompose each outcome into two additive pieces. The first pair satisfies `P` and the second satisfies `Q`. Accepted and corrected pieces can reach the same token. |
| `exactly x y` | Fix the whole pair, including every individual weight. |
| `onSupport A B` | Every left state satisfies `A` and every right state satisfies `B`. Empty outcomes satisfy this condition. |
| `existsA` and `oplusFam` | Hide a shared witness or decompose into a family of pieces. |
| `lifted B` | The right outcome is precisely `bind x B` for the left outcome `x`. This records the conditional law of hidden data. |

For sets, addition is union and overlap is harmless. Adding a probability
weight to itself doubles the mass. A split into two halves can be valid even
when a split into two unit distributions is impossible.

## Command proofs

The [proof system](../RelationalOutcomeLogic/Generic/ProofSystem.lean) records
the command tree and the assertions used at each step. The [tactics](../RelationalOutcomeLogic/Tactics.lean)
build proof terms for these rules.

### The primitive rules

| Primitives | What they let you do |
| --- | --- |
| `adapt` | Combine proofs of the same command pair by an implication about arbitrary input and output outcomes. |
| `splitFam` | Prove a judgment piece by piece and recombine outcomes by operations that commute with every continuation. |
| `symm`, `seq`, `pair` | Exchange the sides, thread an intermediate assertion or pair two independently derived exact runs. |
| `skip`, `act`, `choice`, `branch` | Preserve an assertion, check local kernels, add alternatives or select a branch from a guard on the left support. |
| `while_fam`, `fuel` | Sum fresh exits over all rounds or preserve a witness from finite unfoldings. |

Given proofs of `Derives (A i) c d (B i)` for every `i`, the `adapt` rule
lets you use each output fact `B i` whose input premise `A i` holds.
One proof gives ordinary consequence. Two give conjunction. A shared
witness selects a proof for the existential rule. An empty family gives
a true postcondition or an impossible precondition. None of these cases
requires evaluating a command.

A binary outcome split uses `splitFam` with two indices. It can distribute
different parts of a weight to the two proofs. Conjunction uses the
whole weight twice. This distinction matters for branch probabilities.

### From syntax to obligations

```lean
import RelationalOutcomeLogic.Tactics
open RelOL

example (k : ℕ → Weight ℕ) :
    Generic.Derives (Generic.couple Eq)
      (.seq (.act k) (.assign (· + 1)))
      (.seq (.act k) (.assign (· + 1))) (Generic.couple Eq) := by
  rol_vcg
```

Read this proof backwards. The final assignments ask for equality of the
incremented samples. Equal input states give the same sampling law. The
identity joint relates the same sample on each side, which suffices for the
two increments. Use `rol_step` to see the intermediate goal.

* `rol_seq I` supplies an intermediate assertion. `rol_assign` handles
  store substitution. `rol_frame L R` protects facts outside the write sets.
* `rol_sample` accepts a statewise coupling. `rol_rnd` uses a bijection and
  leaves weight preservation and the supported relation to prove.
* `rol_entail` simplifies assertion implications. `rol_support` reasons
  about reachable states. `rol_normalize` simplifies binds, sums and expectations.
* [Execution certificates](../RelationalOutcomeLogic/Generic/Execution.lean)
  let `rol_compute` traverse two different loop-free fragments independently.
  `Executes c k` certifies the effect of `c` on every exact input. `rol_vcg`
  can fall back to this path when structural rules stop. Opaque actions still
  require a fact about the kernel, and an opaque command may need a certificate.
  `Executes.of_pure` lifts individual state proofs to arbitrary input outcomes
  by indexed splitting. A certified loop can therefore appear inside a larger
  fragment, as in [cached search](case-studies.md#early-exit-search).

## Kernel proofs

`rol_quad` takes one rule and normalizes its consequences. `rol_vcg` repeats
this process alongside the command rules. For a cost goal the tactic tries
`CostQuad.of_pointwise`, which asks for a budget at every state. If only
reachable inputs satisfy the budget, prove the two expected inequalities
under the precondition directly. With zero terminal charge, `wp_zero`
reduces the budget to the running cost. For `exactly`, arbitrary inputs
leave two binds. Two pure inputs leave just the two outputs. A
`guardedInput ok s` also asks the client to reason under `ok`.

```lean
import RelationalOutcomeLogic.Tactics
open RelOL

example (f : Bool → Weight ℕ) (g : Bool → Weight Unit)
    (Q : Prob.RAssn ℕ Unit) (ok : Prop) (s : Bool)
    (localStep : ok → Q (f s) (g s)) :
    Generic.quad (Generic.guardedInput ok s) f g Q := by
  rol_vcg
```

For `quad (lifted B) k l (lifted B')`, the
[reconstruction rule](../RelationalOutcomeLogic/Generic/Reconstruction.lean)
reduces the goal to `bind (B a) l = bind (k a) B'` for each abstract state
`a`. This is the local equation behind buffer verification. With `B' = pure`,
the right side simplifies to `k a`. The proof then covers every mixture of
starting states. Use `quad_lifted_pure_iff.mp` to recover the equation from a
completed judgment.

`quad_seq` composes two judgments. `quad_both` combines two properties of
the same kernels. `quad_choice` adds the results of alternative kernels.
`quad_split` transports a decomposition of the inputs. The distinction
between choice and splitting matters whenever inputs carry mass.

## Loops

The [loop construction](../RelationalOutcomeLogic/Generic/Loops.lean) takes
the least fixed point of guarded iteration. At round `i` the guard partitions
the incoming outcome into an active piece and a fresh exit. The body maps
the active piece to the next active piece plus the next fresh exit. The
terminal outcome sums the fresh exits. A supremum over individual exits
can lose mass when multiple rounds return the same state.

| Proof situation | Rule or annotation | Obligation left to the client |
| --- | --- | --- |
| Independent support facts | `Derives.while_support` via `rol_vcg` | Preserve each invariant on its active states. The guards can disagree. |
| Synchronous sampling | `rol_vcg (invariant := I)` | Establish `I`, synchronize guards, couple the bodies and justify the exit relation. |
| Different weights by iteration | `rol_while A E` or `rol_vcg (active := A) (exits := E)` | Verify the two families and combine exits with `SumConverges`. |
| Exact active and exit weights | `Derives.while_exact` | Prove guard facts and one local split. Consequence can convert the exit sum to a mass claim. |
| A proposed law with decreasing fuel | `Derives.while_ranked` | Give the recurrence, base case and strict rank decrease. |
| Witness of a possible exit | `rol_fuel n m` | Find the witness in the two finite unfoldings. Other outcomes remain unconstrained. |
| One side advances alone | [Asynchronous schedules](../RelationalOutcomeLogic/Generic/Asynchronous.lean) | Supply modes, exact local marginals and a decreasing rank for unilateral steps. |
| One recursive call can consume several tokens | `quad_recursion_guarded` | Prove the unfolding equations and pass the smaller budget bound at each continuation. |

For a support invariant, the tactic uses filtering and sum closure to
derive the loop rule. For asynchronous schedules the library instead
proves a semantic coupling of the full loops. A support argument alone
gives no probability of termination.

## Sets

The [set model](../RelationalOutcomeLogic/Set/Model.lean) interprets
sequencing by collecting every successor of every input state.
[Set assertions](../RelationalOutcomeLogic/Set/Assertions.lean) separate
three common obligations.

* `atom R` requires both sets to be inhabited and all cross-pairs to satisfy `R`.
  `atomW R` keeps the universal condition and allows either set to be empty.
* `coupleL R` asks for a matching right result for each left result.
  `couple R` also asks for matches in the other direction.
* A mismatch of one pair refutes a universal property. To refute left
  matching, exhibit a left result with **no** suitable right partner.

The [store language](../RelationalOutcomeLogic/Set/Language.lean) provides the
assignment and guard notation. [Set rules](../RelationalOutcomeLogic/Set/Rules.lean)
lift singleton reasoning to sets. [Frame](../RelationalOutcomeLogic/Set/Frame.lean)
checks what each side writes and whether a shared predicate is stable.

### Which result can an observer match?

In [Set basics](../RelationalOutcomeLogic/Examples/Set/Basics.lean),
`choice_copy_derivation` keeps the two possible values separate through a copy.
`retry_exit_derivation` uses two guard tests to witness a possible exit.
`countdown_different_strides` gives an explicit alignment for different
iteration counts. These three goals require a split, a witness and a schedule,
respectively.

In [Noninterference](../RelationalOutcomeLogic/Examples/Set/Noninterference.lean)
a public choice between 0 and 1 is independent of the secret. Requiring all
cross-pairs to agree rejects the program because 0 and 1 differ. Pairing equal
branches works. `secProg_derivation` uses the set choice and assignment rules,
then `CNI_secProg` applies soundness. A program that publishes
either the secret or 0 can produce 1 when the secret is 1. No execution with
secret 0 can match it. `gni_cert` records the witness and `not_GNI` rules out
every possible partner.

The two leak proofs supply concrete counterexamples. `branch_leak_derivation`
uses `rol_compute` to check a product atom on pairs of states.
`loop_leak_derivation` first uses `rol_fuel 2 1`. The two sides need
different numbers of guard tests because only one enters the loop.

### Two compiler examples

[Compiler](../RelationalOutcomeLogic/Examples/Set/Compiler.lean) lowers a
source exception to a target error flag. Well-formed source assignments leave
the reserved flag alone and it starts at zero.

1. `lowInv` pairs normal states with unchanged stores and exceptional states
   with the corresponding flagged stores.
2. `lower_couple` uses `couple_bind` at a sequence. For a normal result the
   second command runs. For an exception the flag makes the target skip it.
3. At a loop, `errLoopSem_eq_loopSem` interprets an error as a stopped state.
   This equality concerns full runs. It allows different fuel counts for
   detecting the final exception. `loopSem_couple` now handles iteration.
4. `lower_terminates` follows from bitotality. For `lower_sim` the target has
   at most one result, so the partner supplied by the coupling agrees with
   any given target result. `lower_correct` allows joint divergence.
   `lower_returns` strengthens the result when the source returns. It proves
   both concrete examples without evaluating the compiled program again.
5. The buggy pass continues after a throw. `miscompiled` and
   `miscompiled_loop` isolate the changed variables. Denial turns those
   positive facts into failures of the respective correctness claims.

[Translation](../RelationalOutcomeLogic/Examples/Set/Translation.lean)
compares wrapping and checked addition with a word modulus of 256.
`quadH_addAssign_ok` proves agreement under the range hypotheses.
`quadH_addAssign_panic` describes overflow. `quadSem_couple_of_atom` exports
their singleton product proofs to coupled sets. The loop proof reuses the
same extended-state theorem as the lowering pass. In `translation_loop_bug`
the wrapping program finishes with 144 while the checked one panics.

[Set metatheory](../RelationalOutcomeLogic/Set/Metatheory.lean) explains why
counterexamples depend on the assertion and why restricting every
intermediate assertion to a single coupling can make sequencing incomplete.

## Weights and probability

[Prob.Model](../RelationalOutcomeLogic/Prob/Model.lean) uses discrete
nonnegative extended real weights. A weight may have total mass below,
equal to or above one. The [probability language](../RelationalOutcomeLogic/Prob/Language.lean)
distinguishes normalized commands. Starting from a probability distribution,
a normalized command produces a subprobability, and a loop-free normalized
command preserves mass one. An unbounded loop can lose all its returning mass.

[Prob.Assertions](../RelationalOutcomeLogic/Prob/Assertions.lean) combines
couplings, mass equalities, expectation bounds, scaling and exit sums.
[Sampling](../RelationalOutcomeLogic/Prob/Sampling.lean) adds shared draws,
bijections, independence and mapped samples. [Approximate](../RelationalOutcomeLogic/Prob/Approximate.lean)
retains exact marginals and bounds the joint mass outside a relation.
An event that agrees on related outcomes inherits an error bound.

### From one draw to two loops

* [Probability basics](../RelationalOutcomeLogic/Examples/Probability/Basics.lean)
  shows how an opposite coin coupling followed by negation yields equality.
  `copy_second_gap` charges an error only when the original pair differs.
  A total mass mismatch rules out every exact coupling, even for the
  universally true relation. For the fair retry loop, a potential of two on
  the active state proves almost-sure termination. Coupling transfers this
  result to the loop that uses the opposite Boolean encoding.
* [Loops](../RelationalOutcomeLogic/Examples/Probability/Loops.lean)
  compares different step counts and tests a starving schedule.
  `source_derivation` proves synchronized sampling. `guarded_prhl` uses the
  guarded unrolling equation. Dropping the second guard can change the
  probability of an observable event while preserving its support.
* [Boundaries](../RelationalOutcomeLogic/Examples/Probability/Boundaries.lean)
  contains three small proofs worth reading together. `overlapping_derivation`
  adds two halves at the same final state. `self_loop_derivation` returns
  zero mass on both sides. `unequal_termination_derivation` obtains masses
  one and zero. The last specification still makes sense when no joint with
  both exact marginals exists.

The [ten detailed case studies](case-studies.md) apply these rules to programs
with early exits, asynchronous workers, hidden random state and biased sampling.

## What the metatheory guarantees

[Soundness](../RelationalOutcomeLogic/Generic/ProofSystem.lean) interprets
each command derivation as a valid kernel judgment. `Derives.sound_at`
specializes it to two starting states. [Relative completeness](../RelationalOutcomeLogic/Generic/Completeness.lean)
runs the other way for commands over iteration models with arbitrary semantic
assertions. It derives exact runs, pairs the two results and uses consequence.
At a loop the proof can choose the actual active and exiting distributions.

This explains both the strength and the limit of the theorem. A suitable
assertion exists for every valid command judgment. Finding an informative
invariant, proving an infinite sum or constructing a joint may still be the
main mathematical work. Separately proved semantic rules for changing result
types, asynchronous schedules and costs have their own hypotheses.
The command theorem makes no general completeness claim for these extensions.

[Subsumption](../RelationalOutcomeLogic/Subsumption.lean) relates the rules
to unary Outcome Logic, relational Hoare reasoning and support properties.
[Expressivity](../RelationalOutcomeLogic/Expressivity.lean) gives derivability
characterizations, including ghost variables that keep related inputs paired.
The [expressivity examples](../RelationalOutcomeLogic/Examples/Expressivity.lean)
test that pairing on skip, exhibit leaking outputs and show why support
alone cannot express equality of probability weights.

### Refutations and finite execution

[Refutation](../RelationalOutcomeLogic/Generic/Refutation.lean) separates
a failed proof attempt from a counterexample. A deficit certificate gives
a left event whose allowed partners lie in a right event with smaller mass.
A joint with the specified marginals would have to move more mass there
than fits. [Finite coupling](../RelationalOutcomeLogic/Prob/FiniteCoupling.lean)
proves existence of suitable certificates under the finite hypotheses.
For finite-support probabilities on arbitrary types the relation is restricted
to the supports. For general finite-support weights either direction may
be needed.

[Finite programs](../RelationalOutcomeLogic/Prob/Finite.lean) execute with
exact nonnegative rational rows. `Program.executes` connects computation to
a command derivation. Truncating a loop drops unfinished paths.
[Certificate search](../RelationalOutcomeLogic/Prob/CertificateSearch.lean)
tries a greedy joint and bounded event search. Lean checks the marginals,
support and deficit inequalities. An `unknown` verdict can depend on order
or budget. It settles neither the judgment nor its negation.

## Reproducing the checks

Import [`RelationalOutcomeLogic.Logic`](../RelationalOutcomeLogic/Logic.lean) for
the rules, models, metatheory and tactics. The [root module](../RelationalOutcomeLogic.lean)
also imports the [examples](../RelationalOutcomeLogic/Examples.lean). A focused
proof can import `RelationalOutcomeLogic.Tactics` and its own definitions.

The [toolchain](../lean-toolchain) and [Lake manifest](../lake-manifest.json)
pin Lean and Mathlib. With Elan installed, run the following from the repository root.

```sh
lake exe cache get
./scripts/check.sh
```

The check builds the library, verifies import boundaries, rejects unfinished
proofs and checks that declarations use only `propext`, `Classical.choice` and
`Quot.sound`. It also checks docstrings, indexed names, local documentation
links and each Lean example in the guides.

Run `lake env lean scripts/DerivationGate.lean` for just the tactic and
[dependency tests](../scripts/DerivationGate.lean). These inspect the primitive
constructors and discover theorems concluding `Derives` or `Executes` outside
the completeness module. Their proofs and types may use local kernel facts,
but must be independent of command semantics, loop semantics, soundness and
the completeness module. A separate check follows one result per
[case study](case-studies.md) to a specific rule or library lemma. These
clients can use soundness to interpret derivations.
