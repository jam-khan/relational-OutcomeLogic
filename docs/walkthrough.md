# A proof walkthrough of Relational Outcome Logic

Start with the three-token sampler below. It shows why the choice of
postcondition matters even for a single proposal and a guard test.
Then follow the same idea from a single draw to an entire decoder or a pool of workers.

| Goal | Start here |
| --- | --- |
| Understand what `rol_vcg` proves | [A three-token failure](#a-three-token-failure) and [Choosing the judgment](#choosing-the-judgment) |
| Write a proof | [Command proofs](#command-proofs), [Kernel proofs](#kernel-proofs) and [Loops](#loops) |
| Understand the metatheory | [Models and assertions](#models-and-assertions) and [What the metatheory guarantees](#what-the-metatheory-guarantees) |
| Study the examples | [Sets](#sets), [Weights and probability](#weights-and-probability), [Speculative decoding](#speculative-decoding) and [Parallel sampling](#parallel-sampling) |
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

### Which results actually use the rules?

A tactic call alone tells little about the finished proof. These are selected
dependencies of the checked Lean declarations, including their helper lemmas.

| Result | Rule used | What the application still proves |
| --- | --- | --- |
| [`decoder_cost_quad`](#speculative-decoding) | `quad_sample_map`, `quad_choice`, `quad_lifted`, `quad_recursion_guarded` | The residual identity, buffer transition and trace bounds |
| [`collector_contract`](#parallel-sampling) | `accounting_derivation` through `Derives.sound` and the reconstruction in `run_quad` | Scheduler progress, expected work and the reference law |
| [`costed_reporting_contract`](#search-retries-and-hidden-randomness) | `CostQuad.reserve` and `CostQuad.seq` | A potential for one trial and normalization |
| [`search_derivation`](#search-retries-and-hidden-randomness) | `Derives.while_ranked`, `Derives.while_exact` and `Derives.pair` | The proposed hit distribution and the budget decrease |
| [`full_sem_false`](#search-retries-and-hidden-randomness) | The same ranked proof through soundness | Specialization to the initial search state |
| [`lower_correct` and `quadH_while_couple`](#two-compiler-examples) | `errLoopSem_eq_loopSem` and `loopSem_couple` | The relation between flags, exceptions and ordinary states |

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

## Kernel proofs

`rol_quad` takes one rule and normalizes its consequences. `rol_vcg` repeats
this process alongside the command rules. For a cost goal the tactic tries
`CostQuad.of_pointwise`, which asks for a budget at every state. If only
reachable inputs satisfy the budget, prove the two expected inequalities
under the precondition directly. For `exactly`, arbitrary inputs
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
  universally true relation.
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

### Search, retries and hidden randomness

[Search](../RelationalOutcomeLogic/Examples/Probability/Search.lean) compares
a full scan with stopping at the first hit. If each independent trial misses
with probability `q`, the failure branch has mass `q^n`. The success mass is
given by a recurrence and the two add to one.

* `scan_derivation` proves each law by a decreasing remaining budget.
  `search_derivation` pairs the exact runs and splits failure from success.
  `full_scan_law` reads the same proof at a concrete start, so the client
  needs no second induction over the full scan.
* `schedule` provides a different proof. The two sides draw together until
  success. The full scan then drains its budget alone. `result_split`
  restricts the joint to the two events, retaining facts about consumed work.
* Reusing one draw makes the failure probability `q`. For `0 < q < 1` and
  `n > 1` this differs from `q^n`. `cached_outcome_spec_refuted` lifts the
  observable discrepancy to the proposed program contract.

[Rejection sampling](../RelationalOutcomeLogic/Examples/Probability/RejectionSampling.lean)
uses two representations of a retry counter and a returned value. At trial
`i` the active mass is `q^i`. The fresh output at value `a` carries
`q^i * accepted a`. `trial_derivation` checks one transition and
`loop_derivation` sums the exits. `runs_eq_joint` specializes that derivation.
The equations make sense for raw weights. The probability and finite-work
claims require normalization and positive acceptance mass.

[Cost](../RelationalOutcomeLogic/Prob/Cost.lean) charges running steps even
along diverging executions. With acceptance mass `a > 0` the remaining
expected trial budget is bounded by `1/a`. `CostQuad.at_pure` gives the
outcome and both potential bounds at a concrete start. `CostQuad.reserve`
carries a fee for a later operation through a subprobability kernel.
Returned mass cannot exceed incoming mass, so the reserve suffices even
when some runs never return. `costed_reporting_contract` spends that fee
by sequencing. This argument would need a different bound for a kernel
that duplicates mass.

[Prefetching](../RelationalOutcomeLogic/Examples/Probability/Prefetching.lean)
separates launching a random token from committing it. A latent state keeps
the history and whether a sample is pending. Reconstruction draws the hidden
sample from its conditional law. The local squares show that launch leaves
the reference observation unchanged and commit advances it.
`quad_reconstruction_at` specializes the result to the initially empty slot.
The retry variant admits a silent self-loop. A natural rank cannot strictly
decrease there. [Probabilistic reconstruction](../RelationalOutcomeLogic/Prob/Reconstruction.lean)
handles silent phases that exit almost surely with normalized observers.
The unbounded capital example in Boundaries explains the limit condition.

## Speculative decoding

Start at [Case](../RelationalOutcomeLogic/Examples/Probability/SpeculativeDecoding/Case.lean).
The main question is whether a fast draft and a block verifier produce
the target model's token law. The proof also tracks work and distinguishes
the token payload from packet sizes. Read the proof in the following order.

### 1. One token with an acceptance flag

[Sampler](../RelationalOutcomeLogic/Examples/Probability/SpeculativeDecoding/Sampler.lean)
starts with target `p` and proposal `q`. For token `x`, the accepted mass
is `min (p x) (q x)`. The missing target mass is the residual. On rejection
the correction distribution redistributes precisely that missing mass.

`branchSpec` keeps token agreement, the Boolean verification outcome and the
branch mass. In `tagged_sampler_quad`, `rol_vcg` applies `quad_sample_map`.
A draw `w` at input mass `r` produces branch mass `r * mass w`. The only
relation to check says that attaching the flag preserves the token.
`step_outcome_quad_mass` uses `quad_choice` to combine overlap and residual.
`stepSpec_observed_eq` forgets the flag and recovers the target law.
The sampler arithmetic, including zero rejection mass, is proved separately.

### 2. A buffer sampled before verification

[Programs](../RelationalOutcomeLogic/Examples/Probability/SpeculativeDecoding/Programs.lean)
defines the reference `autoregressive`, the eager `draftBlock` and
`verifyBuffer`, the on-demand `delayed` verifier and the recursive `decode`.
[Spec](../RelationalOutcomeLogic/Examples/Probability/SpeculativeDecoding/Spec.lean)
defines `resultSpec`. Its left output is a token list and its right output is a
`Run` with tokens and round traces. It requires a token coupling, unit masses,
the requested increase in length and valid work counters for every supported run.

In [Proof](../RelationalOutcomeLogic/Examples/Probability/SpeculativeDecoding/Proof.lean),
`BufferRefinement.expansion` reconstructs the distribution of a pending
buffer from the history and its length. `local_square` checks one transition.
`layer_quad` sequences the transition with dispatch to a finished result
or a continuation. `verifier_quad` lifts the argument through bounded
recursion. `buffered_eq_delayed` obtains the desired equation by specializing
that reconstruction. This is where the proof justifies sampling proposals
on demand even though the implementation has already drawn the whole block.

### 3. Token steps and decoder rounds

The two recursive proofs use `quad_recursion_guarded`. In each proof the
induction hypothesis takes a state and evidence that the smaller budget
applies. It returns the actual postcondition at that state.

| Theorem | Input condition | What the layer proves |
| --- | --- | --- |
| `delayed_quad_family` | `n ≤ N` | An empty buffer uses a target draw. Otherwise the token contract handles the next proposal. Acceptance continues verification and rejection resumes the decoder. |
| `decoder_quad_family` | `remaining ≤ r` | One reference token and a whole implementation round both satisfy the target law. The verifier may return to the decoder with several tokens consumed. |

Read `decode_output` next. It extracts token equality after projection.
`decode_accounted` checks the trace separately. `decoder_outcome_quad`
combines the output, length and counter facts. Keeping the accounting
obligation separate makes it possible to spot a correct token law paired
with a wrong cost claim.

### 4. Work, round lengths and observations

`decoder_cost_quad` uses the token law to reserve the same downstream
token-dependent cost on both sides. For a public budget `n` and a width bound
`K`, `run_quantitative_bounds` gives at most `n` expected target calls and
`K * n` expected draft tokens. The adaptive example chooses widths up to 3
based on history and the remaining budget.

[RoundLaw](../RelationalOutcomeLogic/Examples/Probability/SpeculativeDecoding/RoundLaw.lean)
checks a finer result. `round_count_contract` retains the mass for each
acceptance count. `round_emitted_contract` maps counts to emitted lengths
with clipping. Under constant conditional overlap `a`, the expected emissions
in one round are the sum of `a^i` for `0 ≤ i < min (K+1) n`. Perfect agreement
gives `min (K+1) n`. The theorem concerns one round. The full decoder relies
on its own recursive proof.

[Faults](../RelationalOutcomeLogic/Examples/Probability/SpeculativeDecoding/Faults.lean)
contains three tests of the observation. Redrawing from the target can bias
a corrected token. Taking a bonus token from the draft can bias the end of a
block. Even with correct tokens, two draft models can reveal different
packet-size laws. Compare `run_payload_private`, `secret_packet_contract_refuted`
and `bufferedRelease_private`. The last theorem concerns one buffered release.
A real deployment would also need a model of timing, batching, cache behavior
and finite-precision arithmetic.

## Parallel sampling

[Case](../RelationalOutcomeLogic/Examples/Probability/ParallelSampling/Case.lean)
asks whether parallel workers can change the population law of a sequential
rejection sampler. A job's duration can depend on its value and acceptance.
The collector can speculate ahead but commits in launch order.

### 1. What counts as a reference step?

[Programs](../RelationalOutcomeLogic/Examples/Probability/ParallelSampling/Programs.lean)
defines the sequential sampler and an event loop with stop, launch, commit
and tick actions. The window bounds the number of uncommitted jobs.
[Spec](../RelationalOutcomeLogic/Examples/Probability/ParallelSampling/Spec.lean)
defines the reference tally, accepted-value law, work requirements and the
success versus cap-exhaustion split.

In [Proof](../RelationalOutcomeLogic/Examples/Probability/ParallelSampling/Proof.lean)
the key choice is `State.view`. It folds already launched jobs into a
reference tally in order, even while the concrete collector is still busy.
A launch that contributes to this tally advances the reference. A tick, a
commit and a surplus launch preserve the view. `observation` proves that
silent events decrease a rank, so the scheduler cannot keep the reference
waiting forever. `run_quad` transports this local argument to all starting
distributions that satisfy the reconstruction. `run_view` specializes it.

### 2. Where the command proof enters

`Accounting` records the identity
`started = committed count + number of occupied slots`, the window bound and
a tighter bound once the quota is met. `accounting_derivation` calls
`rol_vcg` on the two while commands. The support rule discharges the guard
partitions and the countable exit sum. `accounting_step` is the remaining
scheduler obligation. It checks each action using the same decision facts
as the progress proof.

`collector_support` reads the command proof at the initial states.
`collector_work` uses the stopped guard to bound discarded jobs.
`collector_coupled` joins the accounting facts to the output law via
`State.view`. A coupling of the tally alone would leave the work bound open.

### 3. What follows and what breaks

* For a normalized job law, positive worker count, window and acceptance
  probability `a`, `collector_contract` gives mass one and at most
  `quota / a + (window - 1)` expected launches. Without a cap, the expected
  number of committed proposals is exactly `quota / a` and the population
  has the law of `quota` independent accepted draws.
* With a finite cap, `collector_capped_contract` also works at zero acceptance.
  It keeps successful completion separate from budget exhaustion.
* `generation_quad` and `adaptive_quad` allow later generations to depend on
  earlier results. `validate_quad` justifies using a hidden prefetched value
  when validation examines the versions and acceptance of a version pair
  implies equality of their laws. Otherwise the algorithm redraws.
* [Faults](../RelationalOutcomeLogic/Examples/Probability/ParallelSampling/Faults.lean)
  makes a true value finish first in a race. With `P` independent jobs and
  true probability `θ`, the false mass becomes `(1-θ)^P`. For two fair jobs
  that is 1/4 instead of 1/2. Duplicate delivery can preserve both individual
  marginals and change the joint law. With reuse probability 1/2 and fair
  draws, `duplicate_half_gap` proves a gap of 1/4 on the event that the values
  differ. `stale_refuted` covers reuse under an outdated law.

These are models of scheduling and sampling policies. They omit worker
crashes, transport, wall-clock time and a correspondence proof to a deployed
implementation.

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

Use the [root import](../RelationalOutcomeLogic.lean) for all modules.
For a focused proof, import `RelationalOutcomeLogic.Tactics` and the relevant
definitions. Each Lean block above runs independently. Save one as a Lean
file and use `lake env lean` on it, or open it in the Lean editor.

```sh
./scripts/check.sh
lake env lean scripts/DerivationGate.lean
```

Use the second command to rerun just the tactic and dependency tests. The [derivation gate](../scripts/DerivationGate.lean)
checks tactic examples and traverses the dependencies of 23 selected command
proofs. It rejects dependencies on command semantics, loop semantics, soundness
and the completeness module in those proofs. Semantic corollaries can then
use soundness. The gate checks a named set of proofs. For any other theorem,
read its type first and follow its calls to see which rules it uses.
