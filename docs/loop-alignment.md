# Guarded unrolling and ranked asynchronous loops

The alignment development includes guarded block transformation, mixed execution
with exact terminal couplings, and asynchronous distributional reconstruction.
Ranked state couplings are proved generically over admissible ordered summation
semirings. The distribution-valued observation rules below use ENNReal weights;
their probabilistic variant also handles almost-surely completed retry phases.

## Guarded two-iteration unrolling

`Prob.sem_guarded_unroll` proves equality of the state-indexed semantics of:

```text
while g do c
while g do (c; if g then c else skip)
```

The kernel-level theorem works for arbitrary raw weights. It assumes neither
normalization nor termination. `loopIter_guardedDouble_succ` identifies positive-fuel
approximations of the transformed loop with original approximations at indices
`2 * n + 1`. These indices are cofinal, so the increasing limits agree. Both programs
therefore preserve the same divergence mass as well as terminating outputs.

`Examples/Probability/GuardedUnrolling.lean` uses a countdown and a Boolean accumulator
updated by OR with a fresh fair bit. A pRHL sampling/while proof and semantic replacement establish guarded
unrolling correctness for every starting count and accumulator. A separate induction
proves mass one for every finite count, so the example is not only a partial-correctness
statement about possibly empty outputs.

The faulty version omits the inner guard. Starting at count one and false, it takes
two samples instead of one. After projecting away the counter, false has probability
one quarter instead of one half; both Boolean supports remain identical. An actual
`MassDeficitCert` and program-indexed `BugCert` refute the equality-coupling specification
on these observed outputs. The certificate concerns the full loop outputs, not a
bounded underapproximation.

## Mixed scheduling

`AsyncMode` has four values: `left`, `right`, `both`, and `done`. The probabilistic
`AsyncSchedule R g h k l` supplies a selector and a natural-valued rank, together with
local obligations at states satisfying the relational invariant:

| Mode | Required local behavior |
| --- | --- |
| Left | Left guard enabled; couple the left body with the unchanged right point mass; preserve the invariant and strictly decrease rank |
| Right | Symmetric obligation |
| Both | Both guards enabled; exactly couple the two bodies and preserve the invariant |
| Done | Both guards false |

One-sided exact coupling to a point mass forces the advancing body to have total mass
one. The rank decreases on every supported unilateral successor. Joint steps may reset
it to any natural number. This proves progress through unilateral phases without a
uniform rank bound across all states and without assuming that the entire joint loop
terminates. Infinite joint execution remains possible.

The implementation selects one local joint witness at each relevant pair of states,
then uses that same kernel throughout the product loop. The key projection theorem
`Prob.pushforward_loopSem` proves both inequalities:

1. Each finite product approximation projects below the full original semantics.
2. Each finite original approximation lies below the projection of the full product
   semantics. Its proof inducts on original fuel and then on the rank of passive steps.

Increasing-limit continuity finishes the equality. Equal fuel on both sides is not
assumed. Neither the final marginal equations nor global losslessness are premises of
the scheduler theorem. The resulting coupling retains the invariant and both exit
conditions; weighted and pRHL rules expose this result to clients.

For Set outcomes, `SetLoopProjection.image_loopSem` proves both set inclusions by the
same fuel/rank argument. `SetAsyncSchedule` accepts an explicit one-step joint set
with local image equations and invariant/rank properties. Its `couples` theorem and
`quad_while_async_couple` establish mixed bitotal matching. This is distinct from the
pre-existing weak-atom `rhl_while_async`, whose universal partial-correctness reading
does not need bitotal matching or these progress obligations.

## Generic scalar loops and schedules

`Generic/Loops/Semantics.lean` defines full least-fixed-point iteration once over an
`IterationModel`. The weighted factory constructs this interface from
`SummationSemiring` and `OmegaSummationSemiring`: scalar summation, zero as bottom,
monotonicity, and increasing-limit continuity are explicit requirements. Exact
support equivalences and commutative multiplication are not premises.

`Generic/Loops/Synchronous.lean` proves synchronous exact couplings from one coherent
increasing family of product executions. `Generic/Loops/Asynchronous.lean` generalizes the
ranked mixed proof: `Algebra.Weighted.AsyncSchedule.isCoupling_loop` establishes both
exact full-loop marginals, and `Generic.prhl_while_async` and
`Generic.quad_couple_while_async` expose the result. The unilateral rank condition,
arbitrary joint rank resets, and allowance for joint divergence are unchanged.

The passive marginal is a point weight with total scalar weight one. In ENNReal this
forces a unilateral step to be probabilistically lossless; in other models it means
the corresponding scalar identity, not a claim about probability. The theorem derives
the final marginal equations from local premises in all cases.

The same generic schedule in `Examples/Algebra/AsynchronousCountdown.lean` alternates joint weighted
steps and unilateral deterministic bookkeeping. Its instantiated clients recover
Boolean outcomes, extended-natural counts, ENNReal weights, and tropical costs.
All five [scalar instances](semiring-models.md), including noncommutative finite-word
languages, meet the generic theorem assumptions.

`Bridges/Set.lean` and `Bridges/Probability.lean` equate their respective concrete
full loops with shared iteration. `Bridges/Boolean.lean` also preserves full Set execution under
Boolean encoding and equates exact Boolean couplings with bitotal Set couplings.
The guarded unrolling client remains available under its existing `Prob` API.

## Clients and limits

The Set client counts down by one versus two. The probabilistic-language clients use
different counter strides and align fresh random draws while one side performs extra
deterministic bookkeeping. Their observed sum distributions agree for every sample
count. An independent countdown proof establishes mass one for the faster loop, and
the proved coupling transfers mass one to the slower loop. Reversing a schedule
exchanges left and right phases.
The examples also check joint divergence and failure boundaries for missing progress
or mass preservation. The later [randomized-search case](randomized-search.md) couples
fresh trials before success and consumes the full scan's remaining trials unilaterally
after early exit. It retains exact outcome probabilities and proves a strict-saving
event bound. The ENNReal pushforward helpers live in `Prob/Coupling/Observation.lean`;
their scalar-parametric counterparts live in `Algebra/Weighted/Observation.lean`.
`Generic/Loops/Support.lean` contains the weighted unfolding and support-invariant
lemmas. The ranked full-loop projection theorems remain in the asynchronous modules.

The original `AsyncSchedule` rule supports ranked finite catch-up between joint
steps. Its natural-rank premise does not cover unbounded retry phases. The separate
distributional-observer rule below supplies almost-sure phase erasure without
changing the original coupling API.

Random draws in the original coupling clients align jointly. Sampling later against an already
fixed passive value must still satisfy the one-sided coupling obligation; the scheduler
does not provide anticipatory sampling. More general control-state scheduling and
arbitrary fair schedulers remain extensions; alignment completeness is outside the plan.

## Asynchronous distributional reconstruction

`Prob/Logic/AsyncReconstruction.lean` allows hidden random state to be reconstructed
while either program waits. A proof supplies a common control state `s : σ`, its
guard `G`, transition kernel `K`, invariant `P`, and two **distribution-valued**
observers `C : σ → Weight α` and `D : σ → Weight β`. These observers need not be
deterministic projections. They retain the conditional joint laws of hidden state.

For each observer, each active control step is either:

- **Visible:** all states supported by the observer enable the corresponding
  program guard, and `K(s) >>= C = C(s) >>= k` reproduces its body step.
- **Silent:** `K(s) >>= C = C(s)` preserves that observer's entire law.

The two observers choose independently: left-only, right-only, and joint progress
are possible. At a control exit their supported program states must also exit.
The invariant is preserved on supported control transitions. Progress through
silent phases is checked independently for each observer.

`RankedObservation` requires a natural rank that decreases on every supported
silent successor. Visible steps may reset the rank. Its soundness theorem in
`Semantics/RankedObservation.lean` establishes

```text
loopSem(G,K,s) >>= C = C(s) >>= loopSem(g,k).
```

This works for raw weights and does not assume whole-loop termination. The
existing deterministic `pushforward_loopSem` is recovered by taking
`C(s) = pure(π(s))`.

`ProbabilisticObservation` instead supplies an explicit silent guard and proves
that `loopSem(silent,K,s)` has mass one on valid starts. It requires normalized
observers. `Semantics/ProbabilisticObservation.lean` proves the same equality for
the original event loop: the theorem does not assume equality of an accelerated
block program with that loop. The lower-bound argument stops at the next visible
step; local preservation, phase termination, and finite observation mass justify
this stopping operation. PR2's `loopSem_probability_of_potential` discharges the
phase premise using a finite expected-step potential. Other proofs of phase
termination can also be supplied, even when expected phase length is infinite.

The relational rules `quad_reconstruct_while_ranked` and
`quad_reconstruct_while_probabilistic` combine the two observer correspondences.
Their precondition `reconstructionPair P C D` admits arbitrary common input
weights `ω` supported in `P`, with `μ = ω >>= C` and `ν = ω >>= D`.
At control exits, a final reconstruction kernel `B` must satisfy
`D(s) = C(s) >>= B`. The resulting judgment establishes `Generic.lifted B`
on the two complete outputs. Both full-loop observation equalities are proved
from local premises. Joint nontermination remains possible.

### Checked prefetch clients

`Examples/Probability/AsyncReconstruction/Prefetch.lean` implements two flat loops.
The reference samples and commits one history-dependent token per iteration.
The implementation alternates a random launch into a pending slot and a commit
that consumes it. The latent control state records whether a token is ready,
but the token itself lives in the ready-phase reconstruction distribution.

The launch step is silent for the reference observer and visible for the concrete
observer; commit is visible for both. The pending distribution depends on the
committed history. Local launch/commit squares and rank `1 → 0` instantiate the
ranked rule. `prefetch_quad` proves the full-loop contract;
`run_eq_reference` preserves the full final state, including the empty slot.
Its exact-law proof allows raw weights; normalized models yield mass one.

`Retry.lean` lets a launch fail and remain empty before trying again. Its success
probability `θ(history)` may depend on history; the assumptions are
`0 < θ(history) ≤ 1`, without a uniform lower bound. The reciprocal potential
`1/θ(history)` proves each launch phase has finite expected work and terminates
almost surely. The probabilistic reconstruction rule then establishes the full
retrying loop's exact law and almost-sure termination for every finite token budget.
`no_strict_silent_rank` proves that a positive self-loop prevents the old
supported-successor rank obligation. `run_zero_success` checks loss of terminating
mass when launch can never succeed.

Per-history finite phase cost does **not** imply a finite expected total runtime
over random histories. That needs additional integrability or a uniform success
bound. The client makes no wall-clock or speedup claim. It isolates a buffering
operation relevant to the decoder and worker pool; those existing full case-study
proofs are not automatically rederived through the new rule.

### Why the side conditions matter

`Boundary.lean` checks that a normalized silent self-loop preserves its observation
locally but loses it globally. Rank descent or phase termination therefore cannot
be omitted.

It also verifies a fair stop-or-double process. The phase stops almost surely
with expected duration at most two, and the unbounded capital observer is
preserved at every step. Nevertheless its observed value is zero on every exit.
Thus almost-sure completion and a harmonic observation alone do not justify exact
observation preservation. Normalization supplies sufficient boundedness in the
implemented rule; other boundedness or uniform-integrability criteria would need
their own proofs.

## Validation

The eight original alignment modules are root-imported. Their historical
`./scripts/check.sh` check passed on 2026-09-19:
1,570 build jobs, 2,143 library declarations, no proof placeholders, and standard
axioms only. Independent source review checked the two projection arguments, the
unrolling/cofinality proof, and the actual program outputs used by the certificate.
The shared iteration, generic synchronous/asynchronous proofs, and scalar clients
are now root-imported as well and checked by the same build and axiom gate. The
historical declaration count above predates that generalization.
The integrated generalization check passed on 2026-09-21: 1,613 build jobs and 3,088
library declarations, no proof placeholders, and standard axioms only.
