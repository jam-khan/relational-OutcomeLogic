# Weighted semantics contract

The baseline weighted development, including shared algebra and semiring generalization, is complete.
The [repository organization](architecture.md) records the current module boundaries
and eight-PR development plan. PR1 adds outcome-family iteration for ENNReal weights;
PR2 adds compositional expected-cost contracts and finite-cost termination proofs;
PR3 adds ranked and almost-sure asynchronous distributional reconstruction.
The existing Set logic remains the regression reference. The weighted development includes assertions, exact
couplings, quantitative refutation, and a probabilistic while-language with synchronous
loop soundness. The pRHL embedding adds core and one-sided rules, with explicit
whole-loop losslessness for loop-versus-skip reasoning. Guarded unrolling and ranked
mixed asynchronous rules now preserve the complete terminating semantics.
The [theorem guide](theorem-guide.md) connects these APIs to the complete
correctness/refutation case.

## Shared algebra and constructed scalar models

`OutcomeModel M` supplies additive outcomes and Kleisli sequencing. Shared assertion
and judgment proofs live in `Generic/Assertions.lean`, `Generic/Judgment.lean`, and
`Generic/Rules.lean`. `Bridges/Set.lean` instantiates these operations with Set union;
`Bridges/Probability.lean` uses ENNReal addition. Each bridge proves compatibility
with its concrete assertion and judgment API.

The separate scalar factory constructs `Algebra.Weighted.Weight K α := α → K`.
`SummationSemiring K` extends the assumptions on a semiring with an explicit arbitrary
sum and its zero, singleton, addition, product-index, Fubini, and multiplication laws.
From these scalar laws, the development proves pure/bind, additive choice, scaling,
mass, exact marginals, and supported coupling composition. The coupling theorems are
proved from the construction; they are not fields assumed by an interface.
Multiplication need not commute. Moving a left scalar through a continuation requires
an explicit commutation premise.

`OmegaSummationSemiring K` additionally records a complete order with zero as bottom,
monotonicity, and the increasing-limit laws needed for iteration. It constructs an
`IterationModel`, whose single loop development proves unfolding and least-fixed-point
semantics. Generic exact-coupling rules cover synchronous and ranked mixed asynchronous
loops. `PositiveSummation` and `NoZeroDivisors` are separate assumptions for exact
support equivalences; coupling composition and the generic loop rules do not need them.

Five actual instances are supplied: Boolean reachability, ENNReal weights, extended
natural trace counts, tropical minimum cost, and languages of finite traces. Each has
a proved canonical finite-subsum interpretation. Probability normalization is still
a predicate on ENNReal weights. Tropical inequalities use reverse numerical order;
language multiplication concatenates words and is noncommutative. See the
[model comparison and checked clients](semiring-models.md).

`Bridges/Set.lean` and `Bridges/Probability.lean` identify their concrete full loops
with shared iteration. The probability bridge additionally equates ENNReal
couplings and pRHL judgments with the shared definitions. `Bridges/Boolean.lean`
also proves that Boolean weighted sequencing and full loops recover Set execution,
and exact Boolean marginals recover bitotal Set coupling. Existing specialized theorem
names and probabilistic commands remain available.

Generic finite-event bounds in `Algebra/Weighted/Events.lean` and
`MassDeficitCert`/`BugCert` in `Generic/Refutation.lean` work in the chosen scalar
order. Their proofs derive finite-event bounds from the summation laws and
monotonicity; they need no additional finite-event axiom. The count and tropical
clients use these certificates to reject a route deletion with unchanged possible
destination states. The sections below retain the ENNReal-specific probability contract.

## Baseline

The pre-change checkout was `af4bac907d0af27e7e38ca779857d33735d63603`, with the
previous infrastructure-audit notes present as untracked files. Its full check passed:
651 build jobs, 1,217 library declarations, no proof placeholders, standard axioms only.
The existing Set semantics, rules, compiler, heterogeneous models, and examples are
regression requirements for the weighted extension.

Lean and Mathlib remain pinned to v4.32.1. The audit established that Mathlib already
supplies the required summation and order theory. No external dependency is needed for
this stage. Adapted ideas from the audited libraries are identified in
[`notes/infrastructure-audit.md`](../notes/infrastructure-audit.md).

## Carrier and operations

`RelOL.Weight α := α → ℝ≥0∞` contains arbitrary nonnegative weights, including infinite
weights and total mass greater than one. Zero, addition, scalar multiplication, and
order are inherited pointwise. The raw carrier is a complete lattice.

- `Weight.pure a` places weight one at `a` and zero elsewhere.
- `Weight.bind μ k b = ∑' a, μ a * k a b` defines discrete sequencing.
- `Weight.support μ = {a | μ a ≠ 0}` records possible outcomes.
- `Weight.mass μ = ∑' a, μ a` records total weight.
- `Weight.IsSubprob μ` means `mass μ ≤ 1`.
- `Weight.IsProbability μ` means `mass μ = 1`.

Addition is total in the raw carrier. The probability mass bound is a separate
predicate, proved invariant under the probabilistic language. Unrestricted
nondeterministic addition must not be silently interpreted as normalized probability
choice. Randomized choices are expressed through sampling kernels with mass one.

The weighted API proves algebraic pure/bind laws directly; it does not install a new
global `Monad` instance on the function-type abbreviation.

## Exact couplings and nontermination

For a subprobabilistic program, mass is termination probability; missing mass records
nontermination. Zero denotes no terminating outcomes. Every sampling primitive carries
a proof of normalization; loops may produce a subdistribution.

The implemented relational lifting `Prob.Coupled R μ ν` uses an actual joint weight `J`:

```text
∀ a, ∑' b, J (a, b) = μ a
∀ b, ∑' a, J (a, b) = ν b
J (a, b) ≠ 0 → R a b
```

These exact marginals imply equal total mass. Both sides may diverge, including the
zero/zero case, but unequal termination probabilities cannot be related this way.
In particular, comparison with `skip` from a unit-mass initial state requires
termination mass one on the other side. Asynchronous one-sided phases need mass-preservation
obligations. Divergence-insensitive/star liftings are different semantics and must
not be substituted under the same name.

This is the contract used by the implemented pRHL bridge.
Matching supports alone is insufficient: distributions can share their support while
assigning different weights. The checked fair/biased coin example has identical supports
and unit total mass, but no equality coupling. Exact equality coupling is equivalent to
equality of the weights.

`Prob.IsCoupling` exposes the joint witness and both marginal equations. Its laws
include zero, pure, diagonal, relation weakening, addition, common scaling, and bind.
The bind construction sequences the outer joint with a joint continuation at each
supported pair. Reordering nonnegative sums proves both exact marginals; the support
law proves the output relation. This construction uses no division and therefore
applies to raw weights, including infinite weights. It does not assert a general
conditional-distribution or transitive-gluing theorem.

The one-way support bridge recovers the existing Set coupling from any weighted
coupling. The fair/biased example refutes the converse.

## Weighted assertions and splitting

`Prob.RAssn α β` is a predicate on pairs of weights. `emp` requires both weights to
be zero; `exactly` fixes the two weights; `massEq p q` fixes their total masses.
`atomW R` checks all pairs of supported outcomes and allows zero weights; `atom R`
also requires positive mass on both sides. These Cartesian atoms are distinct from
existential joint-coupling assertions `Prob.couple R`.

`oplus P Q` splits both weights by addition into a part satisfying `P` and a part
satisfying `Q`. Its laws include associativity, commutativity, an empty unit, and
consequence. Splitting two exact mass assertions adds their masses. In particular,
a fair coin cannot satisfy two unit-mass pieces. Components may share a state, but
their weights must add to the original weight at that state.

Adding two coupling assertions combines their joint witnesses and preserves the
corresponding relation disjunction. Scaling is a common scalar image on both sides;
it does not assume that zero or infinite scalars can be cancelled.

## Quantitative refutation certificates

`Weight.eventMass μ A` sums the weight of a finite event `A`. For an exact
`R`-coupling, finite events satisfy the necessary condition:

```text
(∀ a ∈ A, ∀ b, R a b → b ∈ B)  ⇒  eventMass μ A ≤ eventMass ν B
```

`Prob.MassDeficitCert R μ ν` stores the two events, a proof of that image-cover
condition, and the strict reverse inequality. Its `refutes` theorem rules out every
exact `R`-coupling. Only the events need to be finite; the carriers and total weights
may be infinite. The proof does not subtract infinite quantities or normalize weights.

The constructor `MassDeficitCert.of_bounds` accepts a certified lower bound on the
left event mass and an upper bound on the right event mass, with a strict gap between
them. Underapproximations on both sides do not establish the required right upper bound.
For a relation disjunction, a certificate also refutes additive splitting into the
corresponding coupling assertions, via `MassDeficitCert.refutes_oplus`.

The fair/biased coin certificate uses `A = B = {false}`: the fair coin assigns mass
`1/2`, while the biased coin assigns `1/4`. Every equality-related partner of `false`
is `false`, so the smaller right mass prevents an equality coupling even though both
coins have identical supports and total mass one.

`Prob.quadSem F G P Q` is the language-independent weighted semantic judgment.
`Prob.BugCert F G R` stores a concrete pair of initial states and a mass-deficit
certificate for their actual outputs from unit weights. Its `refutes` theorem also
requires proof that these initial weights satisfy `P`; it then refutes the judgment
with coupling postcondition `R`. Stronger postconditions can be refuted by entailment.
The sampling example instantiates this judgment with bind and the fair/biased kernels.

These are sound certificates, checked by Lean. Certificate discovery is optional
follow-on work; completeness for all failed couplings is outside the current plan.
The certificate proofs need no
Strassen theorem and are independent of the probabilistic syntax and loop rules.

## Observations and internal contracts

`Prob.pushforward f μ` maps each state to its deterministic observation and aggregates
the resulting weights. It preserves mass, addition, scaling, and increasing limits.
`Coupled.pushforward` transports exact couplings through compatible left/right maps,
and `quadSem.observe` transports a judgment through a postcondition implication.
Pushforward and coupling transport live in `Prob/Coupling/Observation.lean`;
judgment transport and observed certificates live in `Prob/Refutation/Observation.lean`.
The asynchronous marginal proof depends only on the observation algebra, without
importing refutation machinery. Existing theorem names are retained.

`BugCert.refutes_of_observation` lets a certificate for observed outputs refute an
internal weighted contract. The certificate's concrete inputs must satisfy the
precondition, and the contract must imply the observed coupling. No injectivity or
normalization assumption is added. In the search case this refutes the very same
`resultSpec` proved for the correct optimization, replacing early exit with cached
randomness. See [the case study](randomized-search.md).

## Increasing limits and algebraic boundaries

The mass and bind continuity theorems require increasing sequences. Bind is continuous
in either argument; if both input weights and continuations increase, it preserves
their common-index limit. These facts support the implemented Kleene loop semantics.

The checked counterexamples show:

- duplicating a unit weight changes it, so addition is not idempotent;
- adding two subprobabilities need not preserve the mass bound;
- taking the pointwise supremum of two incomparable subprobabilities need not preserve
  the mass bound;
- mass and bind need not preserve arbitrary binary suprema.

Subprobabilities are closed under increasing sequential limits and under bind by
subprobability continuations. They are not treated as a pointwise complete lattice.
ENNReal's convention `0 * ∞ = 0` is retained. Cancellation, division, and normalization
require separate hypotheses and are outside this stage.

The synchronous loop proof constructs a coherent increasing family of joint witnesses.
A coupling chosen independently for each marginal approximation would not establish
that hypothesis. `IsCoupling.iSup` explicitly requires monotonicity of the joint chain
and proves preservation of both exact marginals and the support relation.

## Probabilistic commands and synchronous loops

`Prob.Cmd α` supplies skip, deterministic state updates, normalized sampling,
sequencing, conditionals, and while over a generic state type. The two sides of a
judgment may use different state types. There is no unrestricted additive branching
command; sampling accepts a kernel only with a proof that every input produces total
mass one.

`sem` maps a starting state to its terminating output weights. `semLift` executes a
command from a weighted input using bind. Every command preserves the subprobability
bound, and its lifted semantics cannot increase total mass. Loop-free commands preserve
all input mass. Addition and scaling remain laws of the lifted raw-weight semantics.

A loop starts with a zero approximation. The next approximation returns a unit weight
when the guard is false, or executes the body followed by the previous approximation
when the guard is true. These approximations increase; their supremum equals the
least fixed point of the loop functional. Increasing-limit continuity proves unfolding
and subprobability preservation. Terminating outcomes satisfy the negated guard;
a guard that is always true produces zero terminating weight.

The synchronous rule requires the guards to agree at related states and the body to
preserve the relation on guarded inputs. The proof selects one body-joint kernel,
then executes its product loop. Each product approximation has exactly the two
separate program approximations as marginals. Its increasing limit yields the loop
coupling, with the invariant and both exit conditions. Neither losslessness nor a
finite iteration bound is assumed.

`Prob.Logic.Rules` lifts these facts into weighted judgments: consequence, skip, sequencing,
additive splitting, common scaling, assignment, sampling, synchronized conditionals,
and synchronous while.

The coin-retry example repeatedly samples a fair coin until its stopping value occurs.
It proves almost-sure termination and that every finite approximation has mass strictly
less than one. Two loops with opposite Boolean encodings are related using the sampling
and while rules. Additional examples prove a joint-divergence specification and reject
comparing divergence with terminating skip.

## Outcome-family loops

`Prob.quadSem_while_fam` in `Prob/Logic/OutcomeLoop.lean` accepts arbitrary
relational outcome assertions over ENNReal weights. Its command-language wrapper
is `Prob.quad_while_fam`. The assertions distinguish outcomes still executing
from newly exited outcomes:

```text
φ n implies both guards; ψ n implies both exit conditions
quadSem (bind · k) (bind · l) (φ n) (φ (n+1) ⊕ ψ (n+1))
SumConverges ψ Q
--------------------------------------------------------
quadSem (bind · while(g,k)) (bind · while(h,l)) (φ 0 ⊕ ψ 0) Q
```

`SumConverges ψ Q` requires every pair of layer sequences satisfying `ψ n` to
have their **pointwise countable sums** satisfy `Q`. The layers can overlap in
output support; their weights add. They are newly exited pieces, not cumulative
finite approximants. `Prob/Semantics/LoopOutcomes.lean` proves that each finite
loop approximant collects the corresponding finite sum, then takes its increasing
limit. Taking the supremum of the individual exit pieces would be incorrect.

`Prob/Logic/Convergence.lean` provides closure lemmas for exact outcomes, prescribed
masses, nonnegative expectation equalities/bounds, fixed reconstruction kernels,
and exact couplings. Consequence and conjunction let clients combine these
guarantees. Coupling witnesses for **fresh layers** may be independently chosen
and summed; this does not assert monotonicity of unrelated witnesses for cumulative
approximants.

The rule is synchronous at the level of active body steps. It does not require
normalization, almost-sure termination, a finite iteration bound, or equal total
mass on the two sides. Such properties must follow from the selected assertions
and convergence proof. In particular, lossless bodies can still loop forever.
Expectation closure concerns counters in terminating outcomes; a general expected
runtime rule that accounts for unfinished execution is supplied separately below.

`Examples/Probability/OutcomeLoops/Rejection.lean` derives the joint law of the
rejection count and accepted value for two different state representations. Its
program-specific premise is a local active/exit split, consumed by the family
rule; full-loop equality is a conclusion. The exact law permits arbitrary raw
weights. Normalized proposals with positive acceptance imply almost-sure
termination; zero acceptance has no terminating outcomes.
`OutcomeLoops/Boundary.lean` checks overlapping exit support and termination
boundaries. The existing Set, scalar-generic coupling, and reconstruction rules
remain available; this PR does not generalize the family rule to every scalar model.

## Compositional expected cost

`Prob/Semantics/ExpectedCost.lean` separates work from terminating outcomes.
For guard `g`, body kernel `k`, step charge `c`, and exit continuation `f`, its
finite approximations are

```text
C₀(s) = 0
Cₙ₊₁(s) = if g(s) then c(s) + E[k(s), Cₙ] else f(s)
costSem(g,k,c,f,s) = supₙ Cₙ(s).
```

A continuing execution pays before the next transition, even when it never
returns. `costSem_eq_running_add_terminal` proves the exact decomposition into
accumulated work and `E[loopSem(g,k,s),f]`. The local obligations
`c(s) + E[k(s),V] ≤ V(s)` on continuing states and `f(s) ≤ V(s)` on exits imply
`costSem ≤ V`. These algebraic results permit arbitrary ENNReal weights and costs.

`Prob/Semantics/ExpectedTermination.lean` proves that **normalized transitions**
and **finite expected unit-step cost** imply termination mass one. Consequently a
finite potential that pays one unit at every continuing step proves almost-sure
termination. No whole-loop losslessness or geometric waiting-law premise is used.
The theorem is sufficient, not complete: almost-sure termination may have infinite
expected steps, and zero-cost steps provide no progress guarantee.

`Prob/Logic/Cost.lean` packages an outcome kernel and its expected accumulated
work as `CostedKernel`. Composition is

```text
(F ; G).cost(s) = F.cost(s) + E[F.run(s), G.cost]
F.wp(f,s) = F.cost(s) + E[F.run(s), f].
```

`CostQuad` carries an arbitrary relational outcome assertion together with an
expected potential budget on each side. `CostQuad.seq` threads both the assertion
and remaining budgets through a continuation. `CostQuad.while_fam` combines the
local outcome-family split, additive convergence, and local potential obligations
in one loop rule. The budgets scale with input mass; a partially returning first
computation charges its continuation only on returned weight. These are separate
left/right expected bounds, not a general relational difference-of-cost rule.
The cost field retains a mean, not the joint distribution of cost and output.

Checked clients are:

- `OutcomeLoops/Quantitative.lean`: joint rejection-count/value laws and expected
  proposal budgets through `CostQuad.while_fam`, followed by a priced continuation
  through `CostQuad.seq`; finite potential gives almost-sure termination.
- `ParallelSampling/Quantitative.lean`: remaining quota divided by acceptance
  probability proves the flat proposal loop's work and termination bounds. A
  counter potential and the existing record correspondence transfer the budget
  to the real worker pool. Its public contract uses this derivation.
- `SpeculativeDecoding/Quantitative.lean`: indexed recursion retains the target
  law and all nonnegative linear combinations of round/draft budgets through
  arbitrary verified continuations. Acceptance-sensitive expected emission
  identities remain separate round-level results.

The zero-acceptance rejection loop has output mass zero and infinite unit cost.
`OutcomeLoops/CostBoundary.lean` also checks finite cost with mass-dropping
transitions, free divergence, and half-mass sequencing. Charges model abstract
operations; correspondence to executable instrumentation remains PR8.

## pRHL embedding and one-sided rules

`Prob.prhl R c d S` requires an exact `S`-coupling of the output subdistributions
from every pair of starting states satisfying `R`. `prhl_iff_quad` proves:

```text
prhl R c d S ↔ quad (couple R) c d (couple S)
```

The generic `prhlSem_iff_quadSem` proves the corresponding result for arbitrary
discrete kernels, independently of command syntax. Its forward direction sequences
the input coupling with pointwise output couplings; its reverse direction specializes
to point masses. Both directions cover raw input weights without normalization.

The core pRHL rules are obtained through the weighted rules. One-sided assignment,
sampling, conditionals, loops, and symmetry are also exposed. `LosslessOn P c` requires
total output mass one at every starting state in `P`. For a loop against skip, the
whole loop must be lossless on the appropriate projection of the relational invariant.
The body must preserve the relation against skip at guarded states. The proof first
establishes invariant and exit support, then combines that support property with
whole-loop losslessness to obtain an exact coupling against the unchanged point mass.

Checked examples derive an unbounded synchronous retry coupling through the new rules,
and derive retry versus skip in both directions over different state types. A divergent
loop with a lossless body refutes even the universally true postrelation against skip,
demonstrating why the whole-loop condition cannot be dropped. `MassDeficitCert.refutes_prhl`
and `BugCert.refutes_prhl` transport quantitative refutation; the fair/biased example
uses the existing finite-event certificate to reject an actual pRHL sample specification.

This is a semantic equivalence with named admissible rules for the current language.
An inductive derivation translation and external procedure/module interfaces remain
optional separate work. The semiring factory now provides `Generic.prhl_iff_quad` for
arbitrary admissible scalar kernels and compatibility with this concrete bridge. See the
[rule inventory and scope](prhl-subsumption.md).

## Guarded unrolling and ranked mixed scheduling

Guarded two-iteration unrolling preserves full raw-weight loop semantics. Its positive
approximations equal the original approximations at the cofinal indices `2 * n + 1`.
No losslessness premise is needed. The Boolean-OR accumulator client has a separate
mass-one proof and a certified faulty variant whose observed false probability changes
from one half to one quarter while its observed support stays the same.

`Prob.AsyncSchedule` selects left-only, right-only, joint, or done modes. Local body
couplings preserve the invariant; unilateral couplings also decrease a natural rank
and have the passive point mass as an exact marginal. The latter forces mass one for
the advancing body. Done requires both guards false. Joint steps may reset the rank
and may lose mass through matched divergence; no uniform rank bound or global loop
termination is required.

The implementation fixes one joint body kernel. `pushforward_loopSem` proves the
complete projection equality by two inequalities: finite joint approximants project
below the original limit, and finite original approximants lie below the projected
joint limit. The reverse direction inducts on original fuel and on rank for passive
steps. `AsyncSchedule.isCoupling_loop` then establishes both exact terminal marginals
and the invariant with exit conditions. These equations are conclusions, not schedule
premises. The corresponding Set theorem proves exact outcome-set images and bitotal
coupling, extending the existing weak-atom partial-correctness rule.

The rank requirement covers finite unilateral catch-up between joint steps. It does
not cover arbitrary almost-surely terminating unilateral phases with self-loops.
The separate PR3 reconstruction rule below provides that extension for normalized
distributional observers. Random draws in the original coupling clients align jointly.
See [loop alignment](loop-alignment.md) for the theorem inventory and examples.

## Asynchronous reconstruction

`Prob/Logic/AsyncReconstruction.lean` relates two loops through distribution-valued
observers of common control states. Each observer locally either reproduces a
program step or preserves its law while that program waits. Hidden samples can
therefore be introduced by a unilateral transition and retained conditionally
until consumption. The proof chooses and verifies these local squares; it does
not synthesize a scheduler or reconstruction distribution.

Ranked observation correspondence works over raw ENNReal weights. Probabilistic
observation correspondence requires normalized observers and almost-sure completion
of each silent phase. PR2 potentials can prove the phase premise. Both versions
establish the original full-loop laws and permit joint divergence. The combined
judgment accepts arbitrary initial mixtures and relates final outcomes by a
reconstruction kernel. These rules are ENNReal-specific; the scalar-generic
state-coupling scheduler remains available separately.

The [alignment guide](loop-alignment.md#asynchronous-distributional-reconstruction)
gives the exact premises and flat prefetch/retry clients. Checked counterexamples
show why progress and bounded observations matter. The retry proof permits
history-dependent positive success without a uniform bound; it proves whole-run
almost-sure termination for a finite token budget, not finite total expected work
under every such model.

## Validation

`RelationalOutcomeLogic.lean` imports the weighted modules so `./scripts/check.sh`
checks their proofs and includes all their declarations in the existing axiom gate.
The gate permits only `propext`, `Classical.choice`, and `Quot.sound` transitively.
The Set development must continue to pass without changing its semantics or examples.

The historical observation/API check passed on 2026-09-21: 1,578 build jobs and 2,321
library declarations, all using only the permitted standard axioms. Shared-algebra,
scalar-instance, and generic-loop modules are also included in the current root import
and gate; this historical count does not include them.
The integrated generalization check passed on 2026-09-21: 1,613 build jobs and 3,088
library declarations, no proof placeholders, and standard axioms only.

The total-summation factory is a stated class of admissible models, not an encoding of
every TOPLAS partial semiring. Finite-word languages describe terminating traces only.
Continuous probability, approximate couplings, mixed demonic/probabilistic choice,
operational adequacy, and completeness are not supplied by this generalization.

The [theorem guide](theorem-guide.md) records the current APIs and limitations;
the [study checkpoint](study/README.md) provides the reading and proof exercises.
