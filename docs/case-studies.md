# Ten case studies

Each row names the Lean result to start with, a rule it uses and the mathematical
obligation specific to the program. The [dependency check](../scripts/DerivationGate.lean)
follows these results through their helper lemmas. The [walkthrough](walkthrough.md)
explains the different judgments.

| Study and result | Rule or library result | What the application proves |
| --- | --- | --- |
| [Speculative decoding](#speculative-decoding) · `decoder_cost_quad` | `quad_recursion_guarded` | Buffer transitions preserve the target law and respect the work budget. |
| [Parallel sampling](#parallel-sampling) · `collector_contract` | `accounting_derivation` via soundness | Worker events preserve the accounting invariant. |
| [Early-exit search](#early-exit-search) · `search_derivation` | `Derives.while_ranked` | The hit distribution satisfies a recurrence as the budget decreases. |
| [Rejection sampling](#rejection-sampling) · `costed_reporting_contract` | `CostQuad.seq` | The expected decrease in potential pays for a trial. The reserve covers reporting. |
| [Prefetching](#prefetching) · `retry_quad` | `quad_reconstruct_while_probabilistic` | A retry preserves the reference observation. The silent phase ends almost surely. |
| [Expert capacity](#expert-capacity) · `random_quota_derivation` | `bind_fiberLaw` | The quota probabilities count exactly the subsets with those quotas. |
| [Rollout filtering](#rollout-filtering) · `refill_contract` | `Retry.adaptive` via `refill_exact` | The accepted weights determine both normalized laws and expected trial costs. |
| [Top-p sampling](#dual-pivot-top-p-sampling) · `sampler_contract` | `Retry.adaptive` | Each change of pivots retains the same relative weights on accepted tokens. |
| [Dropout replay](#dropout-replay) · `seeded_derivation` | `Derives.rnd_map` | Each saved interval reconstructs the cached mask. |
| [Importance correction](#importance-correction) · `corrected_training_iff` | `CostQuad.of_derivation` | In this model no target mass is missing at caps of 3/2 or higher. |

## Early-exit search

[Search](../RelationalOutcomeLogic/Examples/Probability/Search.lean) compares
a full scan with stopping at the first hit. If each independent trial misses
with probability `q`, the failure branch has mass `q^n`. The success mass is
given by a recurrence and the two add to one.

* `scan_derivation` proves each law by a decreasing remaining budget.
  `search_derivation` pairs the exact runs and splits failure from success.
  `result_split` applies soundness at a concrete start. Both classes
  retain a mass and a bound on consumed work.
* `schedule` provides a different proof. The two sides draw together until
  success. The full scan then drains its budget alone. Restricting this joint
  to each event transfers the failure and success probabilities to early exit.
* `drain_executes` proves that the faulty implementation counts down after
  its first draw without changing the saved answer. `cached_executes`
  composes that proof with the draw and guard. Reusing the draw makes
  the failure probability `q` for positive budgets. For `0 < q < 1` and
  `n > 1` this differs from `q^n`. `cached_outcome_spec_refuted` lifts the
  observable discrepancy to the proposed program contract.

## Rejection sampling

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

## Prefetching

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
`rejection_budget_iff` identifies the rejection probability with the
smallest mismatch budget in an equality coupling of the two token laws.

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

## ML systems

The five examples below compare policies in exact discrete models. The linked
systems motivate the choices of policy and observation. The Lean files define
their own programs, including deliberate faulty variants. Establishing
correspondence with a deployed kernel, floating-point implementation or
particular random number generator remains separate work.

Two reusable results do much of the work.

* [Conditioning](../RelationalOutcomeLogic/Prob/Conditioning.lean) gives
  `approxCouple_eq_iff`. For probability laws μ and ν, the smallest probability
  that any joint execution must spend on unequal pairs is the sum of
  `max(μ(x) - ν(x), 0)`. The upper bound pairs common mass identically and
  couples the residuals independently. The lower bound tests the event
  `μ(x) > ν(x)`. The proof works for arbitrary discrete laws. Conditioning on
  a positive event costs exactly the mass of its complement.
* [Retry](../RelationalOutcomeLogic/Prob/Retry.lean) gives `Retry.adaptive`.
  Split each normalized trial into a retry kernel and a success weight
  `c(i) • w`, where the factor is at least one and can vary with control
  state `i`. For positive finite mass `m` of `w`, the pending observer
  predicts `normalize w` and a returned value predicts itself. A trial
  preserves this prediction in expectation. A potential of `1/m` while
  pending and zero at exit pays for each pass and proves termination.
  The silent-loop rule now transfers the prediction to the returned law.
  For independent fresh trials, `Retry.refill_exact` proves equality in
  the work bound by unfolding the stopped cost once.

### Expert capacity

[DeepSpeed's MoE layer](https://deepspeed.readthedocs.io/en/latest/_modules/deepspeed/moe/layer.html)
offers random token selection when routing to experts.
[ExpertCapacity](../RelationalOutcomeLogic/Examples/Probability/ExpertCapacity.lean)
asks what happens if a globally uniform selection without replacement is
implemented with fixed local quotas.

Take four tokens, two per GPU, and two available slots. Choosing one token
independently on each GPU gives four possible selections. A global draw has
six. Every token is included with probability 1/2 in both programs
(`token_marginals`). The global draw puts both slots on one GPU with probability
1/3. The local policy makes this impossible (`same_shard`).

`fixed_quota_iff` computes the optimal mismatch for any finite pool and feasible
quota constraint by counting excluded subsets. The repair in
`random_quota_derivation` first samples the counts in proportion to the number
of selections realizing each count, then samples uniformly within that group.
In the example, the first GPU gets 0, 1 or 2 slots with probabilities 1/6, 2/3
and 1/6. The proof uses `bind_fiberLaw` to reassemble the distribution.
It leaves efficient computation of those counts to an implementation.

### Rollout filtering

[TAILROLL](https://arxiv.org/abs/2611.22206) studies early termination of GRPO
rollouts. [DAPO group filtering in verl](https://verl.readthedocs.io/en/v0.5.x/algo/dapo.html)
discards groups with constant rewards. [RolloutFiltering](../RelationalOutcomeLogic/Examples/Probability/RolloutFiltering.lean)
combines these concerns in a four-slot model.

Each attempt draws a fresh fair prompt A or B and four independent fair
binary rewards. A successes finish first. B has equal latencies. Compare
keeping the first two launched with keeping the first two completed, breaking
ties in launch order. Discard constant pairs and shuffle the remaining pair.
On A the race passes precisely when there is one success among four.

| Observation | Launch order | Completion order |
| --- | ---: | ---: |
| Pass probability on A | 1/2 | 1/4 |
| Pass probability on B | 1/2 | 1/2 |
| Overall pass probability | 1/2 | 3/8 |
| Probability of A after refill | 1/2 | 1/3 |
| Probability of order 01 after refill | 1/2 | 1/2 |
| Expected groups attempted per retained pair | 2 | 8/3 |
| No group retained after three attempts | 1/8 | 125/512 |

`prompt_law` multiplies each prompt's prior by its pass rate and divides by
the overall pass rate. `prompt_preserved_iff` makes the test precise for any
prompt and group spaces. Each supported prompt must pass at the overall
rate. `independent_choice` gives a safe scheduling case for two identically
distributed worker groups chosen by an independent latency coin.

`scheduling_bias` compares the actual unbounded loops. The order marginal
admits an equality coupling while the prompt and order together do not.
`batch_contract` extends the result of a refill to independent repetitions
for any finite batch quota. Both this study and parallel sampling use
[`iid`](../RelationalOutcomeLogic/Prob/Sampling.lean). `Retry.refill_exhaustion`
derives the cap result from finite approximations of the same loop.
Work counts attempts. Their durations may differ.

### Dual-pivot top-p sampling

[NucleusSampling](../RelationalOutcomeLogic/Examples/Probability/NucleusSampling.lean)
models the [FlashInfer dual-pivot algorithm](https://flashinfer.ai/2025/03/10/sampling.html).
For a normalized finite vocabulary and `0 < p ≤ 1`, keep a token if the mass
of strictly heavier tokens is below `p`. This includes the entire boundary
tie group. Sampling uses exact weights and a normalized categorical primitive.

1. `start` brackets the cutoff between zero and the maximum weight. Each pass
   samples above the lower pivot. After a rejection, `advance` tests the
   midpoint between the sampled weight and the previous upper pivot.
2. `retained` proves that restricting the live pool to eligible tokens gives
   exactly the original nucleus. This establishes the common success weight
   required by `Retry.adaptive`. `nucleus_mass` lower-bounds its mass by `p`.
3. `sampler_contract` pairs the loop with one ideal normalized draw. It
   bounds expected proposal passes by `1/p`. Independently, every rejection
   eliminates at least the sampled token, so `safe_cap` permits one pass per
   initially live token and a final guard test. This is a conservative cap.

For weights `(0.6, 0.3, 0.1)` and `p = 0.8`, the most likely token should
have probability 2/3. Returning it on the first rejection gives 7/10.
`first_pass` connects this shortcut to the actual initial transition.
`fallback_repair` shows why a fresh normalized nucleus draw works on rejection.

### Dropout replay

[Transformer Engine issue 3834](https://github.com/NVIDIA/TransformerEngine/issues/3834)
reports inconsistent gradients during CUDA Graph replay.
[DropoutReplay](../RelationalOutcomeLogic/Examples/Probability/DropoutReplay.lean)
compares a cache of forward masks with a stack of saved tape offsets and widths.
The trace records observations for the proof. Neither program reads it.

`seeded_derivation` couples tapes once. At each operation `view_step` shows
that reading each saved interval reconstructs the cached stack. This holds
through nested checkpoints, intervening RNG advances and backward pops.
`trace_equal` applies soundness to obtain equality of the joint trace and
next cursor for any discrete tape law.

For a fault, read the live cursor during backward instead. With two independent
fair bits the individual masks still look fair, but the mismatch probability
is 1/2. `optimal_error` proves this is tight. The scalar example takes
`x = 1`, `y = 2 m x` and loss `y²/2`. The computed gradient is
`4 m_forward m_backward`, so its expectation falls from 2 to 1.
This loss was chosen to expose the effect of correlation.

### Importance correction

[ImportanceCorrection](../RelationalOutcomeLogic/Examples/Probability/ImportanceCorrection.lean)
uses the one-sided clipping question from [verl rollout correction](https://verl.readthedocs.io/en/latest/algo/rollout_corr.html).
Let P be the target and Q the rollout law. Score each sample by
`min(P(x)/Q(x), c)`. Its raw contribution is `min(P(x), c Q(x))`, even when
Q assigns zero probability to x.

`score_derivation` applies the scoring action to Q and leaves P unchanged.
Its `oplus` postcondition pairs the covered part exactly, then records zero
on the rollout side against the missing weight on the target side.
`payoff` reads this as an exact bias identity for any nonnegative observable.
Without clipping, exact correction requires every target outcome to have
rollout support. With a cap, `exact_iff` requires `P(x) ≤ c Q(x)` everywhere.

Apply this to launch order as P and the completion race as Q.
The largest ratio is 3/2 on A. At cap one, only 5/6 of the target weight
is covered. `clipping_gap` identifies the missing 1/6 as the optimal
mismatch probability between the original two training laws. Renormalizing
the scored result would change the estimator studied here.

The combined proof starts with `refill_contract`. Its intermediate assertion
retains both normalized laws and their separate work budgets. `scored_contract`
sequences it with `score_derivation` using `CostQuad.seq`. At any sufficient cap
the residual vanishes, so `CostQuad.post` combines the two pieces into an
equality coupling. Conversely, any such contract implies the ratio bound
when evaluated at the initial states. Thus `corrected_training_iff` shows
exactly when the weighted output agrees while still accounting for 8/3
expected attempts on the race side and 2 on the launch side. The cost unit
counts group attempts only. Scoring receives no additional charge.

```lean
import RelationalOutcomeLogic.Examples.Probability.ImportanceCorrection
open RelOL RelOL.Prob
open RelOL.Prob.RolloutFiltering RelOL.Prob.ImportanceCorrection

#check corrected_training_iff

example : approxCouple (1/6) Eq (trained false) (trained true) :=
  (rollout_error _).mpr le_rfl

example : Coupled Eq (corrected (trained false) (trained true) 2) (trained false) := by
  apply (rollout_repair 2).mpr
  rol_num
```
