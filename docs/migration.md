# Migration guide

Use the [theorem index](theorem-index.md) to find current statements. Each
arrow below maps an old name to its replacement. The documentation checks
resolve the target of every rename.

## Command proofs

Existing applications of `Derives.consequence`, `top`, `bot`, `conj`, `ex`,
`split`, `ite_left_pos` and `ite_left_neg` keep their names and argument order.
These names now denote theorems. For proofs by induction on `Derives`,
handle the constructors in the [primitive rule table](walkthrough.md#the-primitive-rules).
Use `adapt` for assertion reasoning, `splitFam` for binary and indexed splits,
and `branch` with its Boolean argument for the two guard cases.

The root import still includes every example. To use the library alone,
import `RelationalOutcomeLogic.Logic`. Independent draws now live in
`Prob.Sampling`. The parallel sampler re-exports the former names.

- `RelOL.Prob.ParallelSampling.iid` → `RelOL.Prob.iid`
- `RelOL.Prob.ParallelSampling.iid_probability` → `RelOL.Prob.iid_probability`

## Weight calculations

`Speculative.residual` and `ImportanceCorrection.missing` now use the
same `excess` definition. Proofs that unfold either definition can add
`excess` to their simplification set. The equality
`a - min a b = a - b` (`tsub_min`) relates the two expressions.
The parallel sampler’s `conditional` and the positive-rejection branch of
`Speculative.correction` now unfold through `normalize`.

## Shared weights

Probability weights use a single universe for the state types. New iteration
models supply monotonicity of addition and preservation of increasing limits.

- `RelOL.Weight.bind_assoc` → `RelOL.Algebra.Weighted.bind_assoc` (`RelOL.Weight` is now
  `Weighted.Weight ℝ≥0∞` and the old name remains available as an export)

## Generic rules and probability

`RelOL.Prob` re-exports the generic rules. Command judgments are now
`quad P (sem c) (sem d) Q` and `prhl R (sem c) (sem d) S`.

- `RelOL.Prob.quad` → `RelOL.Generic.quad`
- `RelOL.Prob.quadSem` → `RelOL.Generic.quadSem`
- `RelOL.Prob.quad_skip` → `RelOL.Generic.quad_skip`
- `RelOL.Prob.quad_seq` →
  `RelOL.Generic.quad_seq`
- `RelOL.Prob.quad_oplus` → `RelOL.Generic.quad_split`
- `RelOL.Prob.quad_couple_of_pointwise`, `RelOL.Prob.quad_couple_assign`,
  `RelOL.Prob.quad_couple_sample` → `RelOL.Generic.quad_couple`
- `RelOL.Prob.quad_couple_ite` → `RelOL.Generic.prhl_ite` with `RelOL.Generic.prhl_iff_quad`
- `RelOL.Prob.quad_couple_while` → `RelOL.Generic.quad_couple_while`
- `RelOL.Prob.quad_couple_while_left`, `RelOL.Prob.quad_couple_while_right` →
  `RelOL.Prob.prhl_while_left`, `RelOL.Prob.prhl_while_right` with `prhl_iff_quad`
- `RelOL.Prob.IsCoupling`, `RelOL.Prob.Coupled`, `RelOL.Prob.IsCoupling.bind`,
  `RelOL.Prob.Coupled.bind` → `RelOL.Algebra.Weighted.IsCoupling`,
  `RelOL.Algebra.Weighted.Coupled`, `RelOL.Algebra.Weighted.IsCoupling.bind`,
  `RelOL.Algebra.Weighted.Coupled.bind` (likewise every marginal, pushforward and
  event-mass lemma)
- `RelOL.Prob.IsCoupling.restrict`, `RelOL.Prob.Coupled.split_mass` →
  `RelOL.Algebra.Weighted.IsCoupling.restrict`, `RelOL.Algebra.Weighted.Coupled.split_mass`
- `RelOL.Prob.couple` → `RelOL.Generic.couple`
- `RelOL.Prob.AsyncSchedule.isCoupling_loop` →
  `RelOL.Algebra.Weighted.AsyncSchedule.isCoupling_loop`
- `RelOL.Prob.pushforward_loopSem` → `RelOL.Algebra.Weighted.pushforward_loopSem`
- `RelOL.Prob.BugCert`, `RelOL.Prob.BugCert.refutes`, `RelOL.Prob.MassDeficitCert.refutes`,
  `RelOL.Prob.MassDeficitCert.of_bounds`, `RelOL.Prob.BugCert.refutes_of_observation` →
  `RelOL.Generic.BugCert`, `RelOL.Generic.BugCert.refutes`,
  `RelOL.Generic.MassDeficitCert.refutes`, `RelOL.Generic.MassDeficitCert.of_bounds`,
  `RelOL.Generic.BugCert.refutes_of_observation`
- `RelOL.Prob.loopSem_eq_lfp` → `RelOL.Generic.loopSem_eq_lfp`
- `RelOL.Prob.bind_loopSem_eq_tsum_exits` → `RelOL.Generic.bind_loopSem_eq_osum`
  (with `RelOL.Weight.osum_eq_tsum`)
- `RelOL.Prob.finiteCases`, `RelOL.Prob.quadSem_finiteCases` → `RelOL.Generic.finiteCases`,
  `RelOL.Generic.quadSem_finiteCases`
- `RelOL.Prob.sem_guarded_unroll` → `RelOL.Generic.sem_guarded_unroll`
- `RelOL.Prob.quadSem_while_fam` → `RelOL.Generic.quad_while_fam`
- `RelOL.Prob.quad_while_fam` → `RelOL.Generic.Cmd.quad_while_fam`
- `RelOL.Prob.SumConverges`, `RelOL.Prob.SumConverges.exactly` →
  `RelOL.Generic.SumConverges`, `RelOL.Generic.SumConverges.exactly`
- `RelOL.Prob.SumConverges.massEq`, `RelOL.Prob.SumConverges.couple`,
  `RelOL.Prob.SumConverges.expectation_le` → `RelOL.Generic.SumConverges.massEq`,
  `RelOL.Generic.SumConverges.couple`, `RelOL.Generic.SumConverges.expectation_le`
- `RelOL.Prob.SumConverges.reconstruction` → `RelOL.Generic.SumConverges.lifted`
- `RelOL.Prob.SumConverges.strengthen`, `RelOL.Prob.SumConverges.weaken` →
  `RelOL.Generic.SumConverges.consequence`
- `RelOL.Prob.quad_lifted_while`, `RelOL.Prob.bind_loopSem_reconstruction`,
  `RelOL.Prob.bind_loopSem_ranked` → `RelOL.Generic.quad_lifted_while`,
  `RelOL.Algebra.Weighted.bind_loopSem_reconstruction`,
  `RelOL.Algebra.Weighted.bind_loopSem_ranked`
- `RelOL.Prob.RankedObservation`, `RelOL.Prob.reconstructionPair`,
  `RelOL.Prob.quad_reconstruct_while_ranked` → `RelOL.Generic.RankedObservation`,
  `RelOL.Generic.reconstructionPair`, `RelOL.Generic.quad_reconstruct_while_ranked`
- `RelOL.Prob.prhlSem`, `RelOL.Prob.prhl` → `RelOL.Generic.prhl`
- `RelOL.Prob.prhl_iff_quad`, `RelOL.Prob.prhlSem_iff_quadSem` → `RelOL.Generic.prhl_iff_quad`
- `RelOL.Prob.prhl_seq`, `RelOL.Prob.prhl_ite`, `RelOL.Prob.prhl_while`,
  `RelOL.Prob.prhl_while_async`, `RelOL.Prob.quad_couple_while_async` →
  `RelOL.Generic.prhl_seq`, `RelOL.Generic.prhl_ite`, `RelOL.Generic.prhl_while`,
  `RelOL.Generic.prhl_while_async`, `RelOL.Generic.quad_couple_while_async`
- `RelOL.Prob.prhl_ite_left`, `RelOL.Prob.prhl_ite_right` → `RelOL.Generic.prhl_ite_left`,
  `RelOL.Generic.prhl_ite_right`
- `RelOL.Prob.BugCert.refutes_prhl` → `RelOL.Generic.BugCert.refutes_prhl`
- `RelOL.Prob.prhl_congr` → rewrite with `RelOL.Generic.sem_guarded_unroll`
- `RelOL.Prob.Coupled.support_couple` → `RelOL.Algebra.Weighted.Coupled.support_couple`
- `RelOL.Generic.ennreal_coupled_iff`, `RelOL.Generic.ennreal_prhl_commands_iff`,
  `RelOL.Generic.weight_loopSem_eq` (Bridges/Probability) → removed, the two sides are
  now the same constants
- The `weight_*_eq` simp lemmas → `RelOL.Algebra.Weighted.outcome_bind`
- `RelOL.Algebra.Weighted.IsCoupling.loopSem` (old synchronous proof) →
  `RelOL.Algebra.Weighted.coupled_loop`, now a corollary of the asynchronous rule

## Set and reachability

Both state types share one universe. Convert the generic guard and sum
premises using `RelOL.set_supportedIn_iff` and `RelOL.set_osum_eq`.

- `RelOL.quad` → `RelOL.Generic.quad` on `sem c`
- `RelOL.quadSem` → `RelOL.Generic.quadSem`
- `RelOL.quadSem_conseq`, `RelOL.quad_conseq` → `RelOL.Generic.quadSem_consequence`,
  `RelOL.Generic.quad_consequence`
- `RelOL.quadSem_sym`, `RelOL.quad_sym` →
  `RelOL.Generic.quadSem_swap`, `RelOL.Generic.quad_swap`
- `RelOL.quadSem_comp` → `RelOL.Generic.quadSem_seq`
- `RelOL.quadSem_false` →
  `RelOL.Generic.quadSem_rbot`
- `RelOL.quadSem_rtop`, `RelOL.quadSem_conj`, `RelOL.quadSem_disj`, `RelOL.quadSem_exists`,
  `RelOL.quad_rtop`, `RelOL.quad_empty_left`, `RelOL.falsification`, `RelOL.denial` →
  `RelOL.Generic.quadSem_rtop`, `RelOL.Generic.quadSem_conj`, `RelOL.Generic.quadSem_disj`,
  `RelOL.Generic.quadSem_exists`, `RelOL.Generic.quad_rtop`, `RelOL.Generic.quad_empty_left`,
  `RelOL.Generic.falsification`, `RelOL.Generic.denial`
- `RelOL.quadSem_split`, `RelOL.quad_split` → `RelOL.Generic.quadSem_split`,
  `RelOL.Generic.quad_split`
- `RelOL.rempty` → `RelOL.Generic.emp`
- `RelOL.quad_rempty` → `RelOL.Generic.quad_empty`
- `RelOL.oplus`, `RelOL.rtop`, `RelOL.exactly`, `RelOL.entail`, `RelOL.RAssn.swap` →
  `RelOL.Generic.oplus`, `RelOL.Generic.rtop`, `RelOL.Generic.exactly`,
  `RelOL.Generic.entail`, `RelOL.Generic.RAssn.swap`
- `RelOL.oplus_drop` → `RelOL.Generic.oplus_mono` with `RelOL.Generic.entail_rtop`
- `RelOL.quad_skip`, `RelOL.quad_seq`, `RelOL.quad_choice_sync`, `RelOL.quad_ite_pos`,
  `RelOL.quad_ite_neg`, `RelOL.quad_ite`, `RelOL.quad_ite_left_pos`, `RelOL.quad_ite_left_neg`,
  `RelOL.quad_while_unroll_left`, `RelOL.quad_while_unroll_right`, `RelOL.quad_diverge_left`,
  `RelOL.quad_while_left`, `RelOL.quad_while_inv`, `RelOL.quad_while_fam` →
  `RelOL.Generic.Cmd.quad_skip`, `RelOL.Generic.Cmd.quad_seq`, `RelOL.Generic.Cmd.quad_choice`,
  `RelOL.Generic.Cmd.quad_ite_pos`, `RelOL.Generic.Cmd.quad_ite_neg`,
  `RelOL.Generic.Cmd.quad_ite`, `RelOL.Generic.Cmd.quad_ite_left_pos`,
  `RelOL.Generic.Cmd.quad_ite_left_neg`, `RelOL.Generic.Cmd.quad_while_unroll_left`,
  `RelOL.Generic.Cmd.quad_while_unroll_right`, `RelOL.Generic.Cmd.quad_diverge_left`,
  `RelOL.Generic.Cmd.quad_while_left`, `RelOL.Generic.Cmd.quad_while_inv`,
  `RelOL.Generic.Cmd.quad_while_fam` (all exported into `RelOL`)
- `RelOL.Converges` → `RelOL.Generic.SumConverges` (with `RelOL.set_osum_eq`)
- `RelOL.loopIter`, `RelOL.loopSem`, `RelOL.loopHom`, `RelOL.loopSem_eq_lfp` →
  `RelOL.Generic.loopIter`, `RelOL.Generic.loopSem`, `RelOL.Generic.loopHom`,
  `RelOL.Generic.loopSem_eq_lfp` (exported into `RelOL` with Set-specific unfolding lemmas)
- `RelOL.loopIter_mono`, `RelOL.loopIter_mono_succ` → `RelOL.Generic.loopIter_monotone`
- `RelOL.loopIter_subset_sem` → `RelOL.loopIter_subset_loopSem`
- `RelOL.sem_while_eq_lfp` → `RelOL.Generic.loopSem_eq_lfp`
- `RelOL.sem_while_unfold` →
  `RelOL.sem_while_pos`, `RelOL.sem_while_neg`
- `RelOL.semLift_while_eq_unroll`,
  `RelOL.sem_while_eq_unroll` → `RelOL.Generic.sem_while_eq_unroll`
- `RelOL.sem_while_true_skip` → `RelOL.sem_while_true`
- `RelOL.LoopFree` → `RelOL.Cmd.Total` (for `RelOL.sem_nonempty`, `RelOL.semLift_nonempty`,
  `RelOL.rhl_iff_quad_atom`)
- `RelOL.Generic.set_empty_eq`, `RelOL.Generic.set_add_eq`, `RelOL.Generic.set_pure_eq`,
  `RelOL.Generic.set_bind_eq`, `RelOL.Generic.set_supportedIn_iff` → `RelOL.set_empty_eq`,
  `RelOL.set_add_eq`, `RelOL.set_pure_eq`, `RelOL.set_bind_eq`, `RelOL.set_supportedIn_iff`
- `RelOL.Generic.set_oplus_eq`, `RelOL.Generic.set_emp_eq`, `RelOL.Generic.set_exactly_eq`,
  `RelOL.Generic.set_quadSem_eq`, `RelOL.Generic.set_quad_eq`, `RelOL.Generic.set_quad_split`,
  `RelOL.Generic.set_loopIter_eq`, `RelOL.Generic.set_loopSem_eq` (Bridges/Set) → removed,
  the two sides are now the same constants (`RelOL.setOutcomeModel`)
- `RelOL.Generic.BooleanBridge.coupled_iff`, `RelOL.Generic.BooleanBridge.decode`,
  `RelOL.Generic.BooleanBridge.encode_loopSem` → `RelOL.SetEncoding.coupled_iff`,
  `RelOL.SetEncoding.decode`, `RelOL.SetEncoding.encode_loopSem`
- `RelOL.SetLoopProjection`, `RelOL.SetAsyncSchedule.leftProjection`,
  `RelOL.SetAsyncSchedule.rightProjection` → `RelOL.SetAsyncSchedule.couples`, which applies
  `RelOL.Algebra.Weighted.coupled_loop_async` through `RelOL.SetAsyncSchedule.toWeighted`
- `RelOL.triple_conseq_via_relational`, `RelOL.triple_seq_via_relational`,
  `RelOL.triple_split_via_relational`, `RelOL.triple_choice_via_relational`,
  `RelOL.embedU_entail` → removed. The OL rules are proved directly and the judgments
  agree by `RelOL.triple_iff_quadSem`

## Set encoding

- `RelOL.BooleanBridge.coupled_iff`, `RelOL.BooleanBridge.decode`,
  `RelOL.BooleanBridge.encode_loopSem` → `RelOL.SetEncoding.coupled_iff`,
  `RelOL.SetEncoding.decode`, `RelOL.SetEncoding.encode_loopSem`

## Case studies

Parallel sampling now uses a ranked observation. Each job's value, acceptance
and duration are sampled together at launch. The proof counts a launch as a
reference step if the earlier jobs have yet to fill the quota. Ticks, commits
and surplus launches leave the reference state unchanged. The collector still
commits jobs in launch order.

An optional cap controls both programs. The tally records the accepted values,
remaining quota and committed count. With a finite cap, a nonzero remaining
quota on exit indicates exhaustion. This split works even at zero acceptance.
With positive acceptance and no cap, the expected committed count is exactly
`quota / acceptance`. At exit, at most `window - 1` launched jobs remain
uncommitted.

- `RelOL.Prob.ParallelSampling.freshCollector`, `RelOL.Prob.ParallelSampling.uncappedCollector` →
  `RelOL.Prob.ParallelSampling.collector` (an optional budget)
- `RelOL.Prob.ParallelSampling.batchCollector` → removed
- `RelOL.Prob.ParallelSampling.event_loop_quad`,
  `RelOL.Prob.ParallelSampling.event_reconstruction_quad`,
  `RelOL.Prob.ParallelSampling.poolFuel_quad`,
  `RelOL.Prob.ParallelSampling.poolKernelLayer_contract` →
  `RelOL.Prob.ParallelSampling.observation`, `RelOL.Prob.ParallelSampling.run_view`,
  `RelOL.Prob.ParallelSampling.run_quad`
- `RelOL.Prob.ParallelSampling.freshCollector_contract`,
  `RelOL.Prob.ParallelSampling.freshCollector_split` →
  `RelOL.Prob.ParallelSampling.collector_coupled`,
  `RelOL.Prob.ParallelSampling.collector_capped_contract`
- `RelOL.Prob.ParallelSampling.uncapped_outcome_quad`,
  `RelOL.Prob.ParallelSampling.uncapped_outcome_contract` →
  `RelOL.Prob.ParallelSampling.collector_contract`
- `RelOL.Prob.ParallelSampling.uncappedCollector_answer`,
  `RelOL.Prob.ParallelSampling.uncappedCollector_record`,
  `RelOL.Prob.ParallelSampling.uncappedCollector_probability` →
  `RelOL.Prob.ParallelSampling.collector_values`, `RelOL.Prob.ParallelSampling.collector_tally`,
  `RelOL.Prob.ParallelSampling.collector_probability`
- `RelOL.Prob.ParallelSampling.uncappedCollector_expected_committed` →
  `RelOL.Prob.ParallelSampling.collector_expected_committed`
- `RelOL.Prob.ParallelSampling.uncappedCollector_expected_started_le`,
  `RelOL.Prob.ParallelSampling.uncappedCollector_expected_started_le_of_potential` →
  `RelOL.Prob.ParallelSampling.collector_expected_started`
- `RelOL.Prob.ParallelSampling.duplicate_population_contract_refuted`,
  `RelOL.Prob.ParallelSampling.completionRace_population_contract_refuted` →
  `RelOL.Prob.ParallelSampling.duplicate_refuted`,
  `RelOL.Prob.ParallelSampling.completionRace_refuted`
- `RelOL.Prob.ParallelSampling.validateLookahead_quad` → `RelOL.Prob.ParallelSampling.validate_quad`

In speculative decoding, `RelOL.Prob.Speculative.Accounted` and
`RelOL.Prob.Speculative.resultSpec` now take the width policy. For a budget
of `n` output tokens and widths bounded by `K`, the `CostQuad` contract gives
expected bounds of `n` target calls and `K * n` draft tokens. The draft count
includes proposals discarded during verification.

- `RelOL.Prob.Speculative.RoundLaw.roundWithBudget` → `RelOL.Prob.Speculative.RoundLaw.round`, which
  takes the budget (the old `round p q K h` is `round p q K (K + 1) h`)
- `RelOL.Prob.Speculative.RoundLaw.roundWithBudget_stats` →
  `RelOL.Prob.Speculative.RoundLaw.round_stats`
- The `_count`, `_emitted`, `_isProbability`, `_count_contract`, `_emitted_contract` lemmas →
  `RelOL.Prob.Speculative.RoundLaw.round_count`, `RelOL.Prob.Speculative.RoundLaw.round_emitted`,
  `RelOL.Prob.Speculative.RoundLaw.round_isProbability`,
  `RelOL.Prob.Speculative.RoundLaw.round_count_contract`,
  `RelOL.Prob.Speculative.RoundLaw.round_emitted_contract`
- `RelOL.Prob.Speculative.RoundLaw.expected_accepted_clipped`,
  `RelOL.Prob.Speculative.RoundLaw.expected_emitted_clipped`,
  `RelOL.Prob.Speculative.RoundLaw.expected_emitted_clipped_geometric_sum`,
  `RelOL.Prob.Speculative.RoundLaw.expected_emitted_clipped_rate_one` →
  `RelOL.Prob.Speculative.RoundLaw.expected_accepted`,
  `RelOL.Prob.Speculative.RoundLaw.expected_emitted`,
  `RelOL.Prob.Speculative.RoundLaw.expected_emitted_geometric_sum`,
  `RelOL.Prob.Speculative.RoundLaw.expected_emitted_rate_one`
- `RelOL.Prob.Speculative.RoundLaw.delayed_count`,
  `RelOL.Prob.Speculative.RoundLaw.delayed_emitted_count`,
  `RelOL.Prob.Speculative.RoundLaw.delayed_stats_budget` →
  `RelOL.Prob.Speculative.RoundLaw.delayed_stats`
- `RelOL.Prob.Speculative.decoder_quantitative_quad_family` →
  `RelOL.Prob.Speculative.decoder_cost_quad` for complete runs. The proof combines
  the output law with `RelOL.Prob.Speculative.decode_accounted` and allows a
  continuation to charge for the output tokens.
- `RelOL.Prob.Speculative.decode_trace_bound`, `RelOL.Prob.Speculative.fixed_draft_bound` →
  `RelOL.Prob.Speculative.Accounted.traces`, `RelOL.Prob.Speculative.decode_draft_bound`
- `RelOL.Prob.Speculative.two_token_targetCalls`, `RelOL.Prob.Speculative.two_token_firstRoundSize`,
  `RelOL.Prob.Speculative.firstRoundSize` → `RelOL.Prob.Speculative.two_token_packets` on
  `RelOL.Prob.Speculative.Run.packets`
- `RelOL.Prob.Speculative.wrongFallbackVerify` → `RelOL.Prob.Speculative.verifyWith`
- `RelOL.Prob.Speculative.corrected_output_contract`,
  `RelOL.Prob.Speculative.wrongFallback_output_contract_refuted` →
  `RelOL.Prob.Speculative.step_outcome_quad`,
  `RelOL.Prob.Speculative.wrongFallback_outcome_contract_refuted`
- `RelOL.Prob.Speculative.secretStep`, `RelOL.Prob.Speculative.acceptanceLeak`,
  `RelOL.Prob.Speculative.packetSizeLeak`, `RelOL.Prob.Speculative.secretRun`,
  `RelOL.Prob.Speculative.fullRun_packet_contract_refuted` →
  `RelOL.Prob.Speculative.secret_packet_contract_refuted`
- `RelOL.Prob.Speculative.bufferedRelease_payload`,
  `RelOL.Prob.Speculative.bufferedRelease_correct`,
  `RelOL.Prob.Speculative.bufferedRelease_packet_private` →
  `RelOL.Prob.Speculative.bufferedRelease_law`, `RelOL.Prob.Speculative.bufferedRelease_private`
- `RelOL.Prob.Speculative.adaptive_quantitative_example` →
  `RelOL.Prob.Speculative.adaptive_example` and `RelOL.Prob.Speculative.adaptive_work`
- `RelOL.Prob.Speculative.perfect_round_expected_emitted_clipped` →
  `RelOL.Prob.Speculative.perfect_round_expected_emitted`
- `RelOL.Prob.Speculative.perfect_two_token_run`,
  `RelOL.Prob.Speculative.expected_perfect_two_token_calls`, `RelOL.Prob.Speculative.zero_budget` →
  `RelOL.Prob.Speculative.perfect_single_round`,
  `RelOL.Prob.Speculative.expected_perfect_single_round_calls`,
  `RelOL.Prob.Speculative.decode_zero_budget`
