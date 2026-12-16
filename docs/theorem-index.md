# Theorem index

Headline declarations, grouped by layer and module. `scripts/check-index.py`
(run by `scripts/check.sh`) fails if a backticked `RelOL.*` name above the
Renames section does not exist. Record a rename as `old` → `new` under
Renames; only the new name is checked.

## Algebra

- Outcome: `RelOL.OutcomeModel`, `RelOL.OutcomeModel.bind_assoc`,
  `RelOL.OutcomeModel.SupportedIn`, `RelOL.IterationModel`, `RelOL.OutcomeModel.osum`
- Semiring: `RelOL.Algebra.SummationSemiring`, `RelOL.Algebra.PositiveSummation`,
  `RelOL.Algebra.OmegaSummationSemiring`
- Weighted: `RelOL.Algebra.Weighted.Weight`, `RelOL.Algebra.Weighted.bind_assoc`,
  `RelOL.Algebra.Weighted.outcomeModel`, `RelOL.Algebra.Weighted.weightedIterationModel`,
  `RelOL.Algebra.Weighted.supportedIn_iff`
- Coupling: `RelOL.Algebra.Weighted.IsCoupling`, `RelOL.Algebra.Weighted.Coupled`,
  `RelOL.Algebra.Weighted.IsCoupling.bind`, `RelOL.Algebra.Weighted.Coupled.bind`

## Generic

- Rules: `RelOL.Generic.quad`, `RelOL.Generic.quadSem`, `RelOL.Generic.quad_skip`,
  `RelOL.Generic.quad_seq`, `RelOL.Generic.quad_choice`, `RelOL.Generic.quad_split`,
  `RelOL.Generic.quadSem_split`, `RelOL.Generic.quadSem_conj`, `RelOL.Generic.quadSem_disj`,
  `RelOL.Generic.quadSem_exists`, `RelOL.Generic.quadSem_rtop`, `RelOL.Generic.quadSem_rbot`,
  `RelOL.Generic.quad_empty_left`, `RelOL.Generic.finiteCases`,
  `RelOL.Generic.quadSem_finiteCases`
- Loops: `RelOL.Generic.loopSem_eq_lfp`, `RelOL.Generic.loopSem_guardedDouble`,
  `RelOL.Generic.SumConverges`, `RelOL.Generic.SumConverges.exactly`,
  `RelOL.Generic.bind_loopSem_eq_osum`, `RelOL.Generic.quad_while_fam`,
  `RelOL.Generic.quad_boundedRec`, `RelOL.Generic.quad_recursion_family`,
  `RelOL.Algebra.Weighted.loopSem_support_invariant`
- Language: `RelOL.Generic.Cmd`, `RelOL.Generic.Cmd.assign`, `RelOL.Generic.sem`,
  `RelOL.Generic.sem_guarded_unroll`, `RelOL.Generic.Cmd.quad_ite`,
  `RelOL.Generic.Cmd.quad_ite_left_pos`, `RelOL.Generic.Cmd.quad_while_unroll_left`,
  `RelOL.Generic.Cmd.quad_diverge_left`, `RelOL.Generic.Cmd.quad_while_left`,
  `RelOL.Generic.Cmd.quad_while_fam`, `RelOL.Generic.Cmd.quad_while_inv`
- Coupling: `RelOL.Generic.couple`, `RelOL.Generic.prhl`, `RelOL.Generic.prhl_iff_quad`,
  `RelOL.Generic.prhl_seq`, `RelOL.Generic.prhl_ite`, `RelOL.Generic.prhl_case`,
  `RelOL.Generic.prhl_ite_left`, `RelOL.Generic.quad_couple_symm`
- Refutation: `RelOL.Generic.falsification`, `RelOL.Generic.denial`,
  `RelOL.Generic.refute_quad`, `RelOL.Generic.BugCert`, `RelOL.Generic.BugCert.refutes`,
  `RelOL.Generic.MassDeficitCert.refutes`, `RelOL.Generic.MassDeficitCert.of_bounds`,
  `RelOL.Generic.MassDeficitCert.refutes_prhl`, `RelOL.Generic.BugCert.refutes_prhl`,
  `RelOL.Generic.BugCert.refutes_of_observation`
- Reconstruction: `RelOL.Generic.quad_lifted`, `RelOL.Algebra.Weighted.bind_loopSem_ranked`,
  `RelOL.Algebra.Weighted.pushforward_loopSem`,
  `RelOL.Algebra.Weighted.bind_loopSem_reconstruction`, `RelOL.Generic.quad_lifted_while`,
  `RelOL.Generic.RankedObservation`, `RelOL.Generic.reconstructionPair`,
  `RelOL.Generic.quad_reconstruct_while_ranked`
- Asynchronous: `RelOL.Algebra.Weighted.AsyncSchedule.isCoupling_loop`,
  `RelOL.Generic.prhl_while_async`, `RelOL.Generic.quad_couple_while_async`,
  `RelOL.Algebra.Weighted.AsyncSchedule.sync`, `RelOL.Algebra.Weighted.coupled_loop`,
  `RelOL.Generic.prhl_while`

## Set

The structural and command rules are the generic ones, exported into `RelOL`.

- Model: `RelOL.setOutcomeModel`, `RelOL.setIterationModel`, `RelOL.set_bind_eq`,
  `RelOL.set_supportedIn_iff`, `RelOL.set_suboutcome_iff`, `RelOL.set_osum_eq`,
  `RelOL.loopSem_unfold`, `RelOL.BooleanBridge.decode`, `RelOL.BooleanBridge.encode_loopSem`
- Assertions: `RelOL.RAssn`, `RelOL.atom`, `RelOL.atomW`, `RelOL.oplusFam`,
  `RelOL.atom_oplus_top_iff`, `RelOL.couple`, `RelOL.couple_iff_witness`,
  `RelOL.couple_iff_oplusFam`, `RelOL.not_couple_iff`, `RelOL.couple_of_atom`,
  `RelOL.couple_strict`, `RelOL.couple_oplus_top`, `RelOL.coupleNE_oplus_top_iff`,
  `RelOL.oplus_couple_eq`, `RelOL.oplus_coupleL_eq`, `RelOL.oplus_coupleNE_iff`,
  `RelOL.loopSem_couple`, `RelOL.loopSem_coupleL`, `RelOL.BooleanBridge.coupled_iff`
- Language: `RelOL.Cmd`, `RelOL.Cmd.assign`, `RelOL.Cmd.Total`, `RelOL.semLift`,
  `RelOL.sem_nonempty`, `RelOL.quad_of`, `RelOL.quad_apply`
- Rules: `RelOL.quadSem_splitFam`, `RelOL.quad_splitFam`, `RelOL.quad_assign_any`,
  `RelOL.quad_assign`, `RelOL.quad_choice_left`, `RelOL.quad_choice_right`,
  `RelOL.quad_underapprox`, `RelOL.quad_while_fuel`, `RelOL.quadSem_atom_iff`
- Rules, couplings: `RelOL.quadSem_couple_lift_iff`, `RelOL.quadSem_coupleL_lift_iff`,
  `RelOL.quad_couple_of_LR`, `RelOL.quad_assign_couple`, `RelOL.quad_choice_couple`,
  `RelOL.quad_ite_couple_async`, `RelOL.quad_while_couple`, `RelOL.quad_while_coupleL`,
  `RelOL.quad_while_left_couple`, `RelOL.quad_while_left_couple_needs_termination`,
  `RelOL.SetAsyncSchedule.toWeighted`, `RelOL.SetAsyncSchedule.couples`,
  `RelOL.quad_while_async_couple`
- Metatheory: `RelOL.BugCert`, `RelOL.BugCert.refutes`, `RelOL.OrphanCert`,
  `RelOL.quadSem_comp_complete`, `RelOL.seq_couple_incomplete`,
  `RelOL.enumeration_incomplete`, `RelOL.not_atom_enum`, `RelOL.oplus_atom_iff_cover`,
  `RelOL.bad_pair_does_not_refute`

## Prob

- Model: `RelOL.Weight`, `RelOL.Weight.IsProbability`, `RelOL.Weight.IsSubprob`,
  `RelOL.Weight.bind_const_of_isProbability`, `RelOL.Weight.restrict`
- Assertions: `RelOL.Prob.RAssn`, `RelOL.Prob.massEq`, `RelOL.Prob.finiteCases_intro`,
  `RelOL.Algebra.Weighted.IsCoupling.restrict`, `RelOL.Algebra.Weighted.Coupled.split_mass`,
  `RelOL.Algebra.Weighted.Coupled.pure_right_iff`,
  `RelOL.Algebra.Weighted.Coupled.expectation_eq`, `RelOL.Generic.SumConverges.massEq`,
  `RelOL.Generic.SumConverges.couple`, `RelOL.Generic.SumConverges.expectation_le`,
  `RelOL.Generic.SumConverges.lifted`
- Language: `RelOL.Prob.Cmd`, `RelOL.Prob.Cmd.sample`, `RelOL.Prob.Cmd.Normalized`,
  `RelOL.Prob.semLift`, `RelOL.Prob.sem_isSubprob`, `RelOL.Prob.sem_isProbability`,
  `RelOL.Prob.loopSem_isSubprob`, `RelOL.Prob.quad_scale`, `RelOL.Prob.LosslessOn`,
  `RelOL.Prob.prhl_assign`, `RelOL.Prob.prhl_sample_left`, `RelOL.Prob.prhl_while_left`,
  `RelOL.Prob.prhl_while_right`
- Cost: `RelOL.Prob.costSem`, `RelOL.Prob.costSem_eq_running_add_terminal`,
  `RelOL.Prob.costSem_le_of_potential`, `RelOL.Prob.loopSem_probability_of_costSem_ne_top`,
  `RelOL.Prob.loopSem_probability_of_potential`, `RelOL.Prob.loopSem_probability_of_rank`,
  `RelOL.Prob.CostedKernel`, `RelOL.Prob.CostedKernel.run`,
  `RelOL.Prob.CostedKernel.loop_wp_eq_costSem`, `RelOL.Prob.CostQuad`,
  `RelOL.Prob.CostQuad.of_pointwise`, `RelOL.Prob.CostQuad.seq`,
  `RelOL.Prob.CostQuad.while_fam`
- Reconstruction: `RelOL.Prob.bind_loopSem_of_silent_probability`,
  `RelOL.Prob.bind_loopSem_of_silent_potential`, `RelOL.Prob.ProbabilisticObservation`,
  `RelOL.Prob.quad_reconstruct_while_probabilistic`

## Subsumption

- OL: `RelOL.triple_iff_quadSem`, `RelOL.embedU_oplus`
- RHL: `RelOL.rhl_iff_quad`, `RelOL.rhl_while_async`
- pRHL: `RelOL.Algebra.Weighted.Coupled.support_couple` (pRHL itself is
  `RelOL.Generic.prhl`, in Generic/Coupling)

## Examples

### Semirings

- `RelOL.Generic.WeightedPrograms.countdown_sem`,
  `RelOL.Generic.AsyncExamples.observed_equal`, `RelOL.Generic.AsyncExamples.slow_mass`,
  `RelOL.Generic.InstanceExamples.routes_sem`,
  `RelOL.Generic.InstanceExamples.counting_routes`,
  `RelOL.Generic.InstanceExamples.tropical_routes`,
  `RelOL.Generic.InstanceExamples.counting_drop_route_certificate`,
  `RelOL.Generic.InstanceExamples.tropical_drop_route_certificate`,
  `RelOL.Generic.TraceExamples.logging_countdown`,
  `RelOL.Generic.TraceExamples.swapped_logs_not_coupled`

### Set

- Noninterference: `RelOL.insecure`, `RelOL.not_NI`, `RelOL.leak_insecure`,
  `RelOL.not_NI_leakLoop`, `RelOL.CNI_secProg`, `RelOL.not_CNI_prog`, `RelOL.gni_cert`,
  `RelOL.not_GNI`
- Translation: `RelOL.correct_translation`, `RelOL.not_refines`,
  `RelOL.translation_bug_exhaustive`, `RelOL.translation_loop_bug`, `RelOL.refines_iff_quadH`
- Compiler: `RelOL.lower_correct`, `RelOL.lower_correct_couple`, `RelOL.lower_terminates`,
  `RelOL.miscompiled`, `RelOL.lowerBug_not_correct`

### Probability

- Prefetching: `RelOL.Prob.AsyncReconstruction.Prefetch.run`,
  `RelOL.Prob.AsyncReconstruction.Retry.run`
- Search: `RelOL.Prob.Search.cached_outcome_spec_refuted`,
  `RelOL.Prob.Search.search_outcome_quad`, `RelOL.Prob.Search.resultSpec_mass_one`,
  `RelOL.Prob.Search.resultSpec_observed_eq`, `RelOL.Prob.Search.full_early_prhl`,
  `RelOL.Prob.Search.observed_equal`, `RelOL.Prob.Search.outputJoint_isCoupling`,
  `RelOL.Prob.Search.cost_coupling`, `RelOL.Prob.Search.early_savingEvent_mass_ge_hit`,
  `RelOL.Prob.Search.full_savingEvent_mass_zero`, `RelOL.Prob.Search.cached_bug`,
  `RelOL.Prob.Search.cached_spec_refuted`, `RelOL.Prob.Search.cached_full_supports_equal`,
  `RelOL.Prob.Search.fair_two_false_event_masses`

### Speculative decoding

- Sampler: `RelOL.Prob.Speculative.step_output`, `RelOL.Prob.Speculative.step_outcome_quad`
- Decoder: `RelOL.Prob.Speculative.run`, `RelOL.Prob.Speculative.decode`,
  `RelOL.Prob.Speculative.draftBlock`, `RelOL.Prob.Speculative.verifyBuffer`,
  `RelOL.Prob.Speculative.buffered_eq_delayed`,
  `RelOL.Prob.Speculative.BufferRefinement.layer_quad`,
  `RelOL.Prob.Speculative.BufferRefinement.local_square`,
  `RelOL.Prob.Speculative.BufferRefinement.verifier_quad`,
  `RelOL.Prob.Speculative.decoder_quad_family`,
  `RelOL.Prob.Speculative.delayed_quad_family`, `RelOL.Prob.Speculative.run_output`,
  `RelOL.Prob.Speculative.decode_eq_run`, `RelOL.Prob.Speculative.decode_fuel_irrelevant`
- Work: `RelOL.Prob.Speculative.decoder_outcome_quad`,
  `RelOL.Prob.Speculative.decode_accounted`, `RelOL.Prob.Speculative.expected_draftTokens_le`,
  `RelOL.Prob.Speculative.expected_targetCalls_le`,
  `RelOL.Prob.Speculative.perfect_single_round`,
  `RelOL.Prob.Speculative.run_quantitative_bounds`
- Rounds: `RelOL.Prob.Speculative.RoundLaw.round_count_contract`,
  `RelOL.Prob.Speculative.RoundLaw.roundWithBudget_stats`,
  `RelOL.Prob.Speculative.RoundLaw.expected_emitted_clipped`,
  `RelOL.Prob.Speculative.RoundLaw.round_emitted_contract`,
  `RelOL.Prob.Speculative.RoundLaw.expected_emitted`,
  `RelOL.Prob.Speculative.RoundLaw.expected_emitted_geometric`
- Faults: `RelOL.Prob.Speculative.Implementation.bonus_output_contract_refuted`
- Security: `RelOL.Prob.Speculative.run_payload_private`,
  `RelOL.Prob.Speculative.bufferedRelease_law`, `RelOL.Prob.Speculative.bufferedRelease_private`,
  `RelOL.Prob.Speculative.acceptanceGapPacketLeak`,
  `RelOL.Prob.Speculative.acceptance_gap_contract_refuted`
- Case: `RelOL.Prob.Speculative.wrongFallback_outcome_contract_refuted`

### Parallel sampling

- Model: `RelOL.Prob.ParallelSampling.freshCollector`,
  `RelOL.Prob.ParallelSampling.uncappedCollector`,
  `RelOL.Prob.ParallelSampling.event_loop_quad`,
  `RelOL.Prob.ParallelSampling.event_reconstruction_quad`
- Scheduler: `RelOL.Prob.ParallelSampling.poolFuel_quad`,
  `RelOL.Prob.ParallelSampling.poolKernelLayer_contract`
- Correctness: `RelOL.Prob.ParallelSampling.freshCollector_contract`,
  `RelOL.Prob.ParallelSampling.freshCollector_split`,
  `RelOL.Prob.ParallelSampling.batchCollector`
- Uncapped: `RelOL.Prob.ParallelSampling.uncappedCollector_answer`,
  `RelOL.Prob.ParallelSampling.uncappedCollector_probability`,
  `RelOL.Prob.ParallelSampling.uncappedCollector_record`,
  `RelOL.Prob.ParallelSampling.uncappedCollector_expected_committed`
- Work: `RelOL.Prob.ParallelSampling.uncappedCollector_expected_started_le`,
  `RelOL.Prob.ParallelSampling.uncappedCollector_expected_started_le_of_potential`
- Faults: `RelOL.Prob.ParallelSampling.duplicate_population_contract_refuted`,
  `RelOL.Prob.ParallelSampling.completionRace_population_contract_refuted`
- Generations: `RelOL.Prob.ParallelSampling.adaptive_quad`,
  `RelOL.Prob.ParallelSampling.validateLookahead_quad`
- Case: `RelOL.Prob.ParallelSampling.uncapped_outcome_quad`,
  `RelOL.Prob.ParallelSampling.uncapped_outcome_contract`

## Renames

Phase 2:

- `RelOL.Weight.bind_assoc` → `RelOL.Algebra.Weighted.bind_assoc` (`RelOL.Weight` is now
  `Weighted.Weight ℝ≥0∞`; the old name is an export alias)

Phases 3–4. The Prob copies are gone; `RelOL.Prob` re-exports the generic names, so
most old `RelOL.Prob.X` spellings still resolve as aliases. Command judgments are
now `quad P (sem c) (sem d) Q` and `prhl R (sem c) (sem d) S`.

- `RelOL.Prob.quad` → `RelOL.Generic.quad`; `RelOL.Prob.quadSem` → `RelOL.Generic.quadSem`
- `RelOL.Prob.quad_skip` → `RelOL.Generic.quad_skip`; `RelOL.Prob.quad_seq` →
  `RelOL.Generic.quad_seq`; `RelOL.Prob.quad_oplus` → `RelOL.Generic.quad_split`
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
- `RelOL.Prob.quadSem_while_fam` → `RelOL.Generic.quad_while_fam`;
  `RelOL.Prob.quad_while_fam` → `RelOL.Generic.Cmd.quad_while_fam`
- `RelOL.Prob.SumConverges`, `RelOL.Prob.SumConverges.exactly` →
  `RelOL.Generic.SumConverges`, `RelOL.Generic.SumConverges.exactly`
- `RelOL.Prob.SumConverges.massEq`, `RelOL.Prob.SumConverges.couple`,
  `RelOL.Prob.SumConverges.expectation_le` → `RelOL.Generic.SumConverges.massEq`,
  `RelOL.Generic.SumConverges.couple`, `RelOL.Generic.SumConverges.expectation_le`
- `RelOL.Prob.SumConverges.reconstruction` → `RelOL.Generic.SumConverges.lifted`;
  `RelOL.Prob.SumConverges.strengthen`, `RelOL.Prob.SumConverges.weaken` →
  `RelOL.Generic.SumConverges.consequence`
- `RelOL.Prob.quad_lifted_while`, `RelOL.Prob.bind_loopSem_reconstruction`,
  `RelOL.Prob.bind_loopSem_ranked` → `RelOL.Generic.quad_lifted_while`,
  `RelOL.Algebra.Weighted.bind_loopSem_reconstruction`,
  `RelOL.Algebra.Weighted.bind_loopSem_ranked`
- `RelOL.Prob.RankedObservation`, `RelOL.Prob.reconstructionPair`,
  `RelOL.Prob.quad_reconstruct_while_ranked` → `RelOL.Generic.RankedObservation`,
  `RelOL.Generic.reconstructionPair`, `RelOL.Generic.quad_reconstruct_while_ranked`
- `RelOL.Prob.prhlSem`, `RelOL.Prob.prhl` → `RelOL.Generic.prhl`;
  `RelOL.Prob.prhl_iff_quad`, `RelOL.Prob.prhlSem_iff_quadSem` → `RelOL.Generic.prhl_iff_quad`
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
  now the same constants; the `weight_*_eq` simp lemmas → `RelOL.Algebra.Weighted.outcome_bind`
- `RelOL.Algebra.Weighted.IsCoupling.loopSem` (old synchronous proof) →
  `RelOL.Algebra.Weighted.coupled_loop`, now a corollary of the asynchronous rule

### Phase 5 (Set as the reachability instance)

- `RelOL.quad` → `RelOL.Generic.quad` on `sem c`; `RelOL.quadSem` → `RelOL.Generic.quadSem`
- `RelOL.quadSem_conseq`, `RelOL.quad_conseq` → `RelOL.Generic.quadSem_consequence`,
  `RelOL.Generic.quad_consequence`; `RelOL.quadSem_sym`, `RelOL.quad_sym` →
  `RelOL.Generic.quadSem_swap`, `RelOL.Generic.quad_swap`
- `RelOL.quadSem_comp` → `RelOL.Generic.quadSem_seq`; `RelOL.quadSem_false` →
  `RelOL.Generic.quadSem_rbot`
- `RelOL.quadSem_rtop`, `RelOL.quadSem_conj`, `RelOL.quadSem_disj`, `RelOL.quadSem_exists`,
  `RelOL.quad_rtop`, `RelOL.quad_empty_left`, `RelOL.falsification`, `RelOL.denial` →
  `RelOL.Generic.quadSem_rtop`, `RelOL.Generic.quadSem_conj`, `RelOL.Generic.quadSem_disj`,
  `RelOL.Generic.quadSem_exists`, `RelOL.Generic.quad_rtop`, `RelOL.Generic.quad_empty_left`,
  `RelOL.Generic.falsification`, `RelOL.Generic.denial`
- `RelOL.quadSem_split`, `RelOL.quad_split` → `RelOL.Generic.quadSem_split`,
  `RelOL.Generic.quad_split`
- `RelOL.rempty` → `RelOL.Generic.emp`; `RelOL.quad_rempty` → `RelOL.Generic.quad_empty`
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
  `RelOL.Generic.loopSem_eq_lfp` (exported into `RelOL`; Set forms of the unfolding lemmas
  stay)
- `RelOL.loopIter_mono`, `RelOL.loopIter_mono_succ` → `RelOL.Generic.loopIter_monotone`;
  `RelOL.loopIter_subset_sem` → `RelOL.loopIter_subset_loopSem`
- `RelOL.sem_while_eq_lfp` → `RelOL.Generic.loopSem_eq_lfp`; `RelOL.sem_while_unfold` →
  `RelOL.sem_while_pos`, `RelOL.sem_while_neg`; `RelOL.semLift_while_eq_unroll`,
  `RelOL.sem_while_eq_unroll` → `RelOL.Generic.sem_while_eq_unroll`;
  `RelOL.sem_while_true_skip` → `RelOL.sem_while_true`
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
  `RelOL.Generic.BooleanBridge.encode_loopSem` → `RelOL.BooleanBridge.coupled_iff`,
  `RelOL.BooleanBridge.decode`, `RelOL.BooleanBridge.encode_loopSem`
- `RelOL.SetLoopProjection`, `RelOL.SetAsyncSchedule.leftProjection`,
  `RelOL.SetAsyncSchedule.rightProjection` → removed; `RelOL.SetAsyncSchedule.couples` is
  `RelOL.Algebra.Weighted.coupled_loop_async` through `RelOL.SetAsyncSchedule.toWeighted`
- `RelOL.triple_conseq_via_relational`, `RelOL.triple_seq_via_relational`,
  `RelOL.triple_split_via_relational`, `RelOL.triple_choice_via_relational`,
  `RelOL.embedU_entail` → removed; the OL rules are proved directly, and the judgments
  agree by `RelOL.triple_iff_quadSem`
