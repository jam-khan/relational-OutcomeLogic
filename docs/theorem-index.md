# Theorem index

Headline declarations, grouped by layer and module. `scripts/check-index.py`
(run by `scripts/check.sh`) fails if a backticked `RelOL.*` name above the
Renames section does not exist. Record a rename as `old` → `new` under
Renames; only the new name is checked.

## Algebra

- Outcome/Basic: `RelOL.OutcomeModel`, `RelOL.OutcomeModel.bind_assoc`
- Outcome/Iteration: `RelOL.IterationModel`
- Scalar: `RelOL.Algebra.SummationSemiring`, `RelOL.Algebra.PositiveSummation`,
  `RelOL.Algebra.OmegaSummationSemiring`
- Weighted/Basic: `RelOL.Algebra.Weighted.Weight`, `RelOL.Algebra.Weighted.bind_assoc`
- Weighted/Outcome, Weighted/Iteration: `RelOL.Algebra.Weighted.outcomeModel`,
  `RelOL.Algebra.Weighted.weightedIterationModel`
- Weighted/Coupling: `RelOL.Algebra.Weighted.IsCoupling`, `RelOL.Algebra.Weighted.Coupled`,
  `RelOL.Algebra.Weighted.IsCoupling.bind`, `RelOL.Algebra.Weighted.Coupled.bind`
- ENNReal/Basic: `RelOL.Weight`, `RelOL.Weight.bind_assoc`

## Generic

- Judgment: `RelOL.Generic.quad`, `RelOL.Generic.quadSem`
- Rules: `RelOL.Generic.quad_skip`, `RelOL.Generic.quad_seq`, `RelOL.Generic.quad_choice`,
  `RelOL.Generic.quad_split`, `RelOL.Generic.quadSem_split`, `RelOL.Generic.refute_quad`
- Coupling: `RelOL.Generic.couple`, `RelOL.Generic.prhl_iff_quad`, `RelOL.Generic.prhl_seq`
- Refutation: `RelOL.Generic.BugCert`, `RelOL.Generic.BugCert.refutes`,
  `RelOL.Generic.MassDeficitCert.refutes`, `RelOL.Generic.MassDeficitCert.of_bounds`
- Distributional: `RelOL.Generic.quad_lifted`
- Loops/Semantics: `RelOL.Generic.loopSem_eq_lfp`
- Loops/Synchronous: `RelOL.Generic.prhl_while`
- Loops/Asynchronous: `RelOL.Algebra.Weighted.AsyncSchedule.isCoupling_loop`,
  `RelOL.Algebra.Weighted.pushforward_loopSem`, `RelOL.Generic.prhl_while_async`,
  `RelOL.Generic.quad_couple_while_async`
- Loops/Bounded: `RelOL.Generic.quad_boundedRec`, `RelOL.Generic.quad_recursion_family`

## Set

- Judgment: `RelOL.quad`, `RelOL.quadSem`
- Semantics: `RelOL.loopSem_eq_lfp`
- Assertions: `RelOL.atom_oplus_top_iff`
- Rules, structural: `RelOL.quadSem_conseq`, `RelOL.quadSem_sym`, `RelOL.quadSem_comp`,
  `RelOL.quadSem_split`, `RelOL.quadSem_splitFam`, `RelOL.quadSem_exists`,
  `RelOL.quadSem_conj`, `RelOL.quadSem_disj`, `RelOL.quadSem_rtop`, `RelOL.quadSem_false`,
  `RelOL.quadSem_atom_iff`, `RelOL.quad_split`
- Rules, commands: `RelOL.quad_skip`, `RelOL.quad_seq`, `RelOL.quad_assign_any`,
  `RelOL.quad_choice_sync`, `RelOL.quad_choice_left`, `RelOL.quad_ite`,
  `RelOL.quad_while_fam`, `RelOL.quad_while_fuel`
- Rules, couplings: `RelOL.quadSem_couple_lift_iff`, `RelOL.quadSem_coupleL_lift_iff`,
  `RelOL.quad_couple_of_LR`, `RelOL.quad_assign_couple`, `RelOL.quad_choice_couple`,
  `RelOL.quad_ite_couple_async`, `RelOL.quad_while_couple`, `RelOL.quad_while_coupleL`,
  `RelOL.quad_while_left_couple`, `RelOL.quad_while_left_couple_needs_termination`
- Coupling: `RelOL.couple`, `RelOL.couple_iff_witness`, `RelOL.couple_iff_oplusFam`,
  `RelOL.not_couple_iff`, `RelOL.couple_of_atom`, `RelOL.couple_strict`,
  `RelOL.couple_oplus_top`, `RelOL.coupleNE_oplus_top_iff`, `RelOL.oplus_couple_eq`,
  `RelOL.oplus_coupleL_eq`, `RelOL.oplus_coupleNE_iff`, `RelOL.loopSem_couple`,
  `RelOL.loopSem_coupleL`
- Loops/Asynchronous: `RelOL.quad_while_async_couple`
- Refutation: `RelOL.BugCert`, `RelOL.BugCert.refutes`, `RelOL.OrphanCert`
- Metatheory: `RelOL.falsification`, `RelOL.denial`, `RelOL.quadSem_comp_complete`,
  `RelOL.seq_couple_incomplete`, `RelOL.enumeration_incomplete`, `RelOL.not_atom_enum`,
  `RelOL.oplus_atom_iff_cover`, `RelOL.bad_pair_does_not_refute`

## Prob

- Semantics/Commands, Logic/Judgment: `RelOL.Prob.quad`, `RelOL.Prob.quadSem`
- Logic/Rules: `RelOL.Prob.quad_skip`, `RelOL.Prob.quad_seq`
- Logic/Assertions: `RelOL.Prob.massEq`
- Coupling: `RelOL.Prob.IsCoupling`, `RelOL.Prob.Coupled`, `RelOL.Prob.IsCoupling.bind`,
  `RelOL.Prob.Coupled.bind`, `RelOL.Prob.couple`, `RelOL.Prob.IsCoupling.restrict`,
  `RelOL.Prob.Coupled.split_mass`, `RelOL.Weight.restrict`,
  `RelOL.Prob.AsyncSchedule.isCoupling_loop`, `RelOL.Prob.pushforward_loopSem`
- Refutation: `RelOL.Prob.BugCert`, `RelOL.Prob.BugCert.refutes`,
  `RelOL.Prob.MassDeficitCert.refutes`, `RelOL.Prob.MassDeficitCert.of_bounds`,
  `RelOL.Prob.BugCert.refutes_of_observation`
- Semantics/Loop, LoopOutcomes: `RelOL.Prob.loopSem_eq_lfp`,
  `RelOL.Prob.bind_loopSem_eq_tsum_exits`
- Semantics/ExpectedCost, ExpectedTermination: `RelOL.Prob.costSem`,
  `RelOL.Prob.costSem_eq_running_add_terminal`, `RelOL.Prob.costSem_le_of_potential`,
  `RelOL.Prob.loopSem_probability_of_costSem_ne_top`,
  `RelOL.Prob.loopSem_probability_of_potential`
- Logic/FiniteOutcomes: `RelOL.Prob.finiteCases`, `RelOL.Prob.quadSem_finiteCases`
- Transformations/GuardedUnroll: `RelOL.Prob.sem_guarded_unroll`

### Outcome-family loops (PR1)

- Logic/OutcomeLoop: `RelOL.Prob.quad_while_fam`, `RelOL.Prob.quadSem_while_fam`
- Logic/Convergence: `RelOL.Prob.SumConverges`, `RelOL.Prob.SumConverges.exactly`,
  `RelOL.Prob.SumConverges.massEq`, `RelOL.Prob.SumConverges.couple`,
  `RelOL.Prob.SumConverges.expectation_le`, `RelOL.Prob.SumConverges.reconstruction`

### Expected-cost contracts (PR2)

- Logic/Cost: `RelOL.Prob.CostedKernel`, `RelOL.Prob.CostedKernel.run`,
  `RelOL.Prob.CostedKernel.loop_wp_eq_costSem`, `RelOL.Prob.CostQuad`,
  `RelOL.Prob.CostQuad.of_pointwise`, `RelOL.Prob.CostQuad.seq`,
  `RelOL.Prob.CostQuad.while_fam`

### Asynchronous reconstruction (PR3)

- Logic/DistributionalLoop: `RelOL.Prob.quad_lifted_while`,
  `RelOL.Prob.bind_loopSem_reconstruction`
- Semantics/RankedObservation: `RelOL.Prob.bind_loopSem_ranked`,
  `RelOL.Prob.loopSem_probability_of_rank`
- Semantics/ProbabilisticObservation: `RelOL.Prob.bind_loopSem_of_silent_potential`,
  `RelOL.Prob.bind_loopSem_of_silent_probability`
- Logic/AsyncReconstruction: `RelOL.Prob.RankedObservation`,
  `RelOL.Prob.ProbabilisticObservation`, `RelOL.Prob.reconstructionPair`,
  `RelOL.Prob.quad_reconstruct_while_ranked`,
  `RelOL.Prob.quad_reconstruct_while_probabilistic`

## Bridges

- Boolean: `RelOL.Generic.BooleanBridge.coupled_iff`, `RelOL.Generic.BooleanBridge.decode`,
  `RelOL.Generic.BooleanBridge.encode_loopSem`
- Probability: `RelOL.Generic.ennreal_coupled_iff`, `RelOL.Generic.ennreal_prhl_commands_iff`,
  `RelOL.Generic.weight_loopSem_eq`

## Subsumption

- OL: `RelOL.triple_iff_quadSem`, `RelOL.embedU_oplus`
- RHL: `RelOL.rhl_iff_quad`, `RelOL.rhl_while_async`
- PRHL/Embedding: `RelOL.Prob.prhl_iff_quad`, `RelOL.Prob.prhlSem_iff_quadSem`,
  `RelOL.Prob.prhl_assign`, `RelOL.Prob.prhl_sample`, `RelOL.Prob.prhl_seq`,
  `RelOL.Prob.prhl_ite`, `RelOL.Prob.prhl_while`, `RelOL.Prob.BugCert.refutes_prhl`
- PRHL/Asynchronous: `RelOL.Prob.prhl_while_async`, `RelOL.Prob.quad_couple_while_async`
- PRHL/OneSided: `RelOL.Prob.prhl_while_left`, `RelOL.Prob.prhl_while_right`

## Examples

### Set, translation, compiler

- Set/Noninterference: `RelOL.insecure`, `RelOL.not_NI`, `RelOL.leak_insecure`,
  `RelOL.not_NI_leakLoop`, `RelOL.CNI_secProg`, `RelOL.not_CNI_prog`, `RelOL.gni_cert`,
  `RelOL.not_GNI`
- Translation: `RelOL.correct_translation`, `RelOL.not_refines`,
  `RelOL.translation_bug_exhaustive`, `RelOL.translation_loop_bug`, `RelOL.refines_iff_quadH`
- Compiler: `RelOL.lower_correct`, `RelOL.lower_correct_couple`, `RelOL.lower_terminates`,
  `RelOL.miscompiled`, `RelOL.lowerBug_not_correct`

### Algebra instances

- Countdown: `RelOL.Generic.WeightedPrograms.countdown_sem`
- AsynchronousCountdown: `RelOL.Generic.AsyncExamples.observed_equal`,
  `RelOL.Generic.AsyncExamples.slow_mass`
- Routes: `RelOL.Generic.InstanceExamples.routes_sem`,
  `RelOL.Generic.InstanceExamples.counting_routes`,
  `RelOL.Generic.InstanceExamples.tropical_routes`,
  `RelOL.Generic.InstanceExamples.counting_drop_route_certificate`,
  `RelOL.Generic.InstanceExamples.tropical_drop_route_certificate`
- Traces: `RelOL.Generic.TraceExamples.logging_countdown`,
  `RelOL.Generic.TraceExamples.swapped_logs_not_coupled`

### Randomized search

- Case: `RelOL.Prob.Search.cached_outcome_spec_refuted`
- OutcomeContract: `RelOL.Prob.Search.search_outcome_quad`,
  `RelOL.Prob.Search.resultSpec_mass_one`, `RelOL.Prob.Search.resultSpec_observed_eq`
- Alignment: `RelOL.Prob.Search.full_early_prhl`, `RelOL.Prob.Search.observed_equal`,
  `RelOL.Prob.Search.outputJoint_isCoupling`, `RelOL.Prob.Search.cost_coupling`
- Cost: `RelOL.Prob.Search.early_savingEvent_mass_ge_hit`,
  `RelOL.Prob.Search.full_savingEvent_mass_zero`
- CachedRandomness: `RelOL.Prob.Search.cached_bug`, `RelOL.Prob.Search.cached_spec_refuted`,
  `RelOL.Prob.Search.cached_full_supports_equal`,
  `RelOL.Prob.Search.fair_two_false_event_masses`

### Speculative decoding

- Programs: `RelOL.Prob.Speculative.run`, `RelOL.Prob.Speculative.decode`,
  `RelOL.Prob.Speculative.draftBlock`, `RelOL.Prob.Speculative.verifyBuffer`
- Case: `RelOL.Prob.Speculative.wrongFallback_outcome_contract_refuted`
- StepContract, OutcomeContracts: `RelOL.Prob.Speculative.step_outcome_quad`,
  `RelOL.Prob.Speculative.decoder_outcome_quad`
- Correction, Buffered: `RelOL.Prob.Speculative.step_output`,
  `RelOL.Prob.Speculative.run_output`
- DecoderRules: `RelOL.Prob.Speculative.decoder_quad_family`,
  `RelOL.Prob.Speculative.delayed_quad_family`
- Refinement: `RelOL.Prob.Speculative.buffered_eq_delayed`,
  `RelOL.Prob.Speculative.BufferRefinement.layer_quad`,
  `RelOL.Prob.Speculative.BufferRefinement.local_square`,
  `RelOL.Prob.Speculative.BufferRefinement.verifier_quad`
- Fuel: `RelOL.Prob.Speculative.decode_eq_run`,
  `RelOL.Prob.Speculative.decode_fuel_irrelevant`
- RoundLaw, RoundClipping, RoundExpectation:
  `RelOL.Prob.Speculative.RoundLaw.round_count_contract`,
  `RelOL.Prob.Speculative.RoundLaw.roundWithBudget_stats`,
  `RelOL.Prob.Speculative.RoundLaw.expected_emitted_clipped`,
  `RelOL.Prob.Speculative.RoundLaw.round_emitted_contract`,
  `RelOL.Prob.Speculative.RoundLaw.expected_emitted`,
  `RelOL.Prob.Speculative.RoundLaw.expected_emitted_geometric`
- Costs, Quantitative: `RelOL.Prob.Speculative.decode_accounted`,
  `RelOL.Prob.Speculative.expected_draftTokens_le`,
  `RelOL.Prob.Speculative.expected_targetCalls_le`,
  `RelOL.Prob.Speculative.perfect_single_round`,
  `RelOL.Prob.Speculative.run_quantitative_bounds`
- Security: `RelOL.Prob.Speculative.run_payload_private`,
  `RelOL.Prob.Speculative.bufferedRelease_law`, `RelOL.Prob.Speculative.bufferedRelease_private`,
  `RelOL.Prob.Speculative.acceptanceGapPacketLeak`,
  `RelOL.Prob.Speculative.acceptance_gap_contract_refuted`
- Implementation: `RelOL.Prob.Speculative.Implementation.bonus_output_contract_refuted`

### Parallel sampling

- Case: `RelOL.Prob.ParallelSampling.uncapped_outcome_quad`,
  `RelOL.Prob.ParallelSampling.uncapped_outcome_contract`
- Scheduler/EventLoop: `RelOL.Prob.ParallelSampling.freshCollector`,
  `RelOL.Prob.ParallelSampling.uncappedCollector`,
  `RelOL.Prob.ParallelSampling.event_loop_quad`,
  `RelOL.Prob.ParallelSampling.event_reconstruction_quad`
- Scheduler/Rules, Batch: `RelOL.Prob.ParallelSampling.poolFuel_quad`,
  `RelOL.Prob.ParallelSampling.poolKernelLayer_contract`,
  `RelOL.Prob.ParallelSampling.batchCollector`
- Correctness: `RelOL.Prob.ParallelSampling.freshCollector_contract`,
  `RelOL.Prob.ParallelSampling.freshCollector_split`
- UncappedCorrectness, UncappedRecord: `RelOL.Prob.ParallelSampling.uncappedCollector_answer`,
  `RelOL.Prob.ParallelSampling.uncappedCollector_probability`,
  `RelOL.Prob.ParallelSampling.uncappedCollector_record`,
  `RelOL.Prob.ParallelSampling.uncappedCollector_expected_committed`
- Work, Quantitative: `RelOL.Prob.ParallelSampling.uncappedCollector_expected_started_le`,
  `RelOL.Prob.ParallelSampling.uncappedCollector_expected_started_le_of_potential`
- Adaptive, Versioning: `RelOL.Prob.ParallelSampling.adaptive_quad`,
  `RelOL.Prob.ParallelSampling.validateLookahead_quad`
- Faults: `RelOL.Prob.ParallelSampling.duplicate_population_contract_refuted`,
  `RelOL.Prob.ParallelSampling.completionRace_population_contract_refuted`

### Asynchronous reconstruction demos

- `RelOL.Prob.AsyncReconstruction.Prefetch.run`, `RelOL.Prob.AsyncReconstruction.Retry.run`

## Renames

None yet.
