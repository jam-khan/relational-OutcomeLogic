# Theorem index

The [walkthrough](walkthrough.md) follows the rules into the case studies.
Follow a module link here to read its statements and proofs. Names use the namespace
where Lean defines each declaration, even when a model re-exports it.

[Algebra](#algebra) · [Generic](#generic) · [Set](#set) · [Prob](#prob) ·
[Tactics](#tactics) · [Subsumption](#subsumption) · [Examples](#examples) · [Renames](#renames)

`scripts/check-index.py` checks the backticked names in the `RelOL` and `OL`
namespaces below. Under [Renames](#renames), record changes as `old` → `new`.
The check looks up only the targets of those arrows.

## Algebra

- [Outcome](../RelationalOutcomeLogic/Algebra/Outcome.lean)
  `RelOL.OutcomeModel`, `RelOL.OutcomeModel.bind_assoc`,
  `RelOL.OutcomeModel.SupportedIn`, `RelOL.OutcomeModel.Suboutcome.bind_right`,
  `RelOL.OutcomeModel.filter_partition`, `RelOL.OutcomeModel.supportedIn_filter`,
  `RelOL.OutcomeModel.SupportedIn.mono`, `RelOL.OutcomeModel.SupportedIn.add`,
  `RelOL.IterationModel`, `RelOL.OutcomeModel.osum`
- [Semiring](../RelationalOutcomeLogic/Algebra/Semiring.lean)
  `RelOL.Algebra.SummationSemiring`, `RelOL.Algebra.PositiveSummation`,
  `RelOL.Algebra.OmegaSummationSemiring`
- [Weighted](../RelationalOutcomeLogic/Algebra/Weighted.lean)
  `RelOL.Algebra.Weighted.Weight`, `RelOL.Algebra.Weighted.bind_assoc`,
  `RelOL.Algebra.Weighted.sumWeights`, `RelOL.Algebra.Weighted.sumWeights_bind`,
  `RelOL.Algebra.Weighted.outcomeModel`, `RelOL.Algebra.Weighted.weightedIterationModel`,
  `RelOL.Algebra.Weighted.supportedIn_iff`
- [Coupling](../RelationalOutcomeLogic/Algebra/Coupling.lean)
  `RelOL.Algebra.Weighted.IsCoupling`, `RelOL.Algebra.Weighted.Coupled`,
  `RelOL.Algebra.Weighted.IsCoupling.bind`, `RelOL.Algebra.Weighted.Coupled.bind`,
  `RelOL.Algebra.Weighted.Coupled.of_pushforward`
- [Instances](../RelationalOutcomeLogic/Algebra/Instances.lean)
  `RelOL.Algebra.Reachability`, `RelOL.Algebra.Cost`,
  `RelOL.Algebra.ennreal_sum_eq_tsum`

## Generic

- [Assertions](../RelationalOutcomeLogic/Generic/Assertions.lean)
  `RelOL.Generic.RAssn`, `RelOL.Generic.entail`, `RelOL.Generic.exactly`,
  `RelOL.Generic.oplus`, `RelOL.Generic.oplusFam`, `RelOL.Generic.emp`,
  `RelOL.Generic.both`, `RelOL.Generic.existsA`, `RelOL.Generic.onSupport`,
  `RelOL.Generic.exactly_entail_iff`, `RelOL.Generic.entail_both`, `RelOL.Generic.both_left`,
  `RelOL.Generic.both_right`, `RelOL.Generic.disj_entail`, `RelOL.Generic.entail_existsA`,
  `RelOL.Generic.existsA_entail`, `RelOL.Generic.onSupport_mono`, `RelOL.Generic.oplus_onSupport`
- [Rules](../RelationalOutcomeLogic/Generic/Rules.lean)
  `RelOL.Generic.quad`, `RelOL.Generic.quadSem`, `RelOL.Generic.quad_skip`,
  `RelOL.Generic.quad_exactly_iff`, `RelOL.Generic.quad_pure_iff`, `RelOL.Generic.quad_both`,
  `RelOL.Generic.guardedInput`, `RelOL.Generic.quad_guardedInput_iff`,
  `RelOL.Generic.quad_seq`, `RelOL.Generic.quad_choice`, `RelOL.Generic.quad_split`,
  `RelOL.Generic.quadSem_split`, `RelOL.Generic.quadSem_splitFam`,
  `RelOL.Generic.quadSem_conj`, `RelOL.Generic.quadSem_disj`,
  `RelOL.Generic.quadSem_exists`, `RelOL.Generic.quadSem_rtop`, `RelOL.Generic.quadSem_rbot`,
  `RelOL.Generic.quad_empty_left`, `RelOL.Generic.finiteCases`,
  `RelOL.Generic.quadSem_finiteCases`
- [Loops](../RelationalOutcomeLogic/Generic/Loops.lean)
  `RelOL.Generic.loopIter_suboutcome`, `RelOL.Generic.loopSem_eq_lfp`,
  `RelOL.Generic.loopSem_guardedDouble`,
  `RelOL.Generic.Admissible`, `RelOL.Generic.SumClosed`,
  `RelOL.Generic.SumClosed.of_admissible`,
  `RelOL.Generic.SumConverges`, `RelOL.Generic.SumConverges.exactly`,
  `RelOL.Generic.SumConverges.exactly_of_sums`, `RelOL.Generic.SumConverges.of_exact`,
  `RelOL.Generic.SumConverges.and`,
  `RelOL.Generic.bind_loopSem_eq_osum`, `RelOL.Generic.quad_while_fam`,
  `RelOL.Generic.quad_boundedRec`, `RelOL.Generic.quad_recursion_family`,
  `RelOL.Generic.quad_recursion_guarded`,
  `RelOL.Algebra.Weighted.loopSem_support_invariant`,
  `RelOL.Algebra.Weighted.loopIter_eq_of_rank`
- [Language](../RelationalOutcomeLogic/Generic/Language.lean)
  `RelOL.Generic.Cmd`, `RelOL.Generic.Cmd.assign`, `RelOL.Generic.sem`,
  `RelOL.Generic.Cmd.truncate`, `RelOL.Generic.sem_truncate`, `RelOL.Generic.Cmd.quad_while_fuel`,
  `RelOL.Generic.sem_guarded_unroll`, `RelOL.Generic.Cmd.quad_ite`,
  `RelOL.Generic.Cmd.quad_ite_left_pos`, `RelOL.Generic.Cmd.quad_while_unroll_left`,
  `RelOL.Generic.Cmd.quad_diverge_left`, `RelOL.Generic.Cmd.quad_while_left`,
  `RelOL.Generic.Cmd.quad_while_fam`, `RelOL.Generic.Cmd.quad_while_inv`
- [Proof system](../RelationalOutcomeLogic/Generic/ProofSystem.lean)
  - The inductive judgment and soundness theorem are `RelOL.Generic.Derives`
    and `RelOL.Generic.Derives.sound`. Read a proof at fixed states with
    `RelOL.Generic.Derives.sound_at`.
  - Structural constructors include `RelOL.Generic.Derives.consequence`,
    `RelOL.Generic.Derives.symm`, `RelOL.Generic.Derives.seq`, `RelOL.Generic.Derives.split`,
    `RelOL.Generic.Derives.splitFam`, `RelOL.Generic.Derives.ex`, `RelOL.Generic.Derives.conj`,
    `RelOL.Generic.Derives.top`, `RelOL.Generic.Derives.bot` and `RelOL.Generic.Derives.pair`.
  - Command constructors include `RelOL.Generic.Derives.skip`, `RelOL.Generic.Derives.act`,
    `RelOL.Generic.Derives.choice`, `RelOL.Generic.Derives.ite_left_pos`,
    `RelOL.Generic.Derives.ite_left_neg`, `RelOL.Generic.Derives.while_fam`
    and `RelOL.Generic.Derives.fuel`.
  - Derived structural rules include `RelOL.Generic.Derives.pre`, `RelOL.Generic.Derives.post`,
    `RelOL.Generic.Derives.skip_of_entail`, `RelOL.Generic.Derives.both_post`,
    `RelOL.Generic.Derives.of_exact`, `RelOL.Generic.Derives.cases_existsA`
    and `RelOL.Generic.Derives.cases_disj`.
  - Derived program rules include `RelOL.Generic.Derives.seq_act`,
    `RelOL.Generic.Derives.act_exact`, `RelOL.Generic.Derives.act_from_exact`,
    `RelOL.Generic.Derives.act_support`, `RelOL.Generic.Derives.act_left`,
    `RelOL.Generic.Derives.act_right`, `RelOL.Generic.Derives.choice_left_exact`,
    `RelOL.Generic.Derives.ite`, `RelOL.Generic.Derives.lifted_act`,
    `RelOL.Generic.Derives.while_split`, `RelOL.Generic.Derives.while_closed`,
    `RelOL.Generic.Derives.while_support` and `RelOL.Generic.Derives.while_exact`.
  - Weighted rules include `RelOL.Generic.Derives.split_weights`,
    `RelOL.Generic.Derives.couple_act`, `RelOL.Generic.Derives.couple_assign`,
    `RelOL.Generic.Derives.seq_couple_assign` and `RelOL.Generic.Derives.couple_choice`.
- [Execution by derivation](../RelationalOutcomeLogic/Generic/Execution.lean)
  `RelOL.Generic.Executes`, `RelOL.Generic.Executes.skip`, `RelOL.Generic.Executes.act`,
  `RelOL.Generic.Executes.seq`, `RelOL.Generic.Executes.ite`, `RelOL.Generic.Executes.choice`,
  `RelOL.Generic.Executes.derive`, `RelOL.Generic.Executes.from_exact`,
  `RelOL.Generic.Executes.coupling`, `RelOL.Generic.Executes.sem_eq`
- [Relative completeness](../RelationalOutcomeLogic/Generic/Completeness.lean)
  `RelOL.Generic.Derives.exact_run`, `RelOL.Generic.Derives.complete`,
  `RelOL.Generic.Derives.seq_iff`, `RelOL.Generic.derives_iff_quad`,
  `RelOL.Generic.not_derives_iff`
- [Coupling](../RelationalOutcomeLogic/Generic/Coupling.lean)
  `RelOL.Generic.couple`, `RelOL.Generic.prhl`, `RelOL.Generic.prhl_iff_quad`,
  `RelOL.Generic.prhl_seq`, `RelOL.Generic.prhl_ite`, `RelOL.Generic.prhl_case`,
  `RelOL.Generic.prhl_ite_left`, `RelOL.Generic.quad_couple`, `RelOL.Generic.quad_couple_symm`
- [Refutation](../RelationalOutcomeLogic/Generic/Refutation.lean)
  `RelOL.Generic.falsification`, `RelOL.Generic.denial`,
  `RelOL.Generic.refute_quad`, `RelOL.Generic.BugCert`, `RelOL.Generic.BugCert.refutes`,
  `RelOL.Generic.MassDeficitCert.refutes`, `RelOL.Generic.MassDeficitCert.of_bounds`,
  `RelOL.Generic.MassDeficitCert.refutes_prhl`, `RelOL.Generic.BugCert.refutes_prhl`,
  `RelOL.Generic.BugCert.refutes_of_observation`
- [Reconstruction](../RelationalOutcomeLogic/Generic/Reconstruction.lean)
  `RelOL.Generic.quad_lifted`, `RelOL.Algebra.Weighted.bind_loopSem_ranked`,
  `RelOL.Generic.quad_lifted_pure_iff`, `RelOL.Generic.quad_reconstruction_at`,
  `RelOL.Algebra.Weighted.pushforward_loopSem`,
  `RelOL.Algebra.Weighted.bind_loopSem_reconstruction`, `RelOL.Generic.quad_lifted_while`,
  `RelOL.Generic.RankedObservation`, `RelOL.Generic.reconstructionPair`,
  `RelOL.Generic.quad_reconstruct_while_ranked`
- [Asynchronous](../RelationalOutcomeLogic/Generic/Asynchronous.lean)
  `RelOL.Algebra.Weighted.AsyncSchedule.isCoupling_loop`,
  `RelOL.Generic.prhl_while_async`, `RelOL.Generic.quad_couple_while_async`,
  `RelOL.Algebra.Weighted.AsyncSchedule.sync`, `RelOL.Algebra.Weighted.coupled_loop`,
  `RelOL.Generic.prhl_while`

## Set

The structural and command rules are the generic ones, exported into `RelOL`.

- [Model](../RelationalOutcomeLogic/Set/Model.lean)
  `RelOL.setOutcomeModel`, `RelOL.setIterationModel`, `RelOL.set_bind_eq`,
  `RelOL.set_supportedIn_iff`, `RelOL.set_suboutcome_iff`, `RelOL.set_osum_eq`,
  `RelOL.kleisli_subsingleton`, `RelOL.loopSem_subsingleton`, `RelOL.errGuard`,
  `RelOL.errLoopSem_eq_loopSem`,
  `RelOL.loopSem_unfold`, `RelOL.SetEncoding.decode`, `RelOL.SetEncoding.encode_loopSem`
- [Assertions](../RelationalOutcomeLogic/Set/Assertions.lean)
  `RelOL.RAssn`, `RelOL.atom`, `RelOL.atomW`, `RelOL.oplusFam`,
  `RelOL.atom_oplus_top_iff`, `RelOL.couple`, `RelOL.couple_iff_witness`,
  `RelOL.couple_iff_oplusFam`, `RelOL.not_couple_iff`, `RelOL.couple_of_atom`,
  `RelOL.couple_strict`, `RelOL.couple_oplus_top`, `RelOL.coupleNE_oplus_top_iff`,
  `RelOL.oplus_couple_eq`, `RelOL.oplus_coupleL_eq`, `RelOL.oplus_coupleNE_iff`,
  `RelOL.loopSem_couple`, `RelOL.loopSem_coupleL`, `RelOL.SetEncoding.coupled_iff`
- [Language](../RelationalOutcomeLogic/Set/Language.lean)
  `RelOL.Cmd`, `RelOL.Cmd.assign`, `RelOL.Cmd.Total`, `RelOL.semLift`,
  `RelOL.sem_nonempty`, `RelOL.quad_of`, `RelOL.quad_apply`
- [Rules](../RelationalOutcomeLogic/Set/Rules.lean)
  `RelOL.Generic.Derives.split_set`, `RelOL.Generic.Derives.couple_set_act`,
  `RelOL.Generic.Derives.couple_set_assign`, `RelOL.Generic.Derives.couple_set_choice`,
  `RelOL.quadSem_couple_of_atom`,
  `RelOL.Generic.Derives.assign_atom`, `RelOL.Generic.Derives.seq_assign_atom`,
  `RelOL.quadSem_splitFam`, `RelOL.quad_splitFam`, `RelOL.quad_assign_any`,
  `RelOL.quad_assign`, `RelOL.quad_choice_left`, `RelOL.quad_choice_right`,
  `RelOL.quad_underapprox`, `RelOL.quad_while_fuel`, `RelOL.quadSem_atom_iff`
- [Rules, couplings](../RelationalOutcomeLogic/Set/Rules.lean)
  `RelOL.quadSem_couple_lift_iff`, `RelOL.quadSem_coupleL_lift_iff`,
  `RelOL.quad_couple_of_LR`, `RelOL.quad_assign_couple`, `RelOL.quad_choice_couple`,
  `RelOL.quad_ite_couple_async`, `RelOL.quad_while_couple`, `RelOL.quad_while_coupleL`,
  `RelOL.quad_while_left_couple`, `RelOL.quad_while_left_couple_needs_termination`,
  `RelOL.SetAsyncSchedule.toWeighted`, `RelOL.SetAsyncSchedule.couples`,
  `RelOL.quad_while_async_couple`
- [Frame and substitution](../RelationalOutcomeLogic/Set/Frame.lean)
  `RelOL.State.AgreeOutside`, `RelOL.State.Stable`, `RelOL.State.subst`,
  `RelOL.Cmd.Modifies`, `RelOL.Cmd.Modifies.assign`, `RelOL.Cmd.Modifies.mono`,
  `RelOL.Generic.Derives.preserve`, `RelOL.Generic.Derives.frame`,
  `RelOL.Generic.Derives.frame_atom`, `RelOL.Generic.Derives.frame_atomW`,
  `RelOL.Generic.Derives.assign_subst`, `RelOL.Generic.Derives.assign_substW`,
  `RelOL.Generic.Derives.assign_atomW`, `RelOL.Generic.Derives.seq_assign_atomW`
- [Metatheory](../RelationalOutcomeLogic/Set/Metatheory.lean)
  `RelOL.BugCert`, `RelOL.BugCert.refutes`, `RelOL.OrphanCert`,
  `RelOL.quadSem_comp_complete`, `RelOL.seq_couple_incomplete`,
  `RelOL.derives_seq_couple_incomplete`,
  `RelOL.enumeration_incomplete`, `RelOL.not_atom_enum`, `RelOL.oplus_atom_iff_cover`,
  `RelOL.bad_pair_does_not_refute`

## Prob

- [Model](../RelationalOutcomeLogic/Prob/Model.lean)
  `RelOL.Weight`, `RelOL.Weight.IsProbability`, `RelOL.Weight.IsSubprob`,
  `RelOL.Weight.bind_const_of_isProbability`, `RelOL.Weight.restrict`, `RelOL.Weight.bind_ite`,
  `RelOL.Weight.mem_support_restrict_iff`, `RelOL.Weight.forall_support_bind`,
  `RelOL.Weight.forall_support_add`, `RelOL.Weight.forall_support_smul`
- [Assertions](../RelationalOutcomeLogic/Prob/Assertions.lean)
  `RelOL.Prob.RAssn`, `RelOL.Prob.massEq`, `RelOL.Prob.finiteCases_intro`,
  `RelOL.Prob.expectationLe`, `RelOL.Prob.expectationLe_mono`,
  `RelOL.Prob.expectationLe_of_support`, `RelOL.Prob.oplus_expectationLe`,
  `RelOL.Prob.scale_expectationLe`, `RelOL.Prob.couple_with_mass`,
  `RelOL.Prob.couple_partition`, `RelOL.Prob.couple_onSupport`,
  `RelOL.Algebra.Weighted.IsCoupling.restrict`, `RelOL.Algebra.Weighted.Coupled.split_mass`,
  `RelOL.Algebra.Weighted.Coupled.pure_right_iff`,
  `RelOL.Algebra.Weighted.Coupled.expectation_eq`, `RelOL.Generic.SumConverges.massEq`,
  `RelOL.Generic.SumConverges.couple`, `RelOL.Generic.SumConverges.expectation_le`,
  `RelOL.Generic.SumConverges.lifted`, `RelOL.Weight.expectation_osum`,
  `RelOL.Prob.isCoupling_osum`, `RelOL.Generic.SumConverges.massEq_of_sums`,
  `RelOL.Generic.SumConverges.expectation_le_of_sums`
- [Finite coupling](../RelationalOutcomeLogic/Prob/FiniteCoupling.lean)
  `RelOL.Prob.Hall`, `RelOL.Prob.not_hall_iff`, `RelOL.Prob.coupled_iff_hall`,
  `RelOL.Prob.supportRel`, `RelOL.Prob.coupled_supportRel_iff`,
  `RelOL.Prob.not_coupled_iff_deficit`, `RelOL.Prob.not_coupled_iff_forward`,
  `RelOL.Prob.not_coupled_iff_probability_deficit`,
  `RelOL.Prob.not_coupled_iff_massDeficitCert`
- [Language](../RelationalOutcomeLogic/Prob/Language.lean)
  `RelOL.Prob.Cmd`, `RelOL.Prob.Cmd.sample`, `RelOL.Prob.Cmd.Normalized`,
  `RelOL.Generic.Derives.sample_mass`, `RelOL.Generic.Derives.sample_expectation`,
  `RelOL.Generic.Derives.sample_left`, `RelOL.Generic.Derives.sample_right`,
  `RelOL.Generic.Derives.couple_ite`, `RelOL.Generic.Derives.couple_while`,
  `RelOL.Generic.Derives.couple_while_inv`,
  `RelOL.Generic.Derives.while_ranked`, `RelOL.Generic.Derives.scale`,
  `RelOL.Prob.semLift`, `RelOL.Prob.sem_isSubprob`, `RelOL.Prob.sem_isProbability`,
  `RelOL.Prob.loopSem_isSubprob`, `RelOL.Prob.quad_scale`, `RelOL.Prob.LosslessOn`,
  `RelOL.Prob.prhl_assign`, `RelOL.Prob.prhl_sample`, `RelOL.Prob.prhl_sample_left`,
  `RelOL.Prob.prhl_sample_right`, `RelOL.Prob.prhl_while_left`, `RelOL.Prob.prhl_while_right`
- [Finite execution](../RelationalOutcomeLogic/Prob/Finite.lean)
  `RelOL.Prob.Finite.Row`, `RelOL.Prob.Finite.toWeight`, `RelOL.Prob.Finite.isProbability`,
  `RelOL.Prob.Finite.eventMass_toWeight`, `RelOL.Prob.Finite.Program`,
  `RelOL.Prob.Finite.Program.toCmd`, `RelOL.Prob.Finite.Program.run`,
  `RelOL.Prob.Finite.Program.toCmd_truncate`, `RelOL.Prob.Finite.Program.executes`,
  `RelOL.Prob.Finite.Program.sem_toCmd`, `RelOL.Prob.Finite.Program.derive`
- [Certificate search](../RelationalOutcomeLogic/Prob/CertificateSearch.lean)
  `RelOL.Prob.Finite.IsJoint`, `RelOL.Prob.Finite.IsJoint.sound`,
  `RelOL.Prob.Finite.IsDeficit`, `RelOL.Prob.Finite.Cut.certificate`,
  `RelOL.Prob.Finite.Result`, `RelOL.Prob.Finite.search`,
  `RelOL.Prob.Finite.Result.coupled`, `RelOL.Prob.Finite.Result.refutes`,
  `RelOL.Prob.Finite.Program.refute`
- [Sampling](../RelationalOutcomeLogic/Prob/Sampling.lean)
  `RelOL.Prob.quad_sample_map`,
  `RelOL.Prob.Cmd.draw`, `RelOL.Prob.Cmd.normalized_draw`,
  `RelOL.Prob.pushforward_equiv`, `RelOL.Prob.coupled_bijection`,
  `RelOL.Prob.coupled_identity`, `RelOL.Prob.coupled_same_draw`,
  `RelOL.Prob.coupled_swap_samples`, `RelOL.Generic.Derives.sample_id`,
  `RelOL.Generic.Derives.rnd`, `RelOL.Generic.Derives.rnd_map`,
  `RelOL.Generic.Derives.swap_samples`
- [Approximate couplings and failure events](../RelationalOutcomeLogic/Prob/Approximate.lean)
  `RelOL.Weight.eventProb`, `RelOL.Weight.eventProb_eq_mass_restrict`,
  `RelOL.Weight.eventProb_finset`, `RelOL.Weight.eventProb_eq_zero_iff`,
  `RelOL.Prob.eventGap`, `RelOL.Prob.approxCouple`, `RelOL.Prob.approxCouple_zero_iff`,
  `RelOL.Prob.approxCouple.mono`, `RelOL.Prob.approxCouple.add`, `RelOL.Prob.approxCouple.bind`,
  `RelOL.Prob.approxCouple_same_draw`, `RelOL.Prob.approxCouple_of_bad`,
  `RelOL.Prob.approxCouple.eventGap_le`, `RelOL.Prob.fundamental_lemma`,
  `RelOL.Generic.SumConverges.approxCouple`, `RelOL.Generic.SumConverges.approxCouple_of_sum`,
  `RelOL.Generic.Derives.up_to_bad`, `RelOL.Generic.Derives.event_gap`,
  `RelOL.Generic.Derives.approx_sample`
- [Conditioning and optimal mismatch](../RelationalOutcomeLogic/Prob/Conditioning.lean)
  `RelOL.Prob.normalize`, `RelOL.Prob.normalize_probability`, `RelOL.Prob.mass_smul_normalize`,
  `RelOL.Prob.restrict_le`, `RelOL.Prob.fiberLaw`, `RelOL.Prob.pushforward_apply`,
  `RelOL.Prob.bind_fiberLaw`, `RelOL.Prob.excess`, `RelOL.Prob.approxCouple_eq_iff`,
  `RelOL.Prob.approxCouple_condition_iff`
- [Cost](../RelationalOutcomeLogic/Prob/Cost.lean)
  `RelOL.Prob.costSem`, `RelOL.Prob.costSem_eq_running_add_terminal`,
  `RelOL.Prob.costSem_le_of_potential`, `RelOL.Prob.expectation_loopSem_add_potential`,
  `RelOL.Prob.loopSem_probability_of_costSem_ne_top`,
  `RelOL.Prob.loopSem_probability_of_potential`, `RelOL.Prob.loopSem_probability_of_rank`,
  `RelOL.Prob.CostedKernel`, `RelOL.Prob.CostedKernel.run`,
  `RelOL.Prob.CostedKernel.loop_wp_eq_costSem`, `RelOL.Prob.CostQuad`,
  `RelOL.Prob.CostQuad.of_pointwise`, `RelOL.Prob.CostQuad.of_derivation`, `RelOL.Prob.CostQuad.post`,
  `RelOL.Prob.CostQuad.at_pure`, `RelOL.Prob.CostQuad.reserve`,
  `RelOL.Prob.CostQuad.seq`, `RelOL.Prob.CostQuad.while_of_quad`, `RelOL.Prob.CostQuad.while_fam`
- [Reconstruction](../RelationalOutcomeLogic/Prob/Reconstruction.lean)
  `RelOL.Prob.bind_loopSem_of_silent_probability`,
  `RelOL.Prob.bind_loopSem_of_silent_potential`, `RelOL.Prob.ProbabilisticObservation`,
  `RelOL.Prob.quad_reconstruct_while_probabilistic`
- [Adaptive rejection and refill](../RelationalOutcomeLogic/Prob/Retry.lean)
  `RelOL.Prob.Retry.pending`, `RelOL.Prob.Retry.run`, `RelOL.Prob.Retry.work`,
  `RelOL.Prob.Retry.Trial`, `RelOL.Prob.Retry.adaptive`,
  `RelOL.Prob.Retry.refill`, `RelOL.Prob.Retry.refill_exact`

## Tactics

[Tactics](../RelationalOutcomeLogic/Tactics.lean) provides `rol`, `rol_step`,
`rol_vcg`, `rol_quad`, `rol_compute`, `rol_exec`, `relol`, `relol_step`, `relol_vcg`,
`rol_seq`, `rol_sample`, `rol_rnd`, `rol_assign`, `rol_frame`, `rol_modifies`,
`rol_stable`, `rol_while`, `rol_fuel`, `rol_entail`, `rol_support`,
`rol_normalize`, `rol_num`, `rol_finite` and `rol_converges`. See the [usage guide](../README.md#building-proofs-with-the-rules)
and [regression checks](../scripts/DerivationGate.lean).
[`symexec`](../RelationalOutcomeLogic/Generic/Language.lean) simplifies semantic
goals with rules from the imported Set and Prob language modules.

## Subsumption

- [OL](../RelationalOutcomeLogic/Subsumption.lean)
  `OL.triple`, `OL.triple_seq`, `RelOL.triple_iff_quadSem`, `RelOL.embedU_oplus`
- [RHL](../RelationalOutcomeLogic/Subsumption.lean)
  `RelOL.rhl_iff_quad`, `RelOL.rhl_while_async`
- [pRHL](../RelationalOutcomeLogic/Subsumption.lean)
  `RelOL.Algebra.Weighted.Coupled.support_couple`

The [generic coupling rules](../RelationalOutcomeLogic/Generic/Coupling.lean)
define `RelOL.Generic.prhl` and prove `RelOL.Generic.prhl_iff_quad`.

## Expressivity

[Expressivity](../RelationalOutcomeLogic/Expressivity.lean) gives the
[derivability characterizations](../README.md#expressivity) and their limits.

- Unary and hyper-triples use `RelOL.Expressivity.ol_iff_derives`,
  `RelOL.Expressivity.derives_exact_iff`, `RelOL.Expressivity.hoare_iff_derives`,
  `RelOL.Expressivity.incorrectness_iff_derives`, `RelOL.Expressivity.withGhost`,
  `RelOL.Expressivity.mem_withGhost`, `RelOL.Expressivity.mem_ghost_image`,
  `RelOL.Expressivity.hyperTriple` and `RelOL.Expressivity.hyperTriple_iff_derives`.
- Relational properties use `RelOL.Expressivity.rhl_iff_derives`,
  `RelOL.Expressivity.relational_incorrectness_iff_derives`,
  `RelOL.Expressivity.forall_exists_iff_derives`, `RelOL.Expressivity.refinement_iff_derives`,
  `RelOL.Expressivity.gni_iff_derives` and `RelOL.Expressivity.violation_iff_derives`.
- Quantitative properties use `RelOL.Expressivity.prhl_iff_derives`,
  `RelOL.Expressivity.expectation_iff_derives` and `RelOL.Expressivity.cost_iff_derives`.
  The refutation theorems are `RelOL.Expressivity.not_derives_couple_iff_deficit` and
  `RelOL.Expressivity.not_derives_couple_iff_bugCert`.
- The separations are `RelOL.Expressivity.equality_not_independent_ol`,
  `RelOL.Expressivity.equality_not_support_only` and
  `RelOL.Expressivity.split_not_single_coupling`. The latter uses
  `RelOL.Expressivity.commonMassAt` and `RelOL.Expressivity.commonMassAt_iff`.

## Examples

### Expressivity and refutation

- [Examples](../RelationalOutcomeLogic/Examples/Expressivity.lean)
  `RelOL.Expressivity.Examples.leak_counterexample`,
  `RelOL.Expressivity.Examples.skip_cannot_mix_inputs`,
  `RelOL.Prob.ExpressivityExamples.coin_bug_exists`,
  `RelOL.Prob.ExpressivityExamples.no_support_test_for_probability_equality`,
  `RelOL.Prob.ExpressivityExamples.half_split_not_prhl`,
  `RelOL.Prob.ExpressivityExamples.spin_needs_reverse`,
  `RelOL.Prob.ExpressivityExamples.infinite_mass_needs_reverse`,
  `RelOL.Prob.ExpressivityExamples.infinite_neighbors`

### Semirings

- [Semirings](../RelationalOutcomeLogic/Examples/Semirings.lean)
  `RelOL.Generic.WeightedPrograms.countdown_sem`,
  `RelOL.Generic.AsyncExamples.observed_equal`, `RelOL.Generic.AsyncExamples.slow_mass`,
  `RelOL.Generic.InstanceExamples.routes_sem`,
  `RelOL.Generic.InstanceExamples.routes_derivation`,
  `RelOL.Generic.InstanceExamples.counting_routes`,
  `RelOL.Generic.InstanceExamples.tropical_routes`,
  `RelOL.Generic.InstanceExamples.counting_drop_route_certificate`,
  `RelOL.Generic.InstanceExamples.tropical_drop_route_certificate`,
  `RelOL.Generic.TraceExamples.logging_countdown`,
  `RelOL.Generic.TraceExamples.swapped_logs_not_coupled`

### Set

- [Basics](../RelationalOutcomeLogic/Examples/Set/Basics.lean)
  `RelOL.framed_increment`, `RelOL.framed_control_flow`, `RelOL.simultaneous_updates`,
  `RelOL.choice_copy_derivation`, `RelOL.retry_exit_derivation`,
  `RelOL.SetAsyncExamples.countdown_different_strides`, `OL.malloc_spec`
- [Noninterference](../RelationalOutcomeLogic/Examples/Set/Noninterference.lean)
  `RelOL.insecure`, `RelOL.not_NI`, `RelOL.leak_insecure`,
  `RelOL.secProg_derivation`,
  `RelOL.not_NI_leakLoop`, `RelOL.CNI_secProg`, `RelOL.not_CNI_prog`, `RelOL.gni_cert`,
  `RelOL.not_GNI`
- [Translation](../RelationalOutcomeLogic/Examples/Set/Translation.lean)
  `RelOL.correct_translation`, `RelOL.not_refines`,
  `RelOL.loopSem_errLoopSem_couple`, `RelOL.quadH_while_couple`,
  `RelOL.translation_bug_exhaustive`, `RelOL.translation_loop_bug`, `RelOL.refines_iff_quadH`
- [Compiler](../RelationalOutcomeLogic/Examples/Set/Compiler.lean)
  `RelOL.lower_correct`, `RelOL.lower_correct_couple`, `RelOL.lower_terminates`,
  `RelOL.lower_couple`, `RelOL.lower_sim`,
  `RelOL.miscompiled`, `RelOL.lowerBug_not_correct`

### Probability

- [Basics](../RelationalOutcomeLogic/Examples/Probability/Basics.lean)
  `RelOL.Prob.Examples.support_coupling_not_enough`,
  `RelOL.Prob.Examples.fair_choice_left_derivation`,
  `RelOL.Prob.LoopExamples.retry_opposite_derivation`,
  `RelOL.Prob.CertificateExamples.fair_biased_refuted`,
  `RelOL.Prob.PRHLExamples.retry_opposite_prhl`,
  `RelOL.Prob.PRHLExamples.opposite_by_bijection`,
  `RelOL.Prob.PRHLExamples.swap_independent_writes`, `RelOL.Prob.PRHLExamples.copy_second_gap`,
  `RelOL.Prob.PRHLExamples.sample_then_negate_derivation`,
  `RelOL.Prob.PRHLExamples.fair_biased_not_derivable`
- [Loops](../RelationalOutcomeLogic/Examples/Probability/Loops.lean)
  `RelOL.Prob.AsyncExamples.sampling_async_spec`,
  `RelOL.Prob.AsyncExamples.unranked_starvation_is_unsound`,
  `RelOL.Prob.UnrollExamples.source_derivation`,
  `RelOL.Prob.UnrollExamples.faulty_spec_refuted`
- [RejectionSampling](../RelationalOutcomeLogic/Examples/Probability/RejectionSampling.lean)
  `RelOL.Prob.OutcomeLoops.Rejection.loop_derivation`,
  `RelOL.Prob.OutcomeLoops.Rejection.trial_derivation`,
  `RelOL.Prob.OutcomeLoops.Rejection.loop_contract`,
  `RelOL.Prob.OutcomeLoops.Rejection.costed_loop_contract`,
  `RelOL.Prob.OutcomeLoops.Rejection.costed_reporting_contract`,
  `RelOL.Prob.OutcomeLoops.Rejection.zero_acceptance_infinite_work`
- [Prefetching](../RelationalOutcomeLogic/Examples/Probability/Prefetching.lean)
  `RelOL.Prob.AsyncReconstruction.Prefetch.run`,
  `RelOL.Prob.AsyncReconstruction.Prefetch.prefetch_quad`,
  `RelOL.Prob.AsyncReconstruction.Retry.run`,
  `RelOL.Prob.AsyncReconstruction.Retry.retry_quad`
- [Boundaries](../RelationalOutcomeLogic/Examples/Probability/Boundaries.lean)
  `RelOL.Prob.OutcomeLoops.Boundary.unit_mass_limit_only`,
  `RelOL.Prob.OutcomeLoops.Boundary.sup_exits_ne_sum`,
  `RelOL.Prob.OutcomeLoops.Boundary.overlapping_derivation`,
  `RelOL.Prob.OutcomeLoops.Boundary.self_loop_derivation`,
  `RelOL.Prob.OutcomeLoops.Boundary.unequal_termination_derivation`,
  `RelOL.Prob.OutcomeLoops.CostBoundary.partial_return_seq_contract`,
  `RelOL.Prob.AsyncReconstruction.Boundary.unbounded_observation_lost`
- [Search](../RelationalOutcomeLogic/Examples/Probability/Search.lean)
  `RelOL.Prob.Search.search_derivation`,
  `RelOL.Prob.Search.cached_outcome_spec_refuted`,
  `RelOL.Prob.Search.search_outcome_quad`, `RelOL.Prob.Search.resultSpec_mass_one`,
  `RelOL.Prob.Search.resultSpec_observed_eq`, `RelOL.Prob.Search.full_early_prhl`,
  `RelOL.Prob.Search.observed_equal`, `RelOL.Prob.Search.outputJoint_isCoupling`,
  `RelOL.Prob.Search.cost_coupling`, `RelOL.Prob.Search.early_savingEvent_mass_ge_hit`,
  `RelOL.Prob.Search.full_savingEvent_mass_zero`, `RelOL.Prob.Search.cached_bug`,
  `RelOL.Prob.Search.cached_spec_refuted`, `RelOL.Prob.Search.cached_full_supports_equal`,
  `RelOL.Prob.Search.fair_two_false_event_masses`

### Speculative decoding

For the output law and work budget, start with `RelOL.Prob.Speculative.decoder_cost_quad`.
The postcondition allows a continuation to charge for the tokens that it receives.

- [Sampler](../RelationalOutcomeLogic/Examples/Probability/SpeculativeDecoding/Sampler.lean)
  `RelOL.Prob.Speculative.stepWith`, `RelOL.Prob.Speculative.step_output`,
  `RelOL.Prob.Speculative.step_outcome_contract`,
  `RelOL.Prob.Speculative.step_outcome_quad`
- [Grammar masks](../RelationalOutcomeLogic/Examples/Probability/SpeculativeDecoding/Structured.lean)
  `RelOL.Prob.Speculative.Structured.guard_correct`,
  `RelOL.Prob.Speculative.Structured.guard_correct_iff`,
  `RelOL.Prob.Speculative.Structured.compareOutputs`,
  `RelOL.Prob.Speculative.Structured.faulty_passes_support_checks`,
  `RelOL.Prob.Speculative.Structured.second_token_bias`,
  `RelOL.Prob.Speculative.Structured.faulty_refuted`,
  `RelOL.Prob.Speculative.Structured.corrected_derivation`
- [Programs](../RelationalOutcomeLogic/Examples/Probability/SpeculativeDecoding/Programs.lean)
  `RelOL.Prob.Speculative.run`, `RelOL.Prob.Speculative.decode`,
  `RelOL.Prob.Speculative.draftBlock`, `RelOL.Prob.Speculative.verifyBuffer`,
  `RelOL.Prob.Speculative.delayed`, `RelOL.Prob.Speculative.Run.packets`,
  `RelOL.Prob.Speculative.bufferedRelease`, `RelOL.Prob.Speculative.RoundLaw.round`
- [Spec](../RelationalOutcomeLogic/Examples/Probability/SpeculativeDecoding/Spec.lean)
  `RelOL.Prob.Speculative.resultSpec`, `RelOL.Prob.Speculative.Accounted`,
  `RelOL.Prob.Speculative.operationCost`, `RelOL.Prob.Speculative.costedRun`
- [Proof](../RelationalOutcomeLogic/Examples/Probability/SpeculativeDecoding/Proof.lean)
  `RelOL.Prob.Speculative.buffered_eq_delayed`, `RelOL.Prob.Speculative.BufferRefinement.local_square`,
  `RelOL.Prob.Speculative.BufferRefinement.layer_quad`,
  `RelOL.Prob.Speculative.BufferRefinement.verifier_quad`,
  `RelOL.Prob.Speculative.delayed_quad_family`, `RelOL.Prob.Speculative.decoder_quad_family`,
  `RelOL.Prob.Speculative.run_output`,
  `RelOL.Prob.Speculative.decode_fuel_irrelevant`, `RelOL.Prob.Speculative.decode_eq_run`,
  `RelOL.Prob.Speculative.decode_accounted`,
  `RelOL.Prob.Speculative.expected_targetCalls_le`, `RelOL.Prob.Speculative.expected_draftTokens_le`,
  `RelOL.Prob.Speculative.decoder_outcome_quad`, `RelOL.Prob.Speculative.decoder_cost_quad`,
  `RelOL.Prob.Speculative.run_quantitative_contract`, `RelOL.Prob.Speculative.run_quantitative_bounds`,
  `RelOL.Prob.Speculative.perfect_single_round`,
  `RelOL.Prob.Speculative.expected_perfect_single_round_calls`
- [RoundLaw](../RelationalOutcomeLogic/Examples/Probability/SpeculativeDecoding/RoundLaw.lean)
  `RelOL.Prob.Speculative.RoundLaw.survival`, `RelOL.Prob.Speculative.RoundLaw.counting`,
  `RelOL.Prob.Speculative.RoundLaw.countSpec`, `RelOL.Prob.Speculative.RoundLaw.countSpec_map`,
  `RelOL.Prob.Speculative.two_token_packets`,
  `RelOL.Prob.Speculative.expected_two_token_calls`, `RelOL.Prob.Speculative.RoundLaw.round_stats`,
  `RelOL.Prob.Speculative.RoundLaw.round_count_contract`,
  `RelOL.Prob.Speculative.RoundLaw.round_emitted_contract`,
  `RelOL.Prob.Speculative.RoundLaw.expected_emitted`,
  `RelOL.Prob.Speculative.RoundLaw.expected_emitted_geometric`
- [Faults](../RelationalOutcomeLogic/Examples/Probability/SpeculativeDecoding/Faults.lean)
  `RelOL.Prob.Speculative.wrongFallback_outcome_contract_refuted`,
  `RelOL.Prob.Speculative.Implementation.bonus_output_contract_refuted`,
  `RelOL.Prob.Speculative.acceptanceGapPacketLeak`,
  `RelOL.Prob.Speculative.acceptance_gap_contract_refuted`,
  `RelOL.Prob.Speculative.secret_packet_contract_refuted`
- [Case](../RelationalOutcomeLogic/Examples/Probability/SpeculativeDecoding/Case.lean)
  `RelOL.Prob.Speculative.adaptive_example`, `RelOL.Prob.Speculative.adaptive_work`,
  `RelOL.Prob.Speculative.imperfect_round_expected_emitted`,
  `RelOL.Prob.Speculative.perfect_round_expected_emitted`,
  `RelOL.Prob.Speculative.run_payload_private`, `RelOL.Prob.Speculative.bufferedRelease_law`,
  `RelOL.Prob.Speculative.bufferedRelease_private`

### Parallel sampling

For a finite cap, `RelOL.Prob.ParallelSampling.collector_capped_contract`
separates success from exhaustion even at zero acceptance. With positive
acceptance, `RelOL.Prob.ParallelSampling.collector_contract` bounds expected
launches with or without a cap. The exact expected number of committed jobs
applies to the uncapped collector.

- [Programs](../RelationalOutcomeLogic/Examples/Probability/ParallelSampling/Programs.lean)
  `RelOL.Prob.ParallelSampling.sampler`, `RelOL.Prob.ParallelSampling.reference`,
  `RelOL.Prob.ParallelSampling.run`,
  `RelOL.Prob.ParallelSampling.collector`
- [Spec](../RelationalOutcomeLogic/Examples/Probability/ParallelSampling/Spec.lean)
  `RelOL.Prob.ParallelSampling.iid`, `RelOL.Prob.ParallelSampling.reference_probability`,
  `RelOL.Prob.ParallelSampling.reference_capped_probability`,
  `RelOL.Prob.ParallelSampling.reference_expected_total`,
  `RelOL.Prob.ParallelSampling.reference_expected_count`,
  `RelOL.Prob.ParallelSampling.reference_expected_count_uncapped`,
  `RelOL.Prob.ParallelSampling.reference_values`, `RelOL.Prob.ParallelSampling.Matches`,
  `RelOL.Prob.ParallelSampling.CappedContract`, `RelOL.Prob.ParallelSampling.Contract`
- [Proof](../RelationalOutcomeLogic/Examples/Probability/ParallelSampling/Proof.lean)
  `RelOL.Prob.ParallelSampling.observation`, `RelOL.Prob.ParallelSampling.run_view`,
  `RelOL.Prob.ParallelSampling.run_quad`, `RelOL.Prob.ParallelSampling.collector_tally`,
  `RelOL.Prob.ParallelSampling.accounting_derivation`,
  `RelOL.Prob.ParallelSampling.collector_coupled`, `RelOL.Prob.ParallelSampling.collector_work`,
  `RelOL.Prob.ParallelSampling.collector_probability`,
  `RelOL.Prob.ParallelSampling.collector_expected_committed`,
  `RelOL.Prob.ParallelSampling.collector_expected_started`,
  `RelOL.Prob.ParallelSampling.collector_values`
- [Faults](../RelationalOutcomeLogic/Examples/Probability/ParallelSampling/Faults.lean)
  `RelOL.Prob.ParallelSampling.completionRace_refuted`,
  `RelOL.Prob.ParallelSampling.duplicateRisk`, `RelOL.Prob.ParallelSampling.duplicate_approx`,
  `RelOL.Prob.ParallelSampling.duplicate_event_gap`,
  `RelOL.Prob.ParallelSampling.duplicate_gap_tight`, `RelOL.Prob.ParallelSampling.duplicate_half_gap`,
  `RelOL.Prob.ParallelSampling.duplicate_refuted`, `RelOL.Prob.ParallelSampling.stale_refuted`
- [Case](../RelationalOutcomeLogic/Examples/Probability/ParallelSampling/Case.lean)
  `RelOL.Prob.ParallelSampling.collector_contract`,
  `RelOL.Prob.ParallelSampling.collector_capped_contract`,
  `RelOL.Prob.ParallelSampling.collector_population`, `RelOL.Prob.ParallelSampling.ordered_race`,
  `RelOL.Prob.ParallelSampling.adaptive_quad`, `RelOL.Prob.ParallelSampling.validate_quad`,
  `RelOL.Prob.ParallelSampling.validated_generation`

### ML systems

- [Expert capacity](../RelationalOutcomeLogic/Examples/Probability/ExpertCapacity.lean)
  `RelOL.Prob.ExpertCapacity.quotaLaw`, `RelOL.Prob.ExpertCapacity.random_quota_derivation`,
  `RelOL.Prob.ExpertCapacity.fixed_quota_iff`, `RelOL.Prob.ExpertCapacity.independent_local`,
  `RelOL.Prob.ExpertCapacity.token_marginals`, `RelOL.Prob.ExpertCapacity.same_shard`,
  `RelOL.Prob.ExpertCapacity.optimal_error`, `RelOL.Prob.ExpertCapacity.distinct`
- [Rollout filtering](../RelationalOutcomeLogic/Examples/Probability/RolloutFiltering.lean)
  `RelOL.Prob.RolloutFiltering.priced`, `RelOL.Prob.RolloutFiltering.refill_contract`,
  `RelOL.Prob.RolloutFiltering.batch_contract`, `RelOL.Prob.RolloutFiltering.prompt_law`,
  `RelOL.Prob.RolloutFiltering.prompt_preserved_iff`,
  `RelOL.Prob.RolloutFiltering.independent_choice`, `RelOL.Prob.RolloutFiltering.exhaustion`,
  `RelOL.Prob.RolloutFiltering.trained_apply`, `RelOL.Prob.RolloutFiltering.scheduling_bias`,
  `RelOL.Prob.RolloutFiltering.work_and_cap`
- [Nucleus sampling](../RelationalOutcomeLogic/Examples/Probability/NucleusSampling.lean)
  `RelOL.Prob.NucleusSampling.nucleus_mass`, `RelOL.Prob.NucleusSampling.start`,
  `RelOL.Prob.NucleusSampling.step`, `RelOL.Prob.NucleusSampling.retained`,
  `RelOL.Prob.NucleusSampling.trial`, `RelOL.Prob.NucleusSampling.sampler`,
  `RelOL.Prob.NucleusSampling.sampler_contract`, `RelOL.Prob.NucleusSampling.progress`,
  `RelOL.Prob.NucleusSampling.safe_cap`, `RelOL.Prob.NucleusSampling.first_pass`,
  `RelOL.Prob.NucleusSampling.fallback_repair`, `RelOL.Prob.NucleusSampling.premature_cap`
- [Dropout replay](../RelationalOutcomeLogic/Examples/Probability/DropoutReplay.lean)
  `RelOL.Prob.DropoutReplay.replay_derivation`, `RelOL.Prob.DropoutReplay.seeded_derivation`,
  `RelOL.Prob.DropoutReplay.trace_equal`, `RelOL.Prob.DropoutReplay.marginals`,
  `RelOL.Prob.DropoutReplay.mismatch_prob`, `RelOL.Prob.DropoutReplay.optimal_error`,
  `RelOL.Prob.DropoutReplay.gradient_bias`
- [Importance correction](../RelationalOutcomeLogic/Examples/Probability/ImportanceCorrection.lean)
  `RelOL.Prob.ImportanceCorrection.covered`, `RelOL.Prob.ImportanceCorrection.score_derivation`,
  `RelOL.Prob.ImportanceCorrection.payoff`, `RelOL.Prob.ImportanceCorrection.exact_iff`,
  `RelOL.Prob.ImportanceCorrection.unclipped_iff`, `RelOL.Prob.ImportanceCorrection.clipping_gap`,
  `RelOL.Prob.ImportanceCorrection.absent_token`, `RelOL.Prob.ImportanceCorrection.rollout_repair`,
  `RelOL.Prob.ImportanceCorrection.lost_sixth`, `RelOL.Prob.ImportanceCorrection.rollout_error`,
  `RelOL.Prob.ImportanceCorrection.scored_contract`,
  `RelOL.Prob.ImportanceCorrection.corrected_training_iff`

## Renames

### Phase 2 (shared weights)

Probability weights use a single universe for the state types. New iteration
models supply monotonicity of addition and preservation of increasing limits.

- `RelOL.Weight.bind_assoc` → `RelOL.Algebra.Weighted.bind_assoc` (`RelOL.Weight` is now
  `Weighted.Weight ℝ≥0∞` and the old name remains available as an export)

### Phases 3–4 (generic rules and probability)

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

### Phase 5 (Set as the reachability instance)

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

### Phase 6 (set encoding)

- `RelOL.BooleanBridge.coupled_iff`, `RelOL.BooleanBridge.decode`,
  `RelOL.BooleanBridge.encode_loopSem` → `RelOL.SetEncoding.coupled_iff`,
  `RelOL.SetEncoding.decode`, `RelOL.SetEncoding.encode_loopSem`

### Phase 7 (case studies)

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
