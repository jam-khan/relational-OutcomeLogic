import RelationalOutcomeLogic.Prob.Language
import RelationalOutcomeLogic.Set.Rules

/-!
# Constructing relational derivations

`rol_step` selects a rule by command and assertion shape. `rol` repeats these
steps and tries to discharge simple entailments. Give a missing intermediate
assertion with `rol_seq`, or supply the two loop families with `rol_while`.
The other tactics simplify the resulting mathematical obligations. The default
simplification sets contain no command semantics or completeness theorem.
-/

namespace RelOL

open Lean.Parser.Tactic

/-- Compose two proofs through the specified assertion. -/
macro "rol_seq " mid:term : tactic =>
  `(tactic| refine Generic.Derives.seq (Q := $mid) ?_ ?_)

/-- Give the active and exit families. The four goals are the two guard
obligations, the body derivation for each round, and convergence of the exits. -/
macro "rol_while " active:term:max exits:term:max : tactic =>
  `(tactic| refine Generic.Derives.while_fam (φ := $active) (ψ := $exits) ?_ ?_ ?_ ?_)

/-- Supply a statewise coupling for two primitive samples. -/
macro "rol_sample " witness:term : tactic =>
  `(tactic| exact Generic.Derives.couple_act $witness)

/-- A finite witness for loops with independent fuel budgets. -/
macro "rol_fuel " left:term:max right:term:max : tactic =>
  `(tactic| (apply Generic.Derives.fuel $left $right; simp only [Generic.Cmd.truncate]))

/-- Normalize support through sums, scaling, pure outcomes and pushforwards.
An optional list unfolds local guards and distributions. -/
syntax "rol_support" (" [" (simpStar <|> simpErase <|> simpLemma),* "]")? : tactic

macro_rules
  | `(tactic| rol_support) => `(tactic| rol_support [and_true])
  | `(tactic| rol_support [$ts,*]) =>
    `(tactic| (try refine Generic.exactly_entail_iff.mpr ?_);
      simp only [$ts,*, Generic.entail, Generic.onSupport, Generic.exactly,
        set_supportedIn_iff, Algebra.Weighted.supportedIn_iff, Algebra.Weighted.pushforward,
        Weight.forall_support_smul, Weight.forall_support_add, Weight.forall_support_bind,
        Weight.mem_support_restrict_iff, Weight.support_zero, Weight.support_pure,
        Set.mem_singleton_iff, Set.notMem_empty,
        and_imp, forall_eq, forall_eq', true_and, and_true, implies_true, forall_const,
        false_implies, not_false_eq_true, not_true_eq_false, Bool.false_eq_true,
        Bool.true_eq_false, reduceCtorEq])

/-- Normalize local outcome algebra without expanding a kernel into scalar sums. -/
syntax "rol_normalize" (" [" (simpStar <|> simpErase <|> simpLemma),* "]")? : tactic

macro_rules
  | `(tactic| rol_normalize) => `(tactic| rol_normalize [and_true])
  | `(tactic| rol_normalize [$ts,*]) =>
    `(tactic| simp only [$ts,*, Generic.oplus_exactly, Generic.exactly_self,
        Generic.oplus_emp, Generic.emp_oplus, OutcomeModel.pure_bind, OutcomeModel.bind_pure,
        OutcomeModel.empty_bind, OutcomeModel.bind_empty, OutcomeModel.empty_add,
        OutcomeModel.add_empty, set_bind_eq, set_add_eq, set_pure_eq, set_empty_eq,
        kleisli_singleton, kleisli_union, kleisli_empty, Weight.outcome_bind,
        Weight.outcome_add, Weight.outcome_empty, Weight.outcome_pure, Weight.pure_bind,
        Weight.bind_pure, Weight.zero_bind, Weight.bind_zero, Weight.smul_bind,
        Weight.add_bind, Weight.bind_add, Weight.mass_pure, Weight.mass_add, Weight.mass_smul,
        Weight.mass_zero, Weight.expectation_zero, Weight.expectation_pure,
        Weight.expectation_bind, Weight.expectation_add, Weight.expectation_smul,
        Weight.expectation_pushforward, Algebra.Weighted.mass_pushforward, smul_add, smul_smul,
        pow_succ, one_smul, zero_smul, zero_add, add_zero, one_mul, mul_one, and_true,
        Bool.false_eq_true, Bool.true_eq_false, if_true, if_false] <;>
      try exact Generic.exactly_self _ _)

/-- Apply the relevant closure law for a family of exits. Exact outputs
with named sums leave two equalities to prove. -/
macro "rol_converges" : tactic =>
  `(tactic| first
    | exact Generic.SumConverges.couple _
    | exact Generic.SumConverges.lifted _
    | exact Generic.SumConverges.massEq _ _
    | exact Generic.SumConverges.expectation_le _ _ _ _
    | exact Generic.SumConverges.exactly _ _
    | refine Generic.SumConverges.exactly_of_sums ?_ ?_)

/-- Solve structural entailments by reducing them to smaller assertion pairs. -/
syntax "rol_entail" : tactic

macro_rules
  | `(tactic| rol_entail) =>
    `(tactic| first
      | assumption
      | exact Generic.entail_refl _
      | exact Generic.entail_rtop _
      | exact Generic.rbot_entail _
      | exact Generic.couple_split _
      | exact Prob.scale_couple _ _
      | exact Prob.scale_massEq _ _ _
      | exact Prob.oplus_massEq _ _ _ _
      | exact Prob.scale_expectationLe _ _ _ _ _
      | exact Prob.oplus_expectationLe _ _ _ _ _ _
      | solve | (with_reducible refine Generic.entail_both ?_ ?_) <;> rol_entail
      | solve | (with_reducible refine Generic.disj_entail ?_ ?_) <;> rol_entail
      | solve | (with_reducible refine Generic.existsA_entail ?_); intro; rol_entail
      | solve | refine Generic.oplus_mono ?_ ?_ <;> rol_entail
      | solve | refine Generic.oplus_onSupport ?_ ?_ <;> rol_entail
      | solve | refine Prob.scale_mono _ ?_; rol_entail
      | solve | (with_reducible refine Generic.both_left ?_); rol_entail
      | solve | (with_reducible refine Generic.both_right ?_); rol_entail
      | solve | refine Generic.couple_mono ?_; simp_all
      | solve | refine Prob.couple_onSupport ?_; simp_all
      | solve | refine Generic.exactly_entail_iff.mpr ?_; rol_support
      | solve | refine Generic.exactly_entail_iff.mpr ?_; rol_normalize)

/-- Take one syntax-directed step. More specific assertion rules precede
general primitive actions. Sequencing can infer a final assignment's preimage. -/
macro "rol_step" : tactic =>
  `(tactic| first
    | exact Generic.Derives.skip _
    | exact Generic.Derives.top _ _ _
    | exact Generic.Derives.bot _ _ _
    | apply Generic.Derives.skip_of_entail
    | with_reducible refine Generic.Derives.both_post ?_ ?_
    | apply Generic.Derives.couple_while
    | apply Generic.Derives.couple_ite
    | apply Generic.Derives.ite
    | apply Generic.Derives.couple_choice
    | apply Generic.Derives.choice
    | apply Generic.Derives.split
    | apply Generic.Derives.scale
    | with_reducible refine Generic.Derives.cases_disj ?_ ?_
    | with_reducible refine Generic.Derives.cases_existsA ?_
    | apply Generic.Derives.seq_couple_assign
    | apply Generic.Derives.seq_assign_atom
    | apply Generic.Derives.seq_act
    | apply Generic.Derives.couple_assign
    | apply Generic.Derives.assign_atom
    | apply Generic.Derives.couple_set_act
    | apply Generic.Derives.couple_act
    | apply Generic.Derives.sample_left
    | apply Generic.Derives.sample_right
    | apply Generic.Derives.lifted_act
    | apply Generic.Derives.sample_mass
    | apply Generic.Derives.sample_expectation
    | apply Generic.Derives.act_support
    | apply Generic.Derives.act_from_exact
    | apply Generic.Derives.act
    | apply Generic.Derives.act_left
    | apply Generic.Derives.act_right)

/-- Repeat program steps and discharge routine side conditions. Unsolved
goals expose the remaining choices of invariants, witnesses or local facts. -/
macro "rol" : tactic =>
  `(tactic| repeat1' first
    | assumption
    | rol_step
    | rol_entail
    | solve | rol_support
    | solve | rol_normalize
    | solve | simp_all)

end RelOL
