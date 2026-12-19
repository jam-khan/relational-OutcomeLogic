import RelationalOutcomeLogic.Generic.Execution
import RelationalOutcomeLogic.Prob.Sampling
import RelationalOutcomeLogic.Prob.Cost
import RelationalOutcomeLogic.Prob.Approximate
import RelationalOutcomeLogic.Set.Frame
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Finiteness

/-!
# Constructing relational derivations

`rol_step` selects a rule by command and assertion shape. `rol` repeats these
steps and tries to discharge simple entailments. Give a missing intermediate
assertion with `rol_seq`, or supply the two loop families with `rol_while`.
The other tactics simplify the resulting mathematical obligations. The default
simplification sets contain no command semantics or completeness theorem.

`rol_vcg` falls back to exact execution for loop-free fragments that do not
align structurally. An explicit coupling invariant or two indexed families
let it continue through a loop. For kernels and outcome transformers it uses
`rol_quad` to expose local obligations. It never guesses an invariant or a joint.
-/

namespace RelOL

open Lean.Parser.Tactic

/-- Compose two proofs through the specified assertion. -/
macro "rol_seq " mid:term : tactic =>
  `(tactic| refine Generic.Derives.seq (Q := $mid) ?_ ?_)

/-- Supply a statewise coupling for two primitive samples. -/
macro "rol_sample " witness:term : tactic =>
  `(tactic| exact Generic.Derives.couple_act $witness)

/-- Choose a bijection for a pair of samples. Check weight preservation
and then the desired postrelation on supported draws. -/
macro "rol_rnd " bij:term : tactic =>
  `(tactic| first
    | refine Generic.Derives.rnd_map $bij ?_ ?_
    | refine Generic.Derives.rnd $bij ?_ ?_)

/-- Check a finite write bound by decomposing commands. An opaque action
requires a supplied bound or a proof about its kernel. -/
syntax "rol_modifies" : tactic

macro_rules
  | `(tactic| rol_modifies) =>
    `(tactic| first
      | assumption
      | exact Cmd.Modifies.skip
      | solve | apply Cmd.Modifies.assign; decide
      | apply Cmd.Modifies.seq <;> rol_modifies
      | apply Cmd.Modifies.choice <;> rol_modifies
      | apply Cmd.Modifies.ite <;> rol_modifies
      | apply Cmd.Modifies.loop; rol_modifies
      | apply Cmd.Modifies.act)

/-- Check that the framed relation reads no variable in the write sets. -/
macro "rol_stable" : tactic =>
  `(tactic| (intro s t u v left right h
             unfold State.AgreeOutside at left right
             simpa (disch := decide) only [left, right] using h))

/-- Remove a shared final conjunct from the two assertions. Supply one
finite set of writable variable names per side. -/
macro "rol_frame " left:term:max right:term:max : tactic =>
  `(tactic| (first
    | refine Generic.Derives.frame_atom (L := $left) (R := $right) ?_ ?_ ?_ ?_
    | refine Generic.Derives.frame_atomW (L := $left) (R := $right) ?_ ?_ ?_ ?_
    | refine Generic.Derives.frame (L := $left) (R := $right) ?_ ?_ ?_ ?_) <;>
      try solve | rol_modifies | rol_stable)

/-- Substitute two assignments into a strong or weak postcondition and
simplify the resulting reads. Any arithmetic implication remains visible. -/
macro "rol_assign" : tactic =>
  `(tactic| first
    | exact Generic.Derives.assign_subst
    | exact Generic.Derives.assign_substW
    | (first | apply Generic.Derives.assign_atom | apply Generic.Derives.assign_atomW)
      <;> (intro s t; simp [State.subst, Function.update]))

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
        set_supportedIn_iff, set_pure_eq, Weight.outcome_pure, Algebra.Weighted.supportedIn_iff,
        Algebra.Weighted.pushforward,
        Weight.forall_support_smul, Weight.forall_support_add, Weight.forall_support_bind,
        Weight.mem_support_restrict_iff, Weight.support_zero, Weight.support_pure,
        Set.mem_singleton_iff, Set.notMem_empty,
        and_imp, forall_eq, forall_eq', true_and, and_true, implies_true, forall_const,
        false_implies, not_false_eq_true, not_true_eq_false, Bool.false_eq_true,
        Bool.true_eq_false, reduceCtorEq, ite_true, ite_false])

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
        Prob.CostedKernel.wp_zero, Weight.mass_zero, Weight.expectation_zero,
        Weight.expectation_pure,
        Weight.expectation_bind, Weight.expectation_add, Weight.expectation_smul,
        Weight.expectation_pushforward, Algebra.Weighted.mass_pushforward, smul_add, smul_smul,
        pow_succ, one_smul, zero_smul, zero_add, add_zero, one_mul, mul_one, and_true,
        Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false] <;>
      try exact Generic.exactly_self _ _)

/-- Combine closure instances and indexed exit laws. Named sums leave
equalities for exact outcomes or masses and inequalities for budgets. -/
syntax "rol_converges" : tactic

macro_rules
  | `(tactic| rol_converges) =>
    `(tactic| first
      | exact Generic.SumClosed.converges
      | exact Generic.SumConverges.massEq _ _
      | exact Generic.SumConverges.expectation_le _ _ _ _
      | exact Generic.SumConverges.expectation_eq _ _ _ _
      | exact Generic.SumConverges.approxCouple _ _
      | exact Generic.SumConverges.exactly _ _
      | refine Generic.SumConverges.massEq_of_sums ?_ ?_
      | refine Generic.SumConverges.expectation_le_of_sums ?_ ?_
      | refine Generic.SumConverges.approxCouple_of_sum ?_
      | refine Generic.SumConverges.exactly_of_sums ?_ ?_
      | refine Generic.SumConverges.of_exact ?_
      | refine Generic.SumConverges.and ?_ ?_ <;> rol_converges)

/-- Give active and exit families. Discharge convergence when the closure
rules suffice, leaving the guards, body and any unresolved convergence goal. -/
macro "rol_while " active:term:max exits:term:max : tactic =>
  `(tactic| (refine Generic.Derives.while_fam (φ := $active) (ψ := $exits) ?_ ?_ ?_ ?_)
    <;> try solve | rol_converges)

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
    | apply Generic.Derives.while_support
    | apply Generic.Derives.couple_ite
    | apply Generic.Derives.ite
    | apply Generic.Derives.couple_set_choice
    | apply Generic.Derives.couple_choice
    | apply Generic.Derives.choice
    | apply Generic.Derives.split
    | apply Generic.Derives.scale
    | with_reducible refine Generic.Derives.cases_disj ?_ ?_
    | with_reducible refine Generic.Derives.cases_existsA ?_
    | apply Generic.Derives.seq_couple_assign
    | apply Generic.Derives.seq_assign_atom
    | apply Generic.Derives.seq_assign_atomW
    | apply Generic.Derives.seq_act
    | apply Generic.Derives.couple_assign
    | apply Generic.Derives.assign_atom
    | apply Generic.Derives.assign_atomW
    | apply Generic.Derives.couple_set_assign
    | apply Generic.Derives.couple_set_act
    | exact Generic.Derives.sample_id _
    | apply Generic.Derives.couple_act
    | apply Generic.Derives.sample_left
    | apply Generic.Derives.sample_right
    | apply Generic.Derives.lifted_act
    | apply Generic.Derives.sample_mass
    | apply Generic.Derives.sample_expectation
    | apply Generic.Derives.act_support
    | apply Generic.Derives.act_from_exact
    | apply Generic.Derives.act
    | (apply Generic.Derives.act_left; try refine Generic.exactly_entail_iff.mpr ?_)
    | (apply Generic.Derives.act_right; try refine Generic.exactly_entail_iff.mpr ?_))

/-- Repeat program steps and discharge routine side conditions. Unsolved
goals expose the remaining choices of invariants, witnesses or local facts. -/
macro "rol" : tactic =>
  `(tactic| repeat1' first
    | assumption
    | rol_step
    | solve | rol_converges
    | rol_entail
    | solve | rol_support
    | solve | rol_normalize
    | solve | simp_all
    | solve | simp [Algebra.Weighted.coupled_eq_iff])

/-- Synthesize the kernel in an `Executes` goal by traversing the command.
An opaque command needs a certificate in the local context. -/
syntax "rol_exec" : tactic

macro_rules
  | `(tactic| rol_exec) =>
    `(tactic| first
      | assumption
      | exact Generic.Executes.skip
      | exact Generic.Executes.act
      | apply Generic.Executes.seq <;> rol_exec
      | apply Generic.Executes.choice <;> rol_exec
      | classical
        apply Generic.Executes.ite <;> rol_exec)

/-- Compute the two kernels independently. Exact inputs and coupling
assertions give smaller obligations than the general implication. -/
macro "rol_compute" : tactic =>
  `(tactic| (
    first
      | apply Generic.Executes.from_exact
      | apply Generic.Executes.coupling
      | apply Generic.Executes.atom
      | apply Generic.Executes.derive
    case left => rol_exec
    case right => rol_exec
    try rol_normalize [ite_self, Bool.not_true, Bool.not_false, Algebra.Weighted.coupled_eq_iff]))

/-- Apply one outcome rule. Fixed inputs yield an output assertion. Coupling
and reconstruction yield local obligations, including for changing state types.
Cost contracts produce an outcome judgment and two pointwise budgets. -/
macro "rol_quad" : tactic =>
  `(tactic| focus
    first
      | with_reducible refine Prob.CostQuad.of_pointwise ?_ ?_ ?_
      | refine Generic.quad_guardedInput_iff.mpr ?_
      | refine Generic.quad_pure_iff.mpr ?_
      | refine Generic.quad_exactly_iff.mpr ?_
      | refine (Generic.quadSem_exactly_iff ..).mpr ?_
      | refine quadSem_couple_lift_iff.mpr ?_
      | refine quadSem_coupleL_lift_iff.mpr ?_
      | refine quadSem_atom_iff.mpr ?_
      | with_reducible refine Prob.quad_sample_map ?_
      | with_reducible refine Generic.quad_lifted ?_
      | with_reducible refine Generic.quad_couple ?_
      | with_reducible refine Generic.quad_both ?_ ?_
      | with_reducible refine Generic.quad_split ?_ ?_
    all_goals try rol_normalize [Algebra.Weighted.coupled_eq_iff])

/-- Generate verification conditions, falling back to independent execution
when the structural rules stop. Supply a relation for a synchronized loop
or active and exit families for the general loop rule. -/
syntax "rol_vcg" : tactic
syntax "rol_vcg" " (" &"invariant" " := " term ")" : tactic
syntax "rol_vcg" " (" &"active" " := " term ")" " (" &"exits" " := " term ")" : tactic

macro_rules
  | `(tactic| rol_vcg) => `(tactic| repeat1' first | rol_quad | rol | rol_compute)
  | `(tactic| rol_vcg (invariant := $r)) =>
    `(tactic| (first
      | refine Generic.Derives.couple_while_inv $r ?_ ?_ ?_ ?_
      | refine Generic.Derives.seq ?_
          (Generic.Derives.couple_while_inv $r (fun _ _ h => h) ?_ ?_ ?_)
      | refine Generic.Derives.seq (Generic.Derives.pre (Generic.couple_mono ?_)
          (Generic.Derives.couple_while (R := $r) ?_ ?_)) ?_
      | refine Generic.Derives.seq ?_ (Generic.Derives.seq
          (Generic.Derives.couple_while (R := $r) ?_ ?_) ?_)
      | refine Generic.Derives.seq (Generic.Derives.seq ?_
          (Generic.Derives.couple_while (R := $r) ?_ ?_)) ?_) <;> try rol_vcg)
  | `(tactic| rol_vcg (active := $a) (exits := $e)) =>
    `(tactic| rol_while ($a) ($e) <;> (try intro) <;>
      first | exact fun _ _ h => h.2 | rol_vcg | skip)

/-- Discharge finiteness for closed nonnegative arithmetic in `rol_num`. -/
macro "rol_finite" : tactic => `(tactic| (
  repeat' first
    | apply ENNReal.mul_ne_top
    | apply ENNReal.add_ne_top.mpr; constructor
    | apply ENNReal.inv_ne_top.mpr; norm_num
    | solve | finiteness
    | solve | norm_num))

/-- Check a closed equality or inequality of finite probability expressions.
Prove finiteness before reducing the arithmetic to real numbers. -/
macro "rol_num" : tactic => `(tactic| focus
  first
  | refine (ENNReal.toReal_eq_toReal_iff' ?_ ?_).mp ?_
  | refine (ENNReal.toReal_le_toReal ?_ ?_).mp ?_
  | refine (ENNReal.toReal_lt_toReal ?_ ?_).mp ?_
  | apply ne_of_apply_ne ENNReal.toReal
  all_goals solve
    | rol_finite
    | simp -failIfUnchanged (disch := solve
          | rol_finite
          | rw [ENNReal.div_le_iff (by norm_num) (by norm_num)] <;> norm_num
          | norm_num)
        only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_sub_of_le,
          ENNReal.toReal_inv, ENNReal.toReal_div, ENNReal.toReal_pow] <;> norm_num)

/-- Long spelling of `rol_step`. -/
macro "relol_step" : tactic => `(tactic| rol_step)

/-- Enter proof mode using the structural rules. -/
macro "relol" : tactic => `(tactic| rol)

/-- Long spelling of `rol_vcg`, including its optional loop annotations. -/
macro "relol_vcg" : tactic => `(tactic| rol_vcg)
macro "relol_vcg" " (" &"invariant" " := " r:term ")" : tactic =>
  `(tactic| rol_vcg (invariant := $r))
macro "relol_vcg" " (" &"active" " := " a:term ")" " (" &"exits" " := " e:term ")" : tactic =>
  `(tactic| rol_vcg (active := $a) (exits := $e))

end RelOL
