import RelationalOutcomeLogic.Prob.Logic.Cost
import Mathlib.Tactic.NormNum

/-!
# Expected-cost composition and termination boundaries

These examples check mass-sensitive sequencing and explain both hypotheses of
the termination rule: normalized body transitions and a positive per-step charge.
-/

namespace RelOL.Prob.OutcomeLoops.CostBoundary

open scoped ENNReal

noncomputable section

/-- A transition that drops every execution spends one unit, yet never exits.
Finite cost alone cannot prove termination for a mass-losing body. -/
theorem discarded_execution :
    costSem (fun _ : Unit => True) (fun _ => 0) (fun _ => 1) (fun _ => 0) () = 1 ∧
      loopSem (fun _ : Unit => True) (fun _ => 0) () = 0 := by
  constructor
  · rw [costSem_pos trivial, Weight.expectation_zero, add_zero]
  · exact congrFun (loopSem_true (fun _ : Unit => (0 : Weight Unit))) ()

/-- Free iterations do not establish a runtime bound: a normalized diverging
loop can have zero cost under that choice of instrumentation. -/
theorem free_divergence :
    costSem (fun _ : Unit => True) Weight.pure (fun _ => 0) (fun _ => 0) () = 0 ∧
      loopSem (fun _ : Unit => True) Weight.pure () = 0 := by
  constructor
  · exact congrFun (costSem_zero_zero _ _) ()
  · exact congrFun (loopSem_true (Weight.pure (α := Unit))) ()

/-- Spend one unit and return with weight one half. The missing mass can model
an unsuccessful operation which does not invoke its continuation. -/
def halfReturn : CostedKernel Unit Unit :=
  ⟨fun _ => (2 : ℝ≥0∞)⁻¹ • Weight.pure (), fun _ => 1⟩

/-- A returning continuation priced at two units. -/
def finish : CostedKernel Unit Unit := ⟨Weight.pure, fun _ => 2⟩

def initial : RAssn Unit Unit := exactly (Weight.pure ()) (Weight.pure ())

def returned : RAssn Unit Unit :=
  exactly ((2 : ℝ≥0∞)⁻¹ • Weight.pure ()) ((2 : ℝ≥0∞)⁻¹ • Weight.pure ())

private theorem half_two : (2 : ℝ≥0∞)⁻¹ * 2 = 1 :=
  ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- The expected budget is two: one now, plus two with weight one half.
`CostQuad.seq` transports the half-mass outcome assertion and intermediate
potential without imposing normalization on the intermediate outcomes. -/
theorem partial_return_seq_contract :
    CostQuad initial (halfReturn.seq finish) (halfReturn.seq finish) returned
      (fun _ => 2) (fun _ => 2) (fun _ => 0) (fun _ => 0) := by
  have hfirst : CostQuad initial halfReturn halfReturn returned
      (fun _ => 2) (fun _ => 2) (fun _ => 2) (fun _ => 2) := by
    apply CostQuad.of_pointwise
    · rintro μ ν ⟨rfl, rfl⟩
      exact ⟨Weight.pure_bind _ _, Weight.pure_bind _ _⟩
    · intro s
      norm_num [CostedKernel.wp, halfReturn, Weight.expectation_smul,
        Weight.expectation_pure, half_two]
    · intro s
      norm_num [CostedKernel.wp, halfReturn, Weight.expectation_smul,
        Weight.expectation_pure, half_two]
  have hlast : CostQuad returned finish finish returned
      (fun _ => 2) (fun _ => 2) (fun _ => 0) (fun _ => 0) := by
    apply CostQuad.of_pointwise
    · intro μ ν h
      simpa only [finish, Weight.bind_pure] using h
    · intro s; simp [CostedKernel.wp, finish]
    · intro s; simp [CostedKernel.wp, finish]
  exact hfirst.seq hlast

/-- The composition's concrete expected cost agrees with that budget. -/
theorem partial_return_seq_cost : (halfReturn.seq finish).cost () = 2 := by
  norm_num [CostedKernel.seq, halfReturn, finish,
    Weight.expectation_smul, Weight.expectation_pure, half_two]

end

end RelOL.Prob.OutcomeLoops.CostBoundary
