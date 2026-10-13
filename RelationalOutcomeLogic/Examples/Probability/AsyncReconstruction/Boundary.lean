import RelationalOutcomeLogic.Prob.Semantics.ExpectedTermination
import RelationalOutcomeLogic.Prob.Semantics.RankedObservation

/-!
# Why asynchronous observations need progress and boundedness

Two small counterexamples justify the side conditions of asynchronous
reconstruction. A normalized silent self-loop never reaches its exit. Separately,
an almost-surely terminating phase can preserve an unbounded observer locally
while losing its entire observed mass at the limit. The latter has expected
duration at most two, so finite expected duration alone does not repair the issue.
-/

namespace RelOL.Prob.AsyncReconstruction.Boundary

open scoped ENNReal

noncomputable section

/-- A normalized silent step can preserve a normalized observation forever. -/
theorem stalled_observation_step :
    Weight.bind (Weight.pure ()) (fun _ : Unit => Weight.pure ()) = Weight.pure () :=
  Weight.pure_bind _ _

/-- With no progress condition the full execution loses its observation. -/
theorem stalled_observation_lost :
    Weight.bind (loopSem (fun _ : Unit => True) Weight.pure ())
      (fun _ : Unit => Weight.pure ()) ≠ Weight.pure () := by
  simp only [loopSem_true, Pi.zero_apply, Weight.zero_bind]
  intro h
  have hm := congrArg Weight.mass h
  simp only [Weight.mass_zero, Weight.mass_pure] at hm
  exact zero_ne_one hm

/-- Stop with probability one half; otherwise double the current capital. -/
def doublingStep (n : Nat) : Weight Nat :=
  (2 : ℝ≥0∞)⁻¹ • Weight.pure 0 + (2 : ℝ≥0∞)⁻¹ • Weight.pure (2 * n)

def doublingGuard (n : Nat) : Prop := n ≠ 0

/-- Expected remaining iterations, not the unbounded capital observation. -/
def doublingPotential (n : Nat) : ℝ≥0∞ := if n = 0 then 0 else 2

/-- The observer's total mass is the current capital, hence is unbounded. -/
def capitalObservation (n : Nat) : Weight Unit := (n : ℝ≥0∞) • Weight.pure ()

private theorem half_mul_two : (2 : ℝ≥0∞)⁻¹ * 2 = 1 :=
  ENNReal.inv_mul_cancel (by norm_num) (by simp)

theorem doublingStep_probability (n : Nat) : Weight.IsProbability (doublingStep n) := by
  simp only [Weight.IsProbability, doublingStep, Weight.mass_add, Weight.mass_smul,
    Weight.mass_pure, mul_one]
  exact ENNReal.inv_two_add_inv_two

/-- The local expected-time budget is exactly preserved at every active state. -/
theorem doublingPotential_step (n : Nat) (hn : doublingGuard n) :
    1 + Weight.expectation (doublingStep n) doublingPotential = doublingPotential n := by
  have hn0 : n ≠ 0 := hn
  have hdouble : 2 * n ≠ 0 := Nat.mul_ne_zero (by decide) hn0
  simp [doublingStep, Weight.expectation_add, Weight.expectation_smul,
    doublingPotential, hn0, hdouble, half_mul_two]
  norm_num

/-- The silent phase has finite expected execution cost, including every
unfinished prefix. -/
theorem doublingPhase_cost_le_two (n : Nat) :
    costSem doublingGuard doublingStep (fun _ => 1) (fun _ => 0) n ≤ 2 := by
  have h := costSem_le_of_potential doublingGuard doublingStep _ _ doublingPotential
    (fun t ht => (doublingPotential_step t ht).le) (fun _ _ => zero_le) n
  exact h.trans (by unfold doublingPotential; split <;> simp)

/-- The PR2 potential rule independently proves almost-sure phase termination. -/
theorem doublingPhase_probability (n : Nat) :
    Weight.IsProbability (loopSem doublingGuard doublingStep n) := by
  apply loopSem_probability_of_potential doublingGuard doublingStep doublingStep_probability
    doublingPotential (fun t ht => (doublingPotential_step t ht).le) n
  unfold doublingPotential
  split <;> simp

/-- Capital is locally preserved in expectation, despite its unbounded range. -/
theorem capitalObservation_step (n : Nat) :
    Weight.bind (doublingStep n) capitalObservation = capitalObservation n := by
  simp only [doublingStep, Weight.add_bind, Weight.smul_bind, Weight.pure_bind,
    capitalObservation, Nat.cast_zero, zero_smul, smul_zero, zero_add,
    smul_smul, Nat.cast_mul, Nat.cast_ofNat]
  rw [← mul_assoc, half_mul_two, one_mul]

/-- Every phase exit has zero capital, so the observed terminal law is zero. -/
theorem capitalObservation_at_exit (n : Nat) :
    Weight.bind (loopSem doublingGuard doublingStep n) capitalObservation = 0 := by
  calc
    _ = Weight.bind (loopSem doublingGuard doublingStep n) (fun _ => 0) := by
      apply Weight.bind_congr_on_support
      intro t ht
      have ht0 : t = 0 := by
        by_contra hne
        exact ht (loopSem_apply_eq_zero_of_guard doublingGuard doublingStep n hne)
      simp only [ht0, capitalObservation, Nat.cast_zero, zero_smul]
    _ = 0 := Weight.bind_zero _

/-- Finite expected phase duration and a locally preserved observer do not
suffice for observer preservation. Further control of the observer is required;
normalization is the sufficient condition used by the probabilistic rule. -/
theorem unbounded_observation_lost :
    Weight.bind (loopSem doublingGuard doublingStep 1) capitalObservation ≠
      capitalObservation 1 := by
  rw [capitalObservation_at_exit]
  intro h
  have hm := congrArg Weight.mass h
  simp only [Weight.mass_zero, capitalObservation, Weight.mass_smul,
    Weight.mass_pure, Nat.cast_one, mul_one] at hm
  exact zero_ne_one hm

end

end RelOL.Prob.AsyncReconstruction.Boundary
