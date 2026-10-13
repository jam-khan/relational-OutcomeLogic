import RelationalOutcomeLogic.Prob.Coupling.Assertions
import RelationalOutcomeLogic.Algebra.ENNReal.Expectation

/-!
# Convergence of assertions over fresh termination layers

`SumConverges ψ Q` makes the limit obligation of an outcome-family loop rule
explicit: each iteration contributes a fresh terminated piece satisfying `ψ n`,
and the sum of all those pieces satisfies `Q`. These are sums of fresh pieces,
not sums of cumulative loop approximants. No termination or finite-mass
assumption is implicit, and an arbitrary assertion need not pass to the limit.

The closure lemmas below establish this obligation for prescribed outcomes,
mass and expectation budgets, fixed reconstruction kernels, and exact couplings.
Conjunction combines these guarantees on the same pair of outcomes.
-/

namespace RelOL.Prob

open scoped ENNReal

variable {α β : Type*}

noncomputable section

/-- Every sequence of fresh terminal layers satisfying `ψ` sums to an outcome
pair satisfying `Q`. Extended nonnegative sums may have infinite mass. -/
def SumConverges (ψ : ℕ → RAssn α β) (Q : RAssn α β) : Prop :=
  ∀ (e : ℕ → Weight α) (e' : ℕ → Weight β),
    (∀ n, ψ n (e n) (e' n)) → Q (fun a => ∑' n, e n a) (fun b => ∑' n, e' n b)

namespace SumConverges

/-- Strengthen the layer assertions and weaken the final postcondition. -/
theorem consequence {ψ ψ' : ℕ → RAssn α β} {Q Q' : RAssn α β}
    (h : SumConverges ψ Q) (hψ : ∀ n, entail (ψ' n) (ψ n))
    (hQ : entail Q Q') : SumConverges ψ' Q' :=
  fun e e' he => hQ _ _ (h e e' (fun n => hψ n _ _ (he n)))

theorem strengthen {ψ ψ' : ℕ → RAssn α β} {Q : RAssn α β}
    (h : SumConverges ψ Q) (hψ : ∀ n, entail (ψ' n) (ψ n)) :
    SumConverges ψ' Q :=
  h.consequence hψ (entail_refl _)

theorem weaken {ψ : ℕ → RAssn α β} {Q Q' : RAssn α β}
    (h : SumConverges ψ Q) (hQ : entail Q Q') : SumConverges ψ Q' :=
  h.consequence (fun _ => entail_refl _) hQ

/-- Both conclusions refer to the same accumulated outcomes. -/
theorem and {ψ χ : ℕ → RAssn α β} {Q R : RAssn α β}
    (hQ : SumConverges ψ Q) (hR : SumConverges χ R) :
    SumConverges (fun n μ ν => ψ n μ ν ∧ χ n μ ν)
      (fun μ ν => Q μ ν ∧ R μ ν) :=
  fun e e' he => ⟨hQ e e' (fun n => (he n).1), hR e e' (fun n => (he n).2)⟩

/-- Exact layer weights give an exact specification of the two sums. -/
theorem exactly (μ : ℕ → Weight α) (ν : ℕ → Weight β) :
    SumConverges (fun n => Prob.exactly (μ n) (ν n))
      (Prob.exactly (fun a => ∑' n, μ n a) (fun b => ∑' n, ν n b)) := by
  intro e e' he
  constructor
  · funext a
    exact tsum_congr fun n => congrFun (he n).1 a
  · funext b
    exact tsum_congr fun n => congrFun (he n).2 b

/-- Prescribed layer masses add without any normalization assumption. -/
theorem massEq (p q : ℕ → ℝ≥0∞) :
    SumConverges (fun n => Prob.massEq (p n) (q n) : ℕ → RAssn α β)
      (Prob.massEq (∑' n, p n) (∑' n, q n)) := by
  intro e e' he
  constructor
  · change (∑' a, ∑' n, e n a) = ∑' n, p n
    rw [ENNReal.tsum_comm]
    exact tsum_congr fun n => (he n).1
  · change (∑' b, ∑' n, e' n b) = ∑' n, q n
    rw [ENNReal.tsum_comm]
    exact tsum_congr fun n => (he n).2

private theorem expectation_sum (e : ℕ → Weight α) (f : α → ℝ≥0∞) :
    Weight.expectation (fun a => ∑' n, e n a) f =
      ∑' n, Weight.expectation (e n) f := by
  simp only [Weight.expectation, ← ENNReal.tsum_mul_right]
  exact ENNReal.tsum_comm

/-- Nonnegative expectation budgets compose over fresh terminal layers.
This accounts for costs recorded in terminating outcomes, not work performed
by diverging executions. -/
theorem expectation_le (f : α → ℝ≥0∞) (g : β → ℝ≥0∞)
    (p q : ℕ → ℝ≥0∞) :
    SumConverges
      (fun n μ ν => Weight.expectation μ f ≤ p n ∧ Weight.expectation ν g ≤ q n)
      (fun μ ν => Weight.expectation μ f ≤ ∑' n, p n ∧
        Weight.expectation ν g ≤ ∑' n, q n) := by
  intro e e' he
  simp only [expectation_sum]
  exact ⟨ENNReal.tsum_le_tsum (fun n => (he n).1),
    ENNReal.tsum_le_tsum (fun n => (he n).2)⟩

/-- Exact layer expectations yield exact expectations of accumulated outcomes. -/
theorem expectation_eq (f : α → ℝ≥0∞) (g : β → ℝ≥0∞)
    (p q : ℕ → ℝ≥0∞) :
    SumConverges
      (fun n μ ν => Weight.expectation μ f = p n ∧ Weight.expectation ν g = q n)
      (fun μ ν => Weight.expectation μ f = ∑' n, p n ∧
        Weight.expectation ν g = ∑' n, q n) := by
  intro e e' he
  simp only [expectation_sum]
  exact ⟨tsum_congr (fun n => (he n).1), tsum_congr (fun n => (he n).2)⟩

/-- A fixed reconstruction kernel remains valid when fresh layers accumulate.
The predicate is definitionally `Generic.lifted B` in the probability model. -/
theorem reconstruction (B : α → Weight β) :
    SumConverges (fun _ μ ν => ν = Weight.bind μ B)
      (fun μ ν => ν = Weight.bind μ B) := by
  intro e e' he
  funext b
  simp only [Weight.bind, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun n => congrFun (he n) b

/-- Separately chosen joint witnesses for the layers sum to an exact coupling. -/
theorem couple (R : α → β → Prop) :
    SumConverges (fun _ => Prob.couple R) (Prob.couple R) := by
  classical
  intro e e' he
  choose J hJ using he
  refine ⟨fun p => ∑' n, J n p, ?_⟩
  constructor
  · funext a
    change (∑' b, ∑' n, J n (a, b)) = ∑' n, e n a
    rw [ENNReal.tsum_comm]
    exact tsum_congr fun n => congrFun (hJ n).margL_eq a
  · funext b
    change (∑' a, ∑' n, J n (a, b)) = ∑' n, e' n b
    rw [ENNReal.tsum_comm]
    exact tsum_congr fun n => congrFun (hJ n).margR_eq b
  · intro a b hab
    by_contra hR
    exact hab (ENNReal.tsum_eq_zero.mpr fun n =>
      (hJ n).apply_eq_zero_of_not_rel hR)

end SumConverges

end
end RelOL.Prob
