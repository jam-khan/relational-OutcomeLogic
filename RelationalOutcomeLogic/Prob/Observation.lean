import RelationalOutcomeLogic.Prob.Conditioning
import RelationalOutcomeLogic.Prob.Sampling

/-!
# Coupling by public observations

Sample the left outcome, then draw the right outcome conditionally on the
same visible label. Only labels with positive weight need a conditional law.
-/

open scoped ENNReal
namespace RelOL.Prob
noncomputable section
universe u

variable {α β γ : Type u} {μ : Weight α} {ν : Weight β}

/-- Condition on a reachable finite-mass label. The resulting distribution
has unit mass and every outcome in its support reports that label. -/
theorem fiberLaw_spec (f : α → γ) (fin : Weight.mass μ ≠ ∞)
    {y : γ} (hy : y ∈ Weight.support (pushforward f μ)) :
    Weight.IsProbability (fiberLaw μ f y) ∧
    ∀ x ∈ Weight.support (fiberLaw μ f y), f x = y := by
  rw [Weight.mem_support_iff, pushforward_apply] at hy
  refine ⟨normalize_probability (pos_of_ne_zero hy)
    (ne_top_of_le_ne_top fin (Weight.mass_mono (restrict_le μ _))), ?_⟩
  intro x hx
  by_contra h
  exact hx (by simp [fiberLaw, normalize, h])

/-- Equality of visible subdistributions is equivalent to the existence of
a joint law matching the observations, even on infinite state spaces. -/
theorem coupled_observe_iff (f : α → γ) (g : β → γ) (fin : Weight.mass ν ≠ ∞) :
    Coupled (fun x y => f x = g y) μ ν ↔ pushforward f μ = pushforward g ν := by
  refine ⟨fun h => coupled_eq_iff.mp (h.pushforward f g fun _ _ e => e), fun eq => ?_⟩
  have recover : Weight.bind μ (fun x => fiberLaw ν g (f x)) = ν := by
    rw [← bind_pushforward f μ (fiberLaw ν g), eq, bind_fiberLaw g fin]
  have joint := (coupled_identity μ).bind Weight.pure (fun x => fiberLaw ν g (f x))
    (S := fun x y => f x = g y) (by
      rintro x _ ⟨rfl, hx⟩
      have hy : f x ∈ Weight.support (pushforward g ν) := by
        rw [← eq, pushforward, Weight.mem_support_bind_iff]
        exact ⟨x, hx, by simp⟩
      obtain ⟨one, support⟩ := fiberLaw_spec g fin hy
      exact Coupled.pure_left_iff.mpr ⟨one, fun y h => (support y h).symm⟩)
  rwa [Weight.bind_pure, recover] at joint

/-- Couple two buffers by independent copies of a one-draw coupling. -/
theorem coupled_iid {R : α → β → Prop} (pair : Coupled R μ ν) (k : ℕ) :
    Coupled (List.Forall₂ R) (iid μ k) (iid ν k) := by
  induction k with
  | zero => exact Coupled.pure .nil
  | succ k ih =>
    rw [iid, iid]
    exact pair.bind _ _ fun x y h =>
      ih.pushforward (x :: ·) (y :: ·) fun _ _ tail => .cons h tail

end
end RelOL.Prob
