import RelationalOutcomeLogic.Prob.Approximate

/-!
# Conditioning, disintegration and an exact mismatch budget

A branch of mass zero is represented by the zero weight. It never needs an
arbitrary default sample. All uses of normalization as a probability law
require positive finite mass.
-/

open scoped ENNReal

namespace RelOL.Prob
noncomputable section
universe u
variable {α β : Type u} {μ : Weight α}

/-- Discarding outcomes never increases their weight. -/
theorem restrict_le (w : Weight α) (A : α → Prop) : Weight.restrict w A ≤ w := by
  intro x
  by_cases h : A x <;> simp [Weight.restrict, h]

/-- Normalize a raw weight by its total mass. -/
def normalize (μ : Weight α) : Weight α := (Weight.mass μ)⁻¹ • μ

/-- A positive finite branch normalizes to a probability distribution. -/
theorem normalize_probability (pos : 0 < Weight.mass μ) (fin : Weight.mass μ ≠ ∞) :
    Weight.IsProbability (normalize μ) := by
  rw [Weight.IsProbability, normalize, Weight.mass_smul, ENNReal.inv_mul_cancel pos.ne' fin]

/-- Reattaching the branch weight recovers even a zero branch. -/
theorem mass_smul_normalize (fin : Weight.mass μ ≠ ∞) :
    Weight.mass μ • normalize μ = μ := by
  by_cases h : Weight.mass μ = 0
  · rw [h, zero_smul, (Weight.mass_eq_zero_iff μ).mp h]
  · rw [normalize, smul_smul, ENNReal.mul_inv_cancel h fin, one_smul]

/-- The conditional law for one value of a deterministic observation. -/
def fiberLaw (μ : Weight α) (f : α → β) (b : β) : Weight α :=
  normalize (Weight.restrict μ fun a => f a = b)

/-- The weight of a reported label is exactly the mass of its fiber. -/
theorem pushforward_apply (μ : Weight α) (f : α → β) (b : β) :
    pushforward f μ b = Weight.mass (Weight.restrict μ fun a => f a = b) := by
  classical
  rw [pushforward, Weight.bind_apply, Weight.mass_eq_tsum]
  apply tsum_congr
  intro a
  by_cases e : f a = b
  · simp [Weight.pure, Weight.restrict, e]
  · simp [Weight.pure, Weight.restrict, e, Ne.symm e]

/-- First sample a label, then draw within its fiber. Zero-mass labels
contribute zero. The label and sample spaces need not be finite. -/
theorem bind_fiberLaw (f : α → β) (fin : Weight.mass μ ≠ ∞) :
    Weight.bind (pushforward f μ) (fiberLaw μ f) = μ := by
  classical
  have piece (b : β) :
      pushforward f μ b • fiberLaw μ f b = Weight.restrict μ (fun a => f a = b) := by
    rw [pushforward_apply, fiberLaw]
    apply mass_smul_normalize
    exact ne_top_of_le_ne_top fin (Weight.mass_mono (restrict_le μ _))
  funext a
  rw [Weight.bind_apply, tsum_eq_single (f a)]
  · exact (congrFun (piece (f a)) a).trans (Weight.restrict_apply_pos rfl)
  · intro b hb
    exact (congrFun (piece b) a).trans (Weight.restrict_apply_neg (Ne.symm hb))

/-- One-sided excess mass. For probability laws this is total variation distance. -/
def excess (μ ν : Weight α) : Weight α := fun x => μ x - ν x

/-- A law splits into its overlap with a second law and the one-sided excess. -/
theorem common_add_excess (μ ν : Weight α) :
    (fun x => min (μ x) (ν x)) + excess μ ν = μ := by
  funext x
  change min (μ x) (ν x) + (μ x - ν x) = μ x
  rw [← tsub_min, add_tsub_cancel_of_le (min_le_left _ _)]

/-- Equal finite mass suffices to pair two residuals, at the cost of
their entire mass. A zero residual needs no default distribution. -/
private theorem pair_residuals {ν : Weight α} (same : Weight.mass μ = Weight.mass ν)
    (fin : Weight.mass ν ≠ ∞) : approxCouple (Weight.mass μ) Eq μ ν := by
  by_cases z : Weight.mass ν = 0
  · have left := (Weight.mass_eq_zero_iff μ).mp (same.trans z)
    have right := (Weight.mass_eq_zero_iff ν).mp z
    rw [left, right, Weight.mass_zero, approxCouple_zero_iff]
    exact Coupled.refl _
  have paired : Coupled (fun _ _ => True) μ ν := by
    have h := (Coupled.refl μ).bind Weight.pure (fun _ => normalize ν)
      (S := fun _ _ => True) (fun _ _ _ =>
        Coupled.pure_left_iff.mpr ⟨normalize_probability (pos_of_ne_zero z) fin,
          fun _ _ => trivial⟩)
    rwa [Weight.bind_pure, Weight.bind_const, same, mass_smul_normalize fin] at h
  have h := approxCouple_of_bad (S := Eq) paired (fun _ => True)
    (fun _ _ _ no => (no trivial).elim)
  simpa only [Weight.eventProb, ite_true, Weight.expectation_const, mul_one] using h

/-- The minimum mismatch probability of an equality coupling is the mass
of the pointwise positive difference. The event where the first law is
larger proves necessity. Pairing the common mass identically and the two
residuals independently proves sufficiency. No finite-support premise. -/
theorem approxCouple_eq_iff {ν : Weight α} (left : Weight.IsProbability μ)
    (right : Weight.IsProbability ν) (δ : ℝ≥0∞) :
    approxCouple δ Eq μ ν ↔ Weight.mass (excess μ ν) ≤ δ := by
  classical
  constructor
  · intro h
    let A := fun x => ν x < μ x
    have split : Weight.restrict μ A = excess μ ν + Weight.restrict ν A := by
      funext x
      by_cases hx : ν x < μ x
      · simp [A, Weight.restrict, hx, excess, tsub_add_cancel_of_le hx.le]
      · simp [A, Weight.restrict, hx, excess, tsub_eq_zero_of_le (le_of_not_gt hx)]
    have fin : Weight.mass (Weight.restrict ν A) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top ((Weight.mass_mono (restrict_le ν A)).trans_eq right)
    have gap := h.eventGap_le (A := A) (B := A) (fun _ _ e => by rw [e])
    have sep : Weight.eventProb μ A - Weight.eventProb ν A = Weight.mass (excess μ ν) := by
      rw [Weight.eventProb_eq_mass_restrict, Weight.eventProb_eq_mass_restrict]
      exact ENNReal.sub_eq_of_eq_add fin (by rw [split, Weight.mass_add])
    exact sep.ge.trans ((le_max_left _ _).trans gap)
  · intro budget
    let common : Weight α := fun x => min (μ x) (ν x)
    have l : common + excess μ ν = μ := common_add_excess μ ν
    have r : common + excess ν μ = ν := by
      simpa only [common, min_comm (ν _) (μ _)] using common_add_excess ν μ
    have ml := congrArg Weight.mass l
    have mr := congrArg Weight.mass r
    rw [Weight.mass_add, left] at ml
    rw [Weight.mass_add, right] at mr
    have fin : Weight.mass common ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans_eq ml)
    have same := (ENNReal.add_right_inj fin).mp (ml.trans mr.symm)
    have rest := pair_residuals same
      (ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans_eq mr))
    have good : approxCouple 0 Eq common common := approxCouple_zero_iff.mpr (Coupled.refl _)
    have joint := good.add rest
    rw [l, r, zero_add] at joint
    exact joint.mono budget (fun _ _ e => e)

/-- Conditioning on a positive event costs exactly the mass discarded.
Every retained point only gains weight during renormalization. -/
theorem approxCouple_condition_iff (A : α → Prop) (prob : Weight.IsProbability μ)
    (pos : 0 < Weight.eventProb μ A) (δ : ℝ≥0∞) :
    approxCouple δ Eq μ (normalize (Weight.restrict μ A)) ↔
      Weight.eventProb μ (fun a => ¬ A a) ≤ δ := by
  rw [Weight.eventProb_eq_mass_restrict] at pos
  have sub := (Weight.mass_mono (restrict_le μ A)).trans_eq prob
  have fin := ne_top_of_le_ne_top ENNReal.one_ne_top sub
  have lost : excess μ (normalize (Weight.restrict μ A)) = Weight.restrict μ (fun a => ¬ A a) := by
    funext x
    by_cases hx : A x
    · have gain : μ x ≤ (Weight.mass (Weight.restrict μ A))⁻¹ * μ x :=
        (one_mul (μ x)).symm.le.trans (mul_le_mul_left (ENNReal.one_le_inv.mpr sub) _)
      simp [excess, normalize, hx, tsub_eq_zero_of_le gain]
    · simp [excess, normalize, hx]
  rw [approxCouple_eq_iff prob (normalize_probability pos fin), lost,
    Weight.eventProb_eq_mass_restrict]

end
end RelOL.Prob
