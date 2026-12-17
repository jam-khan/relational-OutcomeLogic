import RelationalOutcomeLogic.Examples.Probability.RolloutFiltering

/-!
# Importance correction after rollout filtering

The target is p, the actual rollout law is q. A score changes raw weight,
so the corrected outcome can have mass less than one. Taking c = ∞ removes
the upper clip. No normalization is hidden in the score.
-/

namespace RelOL.Prob.ImportanceCorrection

open scoped ENNReal
open Generic (Derives)
noncomputable section
variable {α : Type} (p q : Weight α) (c : ℝ≥0∞)

/-- Importance score with a one-sided cap. A zero-weight rollout never occurs. -/
def score (x : α) : Weight α := min (p x / q x) c • Weight.pure x

def corrected := Weight.bind q (score p q c)

def missing : Weight α := fun x => p x - min (p x) (q x * c)

/-- Exact covered weight, including the case of a target-only outcome. -/
theorem covered (hq : Weight.IsProbability q) (x : α) :
    corrected p q c x = min (p x) (q x * c) := by
  classical
  rw [corrected, Weight.bind_apply, tsum_eq_single x]
  · simp only [score, Pi.smul_apply, smul_eq_mul, Weight.pure_apply, if_true, mul_one]
    by_cases z : q x = 0
    · simp [z]
    have fin : q x ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top
      ((ENNReal.le_tsum (f := q) x).trans_eq hq)
    have mono : Monotone (fun a : ℝ≥0∞ => q x * a) :=
      fun _ _ h => mul_le_mul_right h _
    exact (mono.map_min (a := p x / q x) (b := c)).trans
      (congrArg (fun y => min y (q x * c)) (ENNReal.mul_div_cancel z fin))
  · intro y hy
    simp [score, Weight.pure, Ne.symm hy]

theorem split (hq : Weight.IsProbability q) :
    corrected p q c + missing p q c = p := by
  funext x
  rw [Pi.add_apply, covered p q c hq]
  exact add_tsub_cancel_of_le (min_le_left _ _)

/-- The left program scores a rollout. On the right, the target decomposes
into exactly matched mass and a precise one-sided residual. -/
theorem score_derivation (hq : Weight.IsProbability q) :
    Derives (exactly q p) (.act (score p q c)) .skip
      (oplus (couple Eq) (exactly 0 (missing p q c))) := by
  rol_step
  rintro x y ⟨hx, hy⟩
  rw [hx, hy]
  exact ⟨corrected p q c, 0, corrected p q c, missing p q c, (add_zero _).symm,
    (split p q c hq).symm, Coupled.refl _, exactly_self _ _⟩

/-- Exact bias identity for any nonnegative observable, including indicators. -/
theorem payoff (hq : Weight.IsProbability q) (f : α → ℝ≥0∞) :
    Weight.expectation q (fun x => min (p x / q x) c * f x) +
      Weight.expectation (missing p q c) f = Weight.expectation p f := by
  have e := congrArg (fun μ => Weight.expectation μ f) (split p q c hq)
  simpa only [Weight.expectation_add, corrected, Weight.expectation_bind, score,
    Weight.expectation_smul, Weight.expectation_pure] using e

/-- A finite clip is unbiased for every event exactly when it covers every ratio. -/
theorem exact_iff (hq : Weight.IsProbability q) :
    Coupled Eq (corrected p q c) p ↔ ∀ x, p x ≤ q x * c := by
  rw [coupled_eq_iff, funext_iff]
  simp only [covered p q c hq, min_eq_left_iff]

/-- Unclipped weighting works precisely under absolute continuity. -/
theorem unclipped_iff (hq : Weight.IsProbability q) :
    Coupled Eq (corrected p q ∞) p ↔ ∀ x, q x = 0 → p x = 0 := by
  rw [exact_iff p q ∞ hq]
  constructor
  · intro h x hx
    simpa [hx] using h x
  · intro h x
    by_cases z : q x = 0
    · simp [z, h x z]
    · rw [ENNReal.mul_top z]
      exact le_top

/-- At cap one the discarded mass is exactly the best possible mismatch
budget for the two original probability laws. -/
theorem clipping_gap (hp : Weight.IsProbability p) (hq : Weight.IsProbability q) (δ : ℝ≥0∞) :
    approxCouple δ Eq p q ↔ Weight.mass (missing p q 1) ≤ δ := by
  have lost : missing p q 1 = excess p q := by
    funext x
    simp only [missing, mul_one, tsub_min, excess]
  rw [lost, approxCouple_eq_iff hp hq]

/-- Missing support cannot be fixed by increasing the cap. -/
theorem absent_token (cap : ℝ≥0∞) :
    ¬ Coupled Eq (corrected RolloutFiltering.fair (Weight.pure false) cap)
      RolloutFiltering.fair := by
  intro h
  have e := (exact_iff _ _ _ (Weight.isProbability_pure false)).mp h true
  simp [Weight.pure, RolloutFiltering.fair] at e

open RolloutFiltering

/-- The fast-completion rollout can be corrected back to launch order.
The largest necessary ratio is 3/2, attained on prompt A in either order. -/
theorem rollout_repair (cap : ℝ≥0∞) :
    Coupled Eq (corrected (trained false) (trained true) cap) (trained false) ↔
      3/2 ≤ cap := by
  rw [exact_iff _ _ _ (trained_law true).2.1]
  have ratio : (1/4 : ℝ≥0∞) = 1/6 * (3/2) := by rol_num
  constructor
  · intro h
    have e := h (true, true)
    simp only [trained_apply, Bool.false_eq_true, if_false, if_true, ratio] at e
    exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp e
  · rintro h ⟨b,o⟩
    rw [trained_apply, trained_apply]
    simp only [Bool.false_eq_true, if_false, if_true, ratio]
    have lo : (1/6 : ℝ≥0∞) ≤ 1/3 := by rol_num
    apply mul_le_mul' _ h
    cases b
    · exact lo
    · exact le_rfl

/-- Clipping at one drops a sixth of the target mass after the actual loops. -/
theorem lost_sixth :
    Weight.mass (missing (trained false) (trained true) 1) = 1/6 ∧
    Weight.mass (corrected (trained false) (trained true) 1) = 5/6 := by
  have low : (1/6 : ℝ≥0∞) ≤ 1/4 := by rol_num
  have high : (1/4 : ℝ≥0∞) ≤ 1/3 := by rol_num
  have kept : Weight.mass (corrected (trained false) (trained true) 1) = 5/6 := by
    simp only [Weight.mass_eq_tsum, ENNReal.tsum_prod', tsum_bool,
      covered _ _ _ (trained_law true).2.1, trained_apply, Bool.false_eq_true, if_false,
      if_true, mul_one, min_eq_left high, min_eq_right low]
    rol_num
  refine ⟨?_, kept⟩
  have total := congrArg Weight.mass (split (trained false) _ 1 (trained_law true).2.1)
  rw [Weight.mass_add, kept, (trained_law false).2.1] at total
  apply (ENNReal.add_right_inj (show (5/6 : ℝ≥0∞) ≠ ∞ by finiteness)).mp
  rw [total]
  rol_num

/-- The scheduling bias attains the mismatch bound on the prompt event.
The order-only test in `scheduling_bias` misses this entire gap. -/
theorem rollout_error (δ : ℝ≥0∞) :
    approxCouple δ Eq (trained false) (trained true) ↔ 1/6 ≤ δ := by
  rw [clipping_gap _ _ (trained_law false).2.1 (trained_law true).2.1, lost_sixth.1]

/-! ## Composition with the two rollout loops -/

/-- Attempts are charged at collection time. The score is a change of weight. -/
def scoredRace (cap : ℝ≥0∞) : CostedKernel Unit (Bool × Bool) :=
  (priced (kept true)).seq ⟨score (trained false) (trained true) cap, fun _ => 0⟩

/-- Compose a pair of refill loops with the score derivation. The exact
residual remains available to the client for every choice of cap. -/
theorem scored_contract (cap : ℝ≥0∞) :
    CostQuad (exactly (Weight.pure ()) (Weight.pure ()))
      (scoredRace cap) ((priced (kept false)).seq .skip)
      (oplus (couple Eq) (exactly 0 (missing (trained false) (trained true) cap)))
      (fun _ => 8/3) (fun _ => 2) (fun _ => 0) (fun _ => 0) := by
  have before := refill_contract (kept_valid true).1 (kept_valid true).2
    (kept_valid false).1 (kept_valid false).2
  rw [← (trained_law true).1, ← (trained_law false).1,
    ← (trained_law true).2.2, ← (trained_law false).2.2,
    work_and_cap.2.1, work_and_cap.1] at before
  unfold scoredRace
  apply before.seq
  apply CostQuad.of_derivation
    (score_derivation (trained false) (trained true) cap (trained_law true).2.1)
  all_goals intro _; simp only [Weight.expectation_const, mul_zero, add_zero, le_refl]

/-- End-to-end criterion. Equality of scored output weights with the launch
policy, including both attempt budgets, holds exactly at caps of 3/2 or higher. -/
theorem corrected_training_iff (cap : ℝ≥0∞) :
    CostQuad (exactly (Weight.pure ()) (Weight.pure ()))
      (scoredRace cap) ((priced (kept false)).seq .skip) (couple Eq)
      (fun _ => 8/3) (fun _ => 2) (fun _ => 0) (fun _ => 0) ↔ 3/2 ≤ cap := by
  constructor
  · intro h
    have result := (h.at_pure (a := ()) (b := ()) (exactly_self _ _)).1
    apply (rollout_repair cap).mp
    simp only [CostedKernel.seq, CostedKernel.skip, Weight.bind_pure] at result
    exact result
  · intro enough
    have dom := (exact_iff _ _ _ (trained_law true).2.1).mp
      ((rollout_repair cap).mpr enough)
    have zero : missing (trained false) (trained true) cap = 0 := by
      funext x
      exact (tsub_min.trans (tsub_eq_zero_of_le (dom x)))
    apply (scored_contract cap).post
    rw [zero]
    apply entail_trans _ oplus_couple_same
    exact oplus_mono (entail_refl _) (Generic.exactly_entail_iff.mpr (Coupled.refl _))

end
end RelOL.Prob.ImportanceCorrection
