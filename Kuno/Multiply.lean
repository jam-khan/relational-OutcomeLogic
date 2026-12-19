import Kuno.Tape
import RelationalOutcomeLogic.Prob.Retry
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

open RelOL RelOL.Prob
open scoped ENNReal

namespace Kuno

noncomputable section

variable {M n : ℕ}

private def ceiling (a n : ℕ) := (a + (n - 1)) / n

private theorem ceiling_le (hn : 0 < n) (a x : ℕ) :
    ceiling a n ≤ x ↔ a ≤ x * n := by
  rw [ceiling, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hn, Nat.succ_mul]
  omega

/-- An accepted output determines an interval of products of width M − M % n. -/
theorem trial_iff (hM : 0 < M) (n k x : ℕ) :
    trial M n x = some k ↔ k * M + M % n ≤ x * n ∧ x * n < (k + 1) * M := by
  have div : x * n / M = k ↔ k * M ≤ x * n ∧ x * n < (k + 1) * M := by
    rw [← Nat.le_div_iff_mul_le hM, ← Nat.div_lt_iff_lt_mul hM]
    omega
  have rem := Nat.div_add_mod (x * n) M
  rw [Nat.mul_comm M] at rem
  simp only [trial, apply_ite (· = some k), reduceCtorEq, Option.some.injEq]
  constructor
  · intro h
    split at h
    · contradiction
    rw [h] at rem
    exact ⟨by omega, (div.mp h).2⟩
  · rintro ⟨lo, hi⟩
    have d := div.mpr ⟨by omega, hi⟩
    rw [d] at rem
    rw [ite_eq_right (by omega : ¬ x * n % M < M % n)]
    exact d

/-- Count actual inputs of the multiply-high trial. No divisibility assumption. -/
theorem fiber_card (hM : 0 < M) (j : Fin n) :
    ((Finset.range M).filter fun x => trial M n x = some j.val).card = M / n := by
  have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
  let L := j.val * M + M % n
  have hi : (j.val + 1) * M = L + M / n * n := by
    rw [Nat.succ_mul, Nat.mul_comm (M / n)]
    unfold L
    rw [Nat.add_assoc, Nat.mod_add_div]
  have ceil_hi : ceiling ((j.val + 1) * M) n = ceiling L n + M / n := by
    rw [hi, ceiling, ceiling, Nat.add_right_comm, Nat.add_mul_div_right _ _ hn]
  have eq : ((Finset.range M).filter fun x => trial M n x = some j.val) =
      Finset.Ico (ceiling L n) (ceiling ((j.val + 1) * M) n) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, trial_iff hM, Finset.mem_Ico,
      ← not_le (a := ceiling ((j.val + 1) * M) n), ceiling_le hn, not_le, L]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    by_contra! hle
    exact h.2.not_ge ((Nat.mul_le_mul_right M j.isLt).trans
      ((Nat.mul_comm n M).le.trans (Nat.mul_le_mul_right n hle)))
  rw [eq, Nat.card_Ico, ceil_hi, Nat.add_sub_cancel_left]

/-- Accepted subdistribution, counted directly on words. -/
def hits (M n : ℕ) : Weight (Fin n) := fun j =>
  (((Finset.range M).filter fun x => trial M n x = some j.val).card : ℝ≥0∞) / M

theorem hits_apply (hM : 0 < M) (j : Fin n) :
    hits M n j = ((M / n : ℕ) : ℝ≥0∞) / M := by rw [hits, fiber_card hM]

theorem mass_hits (hM : 0 < M) (n : ℕ) :
    Weight.mass (hits M n) = ((M - M % n : ℕ) : ℝ≥0∞) / M := by
  have h : M - M % n = n * (M / n) := by have := Nat.mod_add_div M n; omega
  simp only [Weight.mass_eq_tsum, tsum_fintype, hits_apply hM, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h, Nat.cast_mul, div_eq_mul_inv, mul_assoc]

/-- The probability of spending another word is the discarded fraction. -/
theorem retry_rate (hM : 0 < M) (n : ℕ) :
    1 - Weight.mass (hits M n) = ((M % n : ℕ) : ℝ≥0∞) / M := by
  rw [mass_hits hM]
  apply ENNReal.sub_eq_of_eq_add
  · exact ENNReal.div_ne_top (by simp) (by exact_mod_cast hM.ne')
  · rw [← ENNReal.add_div, ← Nat.cast_add, Nat.add_sub_of_le (Nat.mod_le M n),
      ENNReal.div_self (by exact_mod_cast hM.ne') (by simp)]

theorem hitBounds (hn : 0 < n) (le : n ≤ M) :
    0 < Weight.mass (hits M n) ∧ Weight.IsSubprob (hits M n) := by
  have hM := hn.trans_le le
  unfold Weight.IsSubprob
  rw [mass_hits hM]
  constructor
  · exact ENNReal.div_pos (by exact_mod_cast (Nat.sub_pos_of_lt
      ((Nat.mod_lt M hn).trans_le le)).ne') (by simp)
  · rw [ENNReal.div_le_iff (by exact_mod_cast hM.ne') (by simp), one_mul]
    exact_mod_cast Nat.sub_le M (M % n)

theorem normalized (hn : 0 < n) (le : n ≤ M) (j : Fin n) :
    normalize (hits M n) j = (n : ℝ≥0∞)⁻¹ := by
  have hM := hn.trans_le le
  have ⟨pos, sub⟩ := hitBounds hn le
  have fin := ne_top_of_le_ne_top ENNReal.one_ne_top sub
  have eq : Weight.mass (hits M n) = n * hits M n j := by
    simp only [Weight.mass_eq_tsum, tsum_fintype, hits_apply hM, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change (Weight.mass (hits M n))⁻¹ * hits M n j = _
  rw [← ENNReal.div_eq_inv_mul, ← one_div]
  rw [ENNReal.div_eq_div_iff (by exact_mod_cast hn.ne') (by simp) pos.ne' fin, mul_one, eq]

/-- The probability and work of unlimited independent refill in pRelOL. -/
theorem retry_exact (hn : 0 < n) (le : n ≤ M) :
    let w := hits M n
    Weight.IsProbability (Retry.run (Retry.refill w) ()) ∧
    (∀ j, Retry.run (Retry.refill w) () j = (n : ℝ≥0∞)⁻¹) ∧
    Retry.work (Retry.refill w) () = (M : ℝ≥0∞) / ↑(M - M % n) := by
  have hM := hn.trans_le le
  have ⟨pos, sub⟩ := hitBounds hn le
  obtain ⟨law, prob, cost⟩ := Retry.refill_exact pos sub
  refine ⟨prob, ?_, ?_⟩
  · intro j
    rw [law, normalized hn le]
  · rw [cost, mass_hits hM, ENNReal.inv_div (Or.inl (by simp)) (Or.inl (by exact_mod_cast hM.ne'))]

end
end Kuno
