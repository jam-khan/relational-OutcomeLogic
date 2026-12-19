import Kuno.Multiply
import RelationalOutcomeLogic.Prob.Sampling

open RelOL RelOL.Prob
open scoped ENNReal

namespace Kuno

noncomputable section

variable {M n : ℕ}

/-- The uniform word law, with positive radix required for normalization. -/
def uniform (M : ℕ) : Weight (Fin M) := fun _ => (M : ℝ≥0∞)⁻¹

theorem uniform_prob (hM : 0 < M) : Weight.IsProbability (uniform M) := by
  simp only [Weight.IsProbability, Weight.mass_eq_tsum, tsum_fintype, uniform,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast hM.ne') (by simp)

def first (M n : ℕ) : Weight (Option ℕ) :=
  pushforward (fun x : Fin M => trial M n x.val) (uniform M)

theorem first_some (j : Fin n) : first M n (some j.val) = hits M n j := by
  rw [first, pushforward_apply, Weight.mass_eq_tsum, tsum_fintype]
  simp only [Weight.restrict, uniform, hits]
  rw [div_eq_mul_inv, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter,
    ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> rfl

def report (n : ℕ) (j : Fin n) : Option ℕ := some j.val

theorem first_split (hM : 0 < M) (hn : 0 < n) :
    first M n = (1 - Weight.mass (hits M n)) • Weight.pure none +
      pushforward (report n) (hits M n) := by
  have split : first M n = first M n none • Weight.pure none +
      pushforward (report n) (hits M n) := by
    funext y
    cases y with
    | none => simp [pushforward, Weight.pure_apply, report]
    | some k =>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Weight.pure_apply, reduceCtorEq,
        ite_false, mul_zero, zero_add, pushforward, Weight.bind_apply]
      by_cases hk : k < n
      · let j : Fin n := ⟨k, hk⟩
        rw [tsum_eq_single j]
        · simpa [report, j] using (first_some (M := M) j)
        · intro i ne
          have h : k ≠ i.val := fun e => ne (Fin.ext e.symm)
          simp [report, h]
      · have bad (x : Fin M) : some k ≠ trial M n x.val := by
          unfold trial
          split
          · simp
          · exact fun h => hk ((Option.some.inj h).symm ▸ high_lt x.isLt hn)
        have diff (i : Fin n) : k ≠ i.val := by omega
        simp [first, pushforward, Weight.pure_apply, bad, report, diff]
  have total : Weight.mass (first M n) = 1 := by
    rw [first, mass_pushforward]
    exact uniform_prob hM
  rw [split, Weight.mass_add, Weight.mass_smul, Weight.mass_pure, mul_one,
    mass_pushforward] at total
  have fin := ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans_eq total)
  rw [ENNReal.sub_eq_of_eq_add fin total.symm]
  exact split

/-- Finite experiment on actual lists of independent words. -/
def tapeLaw (M n i k : ℕ) : Weight (Option ℕ) :=
  pushforward (fun xs => (scan n i xs).1) (iid (uniform M) k)

theorem tape_step (hM : 0 < M) (hn : 0 < n) (i k : ℕ) :
    tapeLaw M n i (k + 1) = (1 - Weight.mass (hits M n)) • tapeLaw M n (i + 1) k +
      pushforward (report n) (hits M n) := by
  let next : Option ℕ → Weight (Option ℕ)
    | none => tapeLaw M n (i+1) k
    | some y => Weight.pure (some y)
  have step : tapeLaw M n i (k+1) = Weight.bind (first M n) next := by
    rw [tapeLaw, iid, pushforward_bind, first, bind_pushforward]
    congr 1
    funext x
    rw [pushforward_pushforward]
    cases h : trial M n x.val with
    | none => simp only [scan, h]; rfl
    | some y =>
      simp only [scan, h]
      exact Weight.bind_const_of_isProbability _ (iid_probability (uniform_prob hM) _) _
  rw [step, first_split hM hn, Weight.add_bind, Weight.smul_bind, Weight.pure_bind,
    bind_pushforward]
  rfl

theorem tape_exhaustion (hM : 0 < M) (hn : 0 < n) (i k : ℕ) :
    tapeLaw M n i k none = (1 - Weight.mass (hits M n)) ^ k := by
  induction k generalizing i with
  | zero => simp [tapeLaw, iid, pushforward_pure, scan]
  | succ k ih =>
    rw [tape_step hM hn, pow_succ']
    simp [ih, pushforward, report]

/-- Every in-range output has the same mass for every buffer size.
This also covers the empty buffer, with an empty sum. -/
theorem tape_success (hM : 0 < M) (j : Fin n) (i k : ℕ) :
    tapeLaw M n i k (some j.val) =
      (∑ l ∈ Finset.range k, (1 - Weight.mass (hits M n)) ^ l) * (((M / n : ℕ) : ℝ≥0∞) / M) := by
  have hn := Nat.zero_lt_of_lt j.isLt
  have point : pushforward (report n) (hits M n) (some j.val) = hits M n j := by
    rw [pushforward, Weight.bind_apply, tsum_eq_single j]
    · simp [report]
    · intro a ha
      have ne : j.val ≠ a.val := fun h => ha (Fin.ext h.symm)
      simp [report, ne]
  induction k generalizing i with
  | zero => simp [tapeLaw, iid, pushforward_pure, scan]
  | succ k ih =>
    rw [tape_step hM hn, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ih, point, hits_apply hM,
      Finset.sum_range_succ', pow_zero]
    simp_rw [pow_succ', ← Finset.mul_sum]
    rw [add_mul, one_mul, mul_assoc]

/-- The probability of the ABI exhaustion event agrees exactly with
the missing mass of the finite approximation to the pRelOL loop. -/
theorem tape_retry (hn : 0 < n) (le : n ≤ M) (i k : ℕ) :
    tapeLaw M n i k none =
      1 - Weight.mass (loopIter Retry.pending (Retry.refill (hits M n)) (k+1) (.inl ())) := by
  rw [tape_exhaustion (hn.trans_le le) hn, Retry.refill_exhaustion (hitBounds hn le).2]

end
end Kuno
