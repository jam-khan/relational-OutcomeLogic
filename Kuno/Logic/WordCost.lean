import Kuno.Logic.Bounded

/-!
# Expected cursor of a refilled bounded draw

The k-word approximation charges completed scans only. Summing over the
possible positions of the first accepted word recovers the full cost.
-/

namespace Kuno.Logic
open RelOL RelOL.Prob
open scoped ENNReal
noncomputable section

variable {n M : ℕ}

/-- The next word is charged on completion even after an arbitrary
number of rejected words. Requests carry no mass in the refill limit. -/
def completedCursor (r : Answer) : ℝ≥0∞ := if r.1.isSome then r.2 else 0

private theorem prefix_cost (hn : 0 < n) (le : n ≤ M) (i k : ℕ) :
    Weight.expectation (iid (uniform M) k) (fun xs => completedCursor (scan n i xs)) =
      ∑ j ∈ Finset.range k, (1 - Weight.mass (hits M n)) ^ j *
        (Weight.mass (hits M n) * ↑(i + j + 1)) := by
  induction k generalizing i with
  | zero => simp [iid, completedCursor, scan]
  | succ k ih =>
    let next : Option ℕ → ℝ≥0∞
      | none => Weight.expectation (iid (uniform M) k)
          (fun xs => completedCursor (scan n (i + 1) xs))
      | some _ => ↑(i + 1)
    have step : Weight.expectation (iid (uniform M) (k + 1))
        (fun xs => completedCursor (scan n i xs)) = Weight.expectation (first M n) next := by
      rw [iid, Weight.expectation_bind, first, Weight.expectation_pushforward]
      apply congrArg (Weight.expectation _)
      funext x
      rw [Weight.expectation_pushforward]
      cases h : trial M n x.val with
      | none => simp only [scan, h]; rfl
      | some y =>
        simp only [scan, h, completedCursor, Option.isSome_some, ite_true, Weight.expectation_const,
          show Weight.mass (iid (uniform M) k) = 1 from iid_probability (uniform_prob
            (hn.trans_le le)) k, one_mul]
        rfl
    rw [step, first_split (hn.trans_le le) hn, Weight.expectation_add, Weight.expectation_smul,
      Weight.expectation_pure, Weight.expectation_pushforward]
    change _ * Weight.expectation _ (fun xs => completedCursor (scan n (i + 1) xs)) +
      Weight.expectation (hits M n) (fun _ => ↑(i + 1)) = _
    rw [ih, Weight.expectation_const, Finset.sum_range_succ', pow_zero, one_mul,
      Nat.add_zero, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_succ', mul_assoc, Nat.add_right_comm i 1 j, Nat.add_assoc i j 1]

/-- A success after j rejections incurs j+1 word charges. Index each
charge by the number of preceding and following failed trials. -/
private theorem geometric_cost (a : ℝ≥0∞) (pos : 0 < a) (sub : a ≤ 1) :
    (∑' j : ℕ, (1 - a) ^ j * (a * ↑(j + 1))) = a⁻¹ := by
  let e : (Σ j : ℕ, Fin (j+1)) ≃ ℕ × ℕ := {
    toFun z := (z.2.val, z.1 - z.2.val)
    invFun z := ⟨z.1 + z.2, ⟨z.1, by omega⟩⟩
    left_inv := by
      rintro ⟨j, ⟨i, h⟩⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show i ≤ j by omega)
      apply Sigma.ext
      · simp
      · have eq {m n : ℕ} (x : Fin m) (y : Fin n) (h : m = n) (val : x.val = y.val) :
            HEq x y := by subst n; exact heq_of_eq (Fin.ext val)
        exact eq _ _ (by simp) rfl
    right_inv := by rintro ⟨i,j⟩; simp }
  let r := 1 - a
  have series : (∑' z : ℕ × ℕ, r ^ z.1 * (r ^ z.2 * a)) = a⁻¹ := by
    have geom : ∑' i : ℕ, r ^ i = a⁻¹ := by
      rw [ENNReal.tsum_geometric, ENNReal.sub_sub_cancel ENNReal.one_ne_top sub]
    rw [tsum_prod (f := fun i j : ℕ => r ^ i * (r ^ j * a))]
    simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, geom,
      ENNReal.inv_mul_cancel pos.ne' (ne_top_of_le_ne_top ENNReal.one_ne_top sub), mul_one]
  rw [← series, ← e.tsum_eq]
  change _ = ∑' z : Σ j : ℕ, Fin (j+1), r ^ z.2.val * (r ^ (z.1 - z.2.val) * a)
  rw [tsum_sigma (fun j (i : Fin (j+1)) => r ^ i.val * (r ^ (j - i.val) * a))]
  apply tsum_congr
  intro j
  have term (i : Fin (j+1)) : r ^ i.val * (r ^ (j - i.val) * a) = r ^ j * a := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (show i.val ≤ j by omega)]
  simp only [term, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, r]
  ac_rfl

theorem cursor_limit (hn : 0 < n) (le : n ≤ M) :
    (⨆ k, Weight.expectation (iid (uniform M) k)
      (fun xs => completedCursor (scan n 0 xs))) =
      (M : ℝ≥0∞) / ↑(M - M % n) := by
  have ⟨pos, sub⟩ := hitBounds hn le
  simp only [prefix_cost hn le, zero_add]
  rw [← ENNReal.tsum_eq_iSup_nat, geometric_cost _ pos sub, mass_hits (hn.trans_le le)]
  exact ENNReal.inv_div (Or.inl (by simp)) (Or.inl (by exact_mod_cast (hn.trans_le le).ne'))

end
end Kuno.Logic
