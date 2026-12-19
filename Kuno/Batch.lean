import Kuno.Finite
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.NormNum

open RelOL RelOL.Prob
open scoped ENNReal

namespace Kuno

noncomputable section

variable {a b M : ℕ}

/-- Two fresh, independently refilled draws. -/
def separate (M a b : ℕ) : Weight (Fin a × Fin b) :=
  Weight.bind (Retry.run (Retry.refill (hits M a)) ()) fun i =>
    pushforward (fun j => (i,j)) (Retry.run (Retry.refill (hits M b)) ())

/-- The unreduced rank is split using the same quotient and remainder as the kernel. -/
def batched (M a b : ℕ) : Weight (Fin a × Fin b) :=
  pushforward finProdFinEquiv.symm (Retry.run (Retry.refill (hits M (a * b))) ())

theorem separate_apply (ha : 0 < a) (hb : 0 < b) (le : a * b ≤ M) (z : Fin a × Fin b) :
    separate M a b z = (a : ℝ≥0∞)⁻¹ * (b : ℝ≥0∞)⁻¹ := by
  obtain ⟨i,j⟩ := z
  have h₁ := (retry_exact ha ((Nat.le_mul_of_pos_right _ hb).trans le)).2.1
  have h₂ := (retry_exact hb ((Nat.le_mul_of_pos_left _ ha).trans le)).2.1
  rw [separate, Weight.bind_apply, tsum_eq_single i, h₁, pushforward, Weight.bind_apply,
    tsum_eq_single j, h₂]
  · simp
  · intro l h
    simp [Ne.symm h]
  · intro l h
    simp [pushforward, Ne.symm h]

theorem batch_law (ha : 0 < a) (hb : 0 < b) (le : a * b ≤ M) :
    batched M a b = separate M a b := by
  apply pushforward_equiv
  intro r
  rw [separate_apply ha hb le, (retry_exact (Nat.mul_pos ha hb) le).2.1, Nat.cast_mul]
  exact ENNReal.mul_inv (Or.inl (by exact_mod_cast ha.ne')) (Or.inr (by exact_mod_cast hb.ne'))

def words (M n : ℕ) := Retry.work (Retry.refill (hits M n)) ()

/-- Even a worst-case valid bound needs strictly fewer than two words on average. -/
theorem word_bounds (ha : 0 < a) (le : a ≤ M) :
    1 ≤ words M a ∧ words M a < 2 := by
  have pos := Nat.sub_pos_of_lt ((Nat.mod_lt M ha).trans_le le)
  have rem : M % a < M - M % a := by
    have := Nat.mod_add_div M a
    have := Nat.le_mul_of_pos_right a (Nat.div_pos le ha)
    have := Nat.mod_lt M ha
    omega
  have nz : ((M - M % a : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast pos.ne'
  rw [words, (retry_exact ha le).2.2, ENNReal.le_div_iff_mul_le (Or.inl nz) (Or.inl (by simp)),
    ENNReal.div_lt_iff (Or.inl nz) (Or.inl (by simp)), one_mul, two_mul]
  exact ⟨by exact_mod_cast Nat.sub_le M (M%a),
    by exact_mod_cast (show M < M - M % a + (M - M % a) by omega)⟩

/-- Distributional equality and strict expected savings concern fresh unlimited words. -/
theorem batch_contract (ha : 0 < a) (hb : 0 < b) (le : a * b ≤ M) :
    batched M a b = separate M a b ∧ words M (a * b) < words M a + words M b := by
  have left := (word_bounds ha ((Nat.le_mul_of_pos_right _ hb).trans le)).1
  have right := (word_bounds hb ((Nat.le_mul_of_pos_left _ ha).trans le)).1
  refine ⟨batch_law ha hb le, (word_bounds (Nat.mul_pos ha hb) le).2.trans_le ?_⟩
  rw [show (2 : ℝ≥0∞) = 1 + 1 by norm_num]
  exact add_le_add left right

/-- Run the separate implementation on a shared buffer. Only the unused suffix
goes to the second call. -/
def separateTape (a b : ℕ) (xs : List (Fin M)) : Option (ℕ × ℕ) := do
  let r := scan a 0 xs
  let x ← r.1
  let y ← (scan b r.2 (xs.drop r.2)).1
  return (x, y)

theorem two_words (a b : ℕ) (x y : Fin M) :
    (separateTape a b [x,y]).isSome =
      ((trial M a x.val).isSome && (trial M b y.val).isSome) := by
  cases h : trial M a x.val <;> cases k : trial M a y.val <;> cases l : trial M b y.val <;>
    simp [separateTape, scan, h, k, l]

private theorem scan_shift (n i j : ℕ) (xs : List (Fin M)) :
    scan n (i+j) xs = ((scan n j xs).1, i + (scan n j xs).2) := by
  induction xs generalizing j with
  | nil => rfl
  | cons x xs ih =>
    cases h : trial M n x.val <;> simp only [scan, h, Nat.add_assoc]
    · exact ih _

private theorem separate_cons (a b : ℕ) (x : Fin M) (xs : List (Fin M)) :
    (separateTape a b (x :: xs)).isNone =
      if (trial M a x.val).isNone then (separateTape a b xs).isNone
      else (scan b 1 xs).1.isNone := by
  cases h : trial M a x.val with
  | none =>
    have e := scan_shift a 1 0 xs
    rw [Nat.add_zero] at e
    simp only [separateTape, scan, h, e, Nat.one_add, List.drop_succ_cons,
      Option.isNone_none, ite_true]
    cases (scan a 0 xs).1 <;> simp only [Nat.succ_eq_add_one, Option.pure_def,
      Option.bind_eq_bind, Option.bind_none, Option.bind_some, Option.isNone_none]
    rw [Nat.add_comm _ 1, scan_shift]
  | some k =>
    cases he : (scan b 1 xs).1 <;> simp [separateTape, scan, h, he]

/-- Probability of failing to complete both draws on a shared k-word tape. -/
def spill (M a b k : ℕ) : ℝ≥0∞ :=
  pushforward (fun xs => (separateTape a b xs).isNone) (iid (uniform M) k) true

theorem spill_zero (M a b : ℕ) : spill M a b 0 = 1 := by
  simp [spill, iid, pushforward_pure, separateTape, scan]

/-- The first word either fails, leaving both draws outstanding, or succeeds,
leaving one draw with a geometric tail on the remaining tape. -/
theorem spill_succ (hM : 0 < M) (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    spill M a b (k+1) = (1 - Weight.mass (hits M a)) * spill M a b k +
      Weight.mass (hits M a) * (1 - Weight.mass (hits M b)) ^ k := by
  let both := pushforward (fun xs => (separateTape a b xs).isNone) (iid (uniform M) k)
  let last := pushforward Option.isNone (tapeLaw M b 1 k)
  let next := fun y : Option ℕ => if y.isNone then both else last
  have eq : spill M a b (k+1) = Weight.bind (first M a) next true := by
    rw [spill, iid, pushforward_bind, first, bind_pushforward]
    congr 2
    funext x
    rw [pushforward_pushforward]
    simp_rw [separate_cons]
    cases h : (trial M a x.val).isNone <;>
      simp only [next, h, Bool.false_eq_true, ite_false, ite_true]
    · exact (pushforward_pushforward _ _ _).symm
    · rfl
  have tail : last true = (1 - Weight.mass (hits M b)) ^ k := by
    unfold last
    rw [← tape_exhaustion hM hb 1, pushforward, Weight.bind_apply,
      tsum_eq_single none]
    · simp
    · rintro (_|y) ne
      · contradiction
      · simp
  rw [eq, first_split hM ha, Weight.add_bind, Weight.smul_bind, Weight.pure_bind, bind_pushforward]
  change ((1 - Weight.mass (hits M a)) • both + Weight.bind (hits M a) (fun _ => last)) true = _
  rw [Weight.bind_const, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, tail]
  rfl

theorem spill_two (ha : 0 < a) (hb : 0 < b) (la : a ≤ M) (lb : b ≤ M) :
    spill M a b 2 = 1 - Weight.mass (hits M a) * Weight.mass (hits M b) := by
  have hM := ha.trans_le la
  have sa := (hitBounds ha la).2
  have sb := (hitBounds hb lb).2
  have le : Weight.mass (hits M a) * Weight.mass (hits M b) ≤ 1 :=
    (mul_le_mul_of_nonneg_right sa (bot_le : (0 : ℝ≥0∞) ≤ _)).trans ((one_mul _).le.trans sb)
  rw [spill_succ hM ha hb, spill_succ hM ha hb, spill_zero, pow_zero, pow_one, mul_one, mul_one,
    tsub_add_cancel_of_le sa, mul_one]
  symm
  apply ENNReal.sub_eq_of_eq_add (ne_top_of_le_ne_top ENNReal.one_ne_top le)
  rw [add_assoc, ← mul_add, tsub_add_cancel_of_le sb, mul_one, tsub_add_cancel_of_le sa]

/-- The expected-cost winner can exhaust a two-word buffer more often. -/
theorem four_bit :
    (words 16 3).toReal + (words 16 3).toReal = 32/15 ∧
    (words 16 (3 * 3)).toReal = 16/9 ∧
    (spill 16 3 3 2).toReal = 31/256 ∧
    (tapeLaw 16 (3 * 3) 0 2 none).toReal = 49/256 := by
  have ha := (hitBounds (M := 16) (n := 3) (by decide) (by decide)).2
  have hb := (hitBounds (M := 16) (n := 3 * 3) (by decide) (by decide)).2
  have le : Weight.mass (hits 16 3) * Weight.mass (hits 16 3) ≤ 1 :=
    (mul_le_mul_of_nonneg_right ha (bot_le : (0 : ℝ≥0∞) ≤ _)).trans ((one_mul _).le.trans ha)
  rw [spill_two (by decide) (by decide) (by decide) (by decide),
    ENNReal.toReal_sub_of_le le ENNReal.one_ne_top,
    tape_exhaustion (by decide) (by decide), ENNReal.toReal_pow,
    ENNReal.toReal_sub_of_le hb ENNReal.one_ne_top]
  simp only [words, (retry_exact (M := 16) (n := 3) (by decide) (by decide)).2.2,
    (retry_exact (M := 16) (n := 3 * 3) (by decide) (by decide)).2.2,
    mass_hits (by decide : 0 < 16),
    ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast]
  norm_num

private theorem spill_le (hM : 0 < M) (a b k : ℕ) : spill M a b k ≤ 1 := by
  let m := pushforward (fun xs => (separateTape a b xs).isNone) (iid (uniform M) k)
  have total : Weight.mass m = 1 := by
    rw [show m = pushforward _ _ from rfl, mass_pushforward]
    exact iid_probability (uniform_prob hM) _
  exact (le_tsum m true).trans_eq total

/-- At four bits the shared-buffer formula is exact for every capacity. -/
theorem four_bit_tail (k : ℕ) :
    (spill 16 3 3 k).toReal = (1 + 15 * (k : ℝ)) * (1/16)^k ∧
    (tapeLaw 16 9 0 k none).toReal = (7/16)^k := by
  have p := (hitBounds (M := 16) (n := 3) (by decide) (by decide)).2
  have q := (hitBounds (M := 16) (n := 9) (by decide) (by decide)).2
  have rate : (Weight.mass (hits 16 3)).toReal = 15/16 := by
    rw [mass_hits (by decide : 0 < 16), ENNReal.toReal_div]
    norm_num
  have miss : (1 - Weight.mass (hits 16 3)).toReal = 1/16 := by
    rw [ENNReal.toReal_sub_of_le p ENNReal.one_ne_top, rate]
    norm_num
  constructor
  · induction k with
    | zero => simp [spill_zero]
    | succ k ih =>
      have finite {x : ℝ≥0∞} (h : x ≤ 1) := ne_top_of_le_ne_top ENNReal.one_ne_top h
      have pf := finite p
      have sf := finite (spill_le (by decide : 0 < 16) 3 3 k)
      have mf := finite (tsub_le_self : 1 - Weight.mass (hits 16 3) ≤ 1)
      rw [spill_succ (by decide) (by decide) (by decide),
        ENNReal.toReal_add (ENNReal.mul_ne_top mf sf)
          (ENNReal.mul_ne_top pf (ENNReal.pow_ne_top mf)),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, rate, miss, ih, Nat.cast_succ,
        pow_succ]
      ring
  · rw [tape_exhaustion (by decide) (by decide), ENNReal.toReal_pow,
      ENNReal.toReal_sub_of_le q ENNReal.one_ne_top, mass_hits (by decide : 0 < 16),
      ENNReal.toReal_div]
    norm_num

/-- Every buffer with room for at least two words has strictly greater
exhaustion probability under fusion for this example. -/
theorem four_bit_worse (k : ℕ) :
    (spill 16 3 3 (k+2)).toReal < (tapeLaw 16 9 0 (k+2) none).toReal := by
  rw [(four_bit_tail _).1, (four_bit_tail _).2, show (7/16 : ℝ) = 7 * (1/16) by norm_num,
    mul_pow]
  apply mul_lt_mul_of_pos_right _ (pow_pos (by norm_num) _)
  have lt : 1 + 15 * (k+2) < 7^(k+2) := by
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ]; omega
  exact_mod_cast lt

/-- Two legal 32-bit bounds where the same two words suffice for separate
draws but both product-bound trials fail. -/
theorem boundary :
    let a := 2^31+1
    let b := 2^32-1
    let xs := ([2, 2] : List (Fin (2^64)))
    separateTape a b xs = some (0,0) ∧ scan (a * b) 0 xs = (none,2) := by
  decide

end
end Kuno
