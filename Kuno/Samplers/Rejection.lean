import Kuno.Core.Retry
import Kuno.Samplers.Primitives
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.NormNum

/-! # Bounded integer draws -/

/-! ## Counting accepted multiply-high words -/

section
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
end

/-! ## Finite-buffer outcomes -/

section
open RelOL RelOL.Prob
open scoped ENNReal

namespace Kuno

noncomputable section

variable {M n : ℕ}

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
end

/-!
## Modulo and multiply-high trials

The two bounded-integer trials agree on the joint decision to retry or
return a particular integer. A coupling of their original words follows.
-/

namespace Kuno.Logic
open RelOL RelOL.Prob
open scoped ENNReal

variable {M n : ℕ}

/-- Reject the incomplete prefix before reducing modulo the bound. -/
def modTrial (M n x : ℕ) : Option ℕ :=
  if x < M % n then none else some (x % n)

private theorem mod_count (hn : 0 < n) (j : Fin n) :
    ((Finset.range M).filter fun x => modTrial M n x = some j.val).card = M / n := by
  let offset := if j.val < M % n then 1 else 0
  have div := Nat.mod_add_div M n
  have eq : ((Finset.range M).filter fun x => modTrial M n x = some j.val) =
      (Finset.Ico offset (M / n + offset)).image (fun i => n * i + j.val) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_Ico,
      modTrial, apply_ite (· = some j.val), reduceCtorEq, Option.some.injEq]
    constructor
    · rintro ⟨hx, h⟩
      split at h
      · contradiction
      have q : x / n ≤ M / n := Nat.div_le_div_right hx.le
      have spec := Nat.mod_add_div x n
      refine ⟨x / n, ?_, by omega⟩
      unfold offset
      split
      · have nz : x / n ≠ 0 := by
          intro z
          rw [z, Nat.mul_zero] at spec
          omega
        exact ⟨Nat.pos_of_ne_zero nz, Nat.lt_succ_of_le q⟩
      · have ne : x / n ≠ M / n := by
          intro e
          rw [e] at spec
          omega
        exact ⟨Nat.zero_le _, Nat.lt_of_le_of_ne q ne⟩
    · rintro ⟨i, ⟨lo, hi⟩, rfl⟩
      have range : M % n ≤ n * i + j.val ∧ n * i + j.val < M := by
        unfold offset at lo hi
        split at lo <;> rename_i h
        · rw [ite_eq_left h] at hi
          have := Nat.mul_le_mul_left n (by omega : i ≤ M / n)
          have := Nat.le_mul_of_pos_right n lo
          have := Nat.mod_lt M hn
          omega
        · rw [ite_eq_right h] at hi
          have bound := Nat.mul_le_mul_left n (by omega : i + 1 ≤ M / n)
          rw [Nat.mul_succ] at bound
          omega
      exact ⟨range.2, by rw [ite_eq_right (not_lt.mpr range.1), Nat.mul_add_mod,
        Nat.mod_eq_of_lt j.isLt]⟩
  have inj : Function.Injective (fun i => n * i + j.val) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left hn (Nat.add_right_cancel h)
  rw [eq, Finset.card_image_of_injective _ inj, Nat.card_Ico, Nat.add_sub_cancel]

private theorem mod_mass (y : Option ℕ) :
    pushforward (fun x : Fin M => modTrial M n x.val) (uniform M) y =
      (((Finset.range M).filter fun x => modTrial M n x = y).card : ℝ≥0∞) / M := by
  rw [pushforward_apply, Weight.mass_eq_tsum, tsum_fintype]
  simp only [Weight.restrict, uniform]
  rw [div_eq_mul_inv, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter,
    ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> rfl

/-- Couple the original words by their shared retry decision or output.
The accepted words themselves need not coincide. -/
theorem trial_pair (hM : 0 < M) (hn : 0 < n) :
    Coupled (fun i j => modTrial M n i.val = trial M n j.val) (uniform M) (uniform M) := by
  apply (coupled_observe_iff (fun i : Fin M => modTrial M n i.val)
    (fun j : Fin M => trial M n j.val)
    (ne_top_of_le_ne_top ENNReal.one_ne_top (uniform_prob hM).isSubprob)).mpr
  change _ = first M n
  funext y
  cases y with
  | none =>
    have rejected : ((Finset.range M).filter fun x => modTrial M n x = none) =
        Finset.range (M % n) := by
      ext x
      rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range, modTrial]
      have := Nat.mod_le M n
      split <;> simp <;> omega
    rw [mod_mass, rejected, Finset.card_range, first_split hM hn, retry_rate hM]
    simp [pushforward, report]
  | some j =>
    by_cases hj : j < n
    · rw [mod_mass, mod_count hn ⟨j, hj⟩, first_some ⟨j, hj⟩, hits_apply hM]
    · have l (x : Fin M) : some j ≠ modTrial M n x.val := by
        unfold modTrial
        split <;> simp
        have := Nat.mod_lt x.val hn
        omega
      have r (x : Fin M) : some j ≠ trial M n x.val := by
        unfold trial
        split <;> simp
        have := high_lt x.isLt hn
        omega
      simp [first, pushforward, l, r]

end Kuno.Logic

/-! ## Two draws from a product range -/

section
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
end

/-! ## Cost under a continuation -/

namespace Kuno.Logic
open RelOL RelOL.Prob
open scoped ENNReal

/-- Strict expected savings survive any common continuation with finite
expected charge, even if its cost depends on the sampled value. -/
theorem cheaper_seq {α β : Type} (src dst : CostedKernel Unit α)
    (law : dst.run () = src.run ()) (less : dst.cost () < src.cost ())
    (next : CostedKernel α β) (fin : Weight.expectation (src.run ()) next.cost ≠ ∞) :
    (dst.seq next).run () = (src.seq next).run () ∧
    (dst.seq next).cost () < (src.seq next).cost () := by
  simp only [CostedKernel.seq, law, true_and]
  rw [add_comm (dst.cost ()), add_comm (src.cost ())]
  exact ENNReal.add_lt_add_left fin less

/-- Under unlimited independent refill, batching two bounded draws saves
words even when the caller uses both samples to choose its next action. -/
theorem batch {a b M : ℕ} {β : Type} (ha : 0 < a) (hb : 0 < b) (le : a * b ≤ M)
    (next : CostedKernel (Fin a × Fin b) β)
    (fin : Weight.expectation (separate M a b) next.cost ≠ ∞) :
    let src : CostedKernel Unit (Fin a × Fin b) :=
      ⟨fun _ => separate M a b, fun _ => words M a + words M b⟩
    let dst : CostedKernel Unit (Fin a × Fin b) :=
      ⟨fun _ => batched M a b, fun _ => words M (a * b)⟩
    (dst.seq next).run () = (src.seq next).run () ∧
    (dst.seq next).cost () < (src.seq next).cost () := by
  obtain ⟨law, less⟩ := batch_contract ha hb le
  exact cheaper_seq _ _ law less next fin

end Kuno.Logic
