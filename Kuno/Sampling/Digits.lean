import Kuno.Sampling.Examples

/-!
# A four-phase sampler for the dependent pair

The input to each round is one four-bit word. Keep the saved rank separate
from that word until decoding, since the combined ticket can reach 63.
This is a finite transition function and a proof about its loop kernel.
-/

namespace Kuno.Sampling.Digits
open Lang RelOL
open RelOL.Prob hiding Cmd
open scoped ENNReal

abbrev Phase := Fin 4
abbrev Label := Fin 6
abbrev Node := (Phase × Nat) ⊕ Label

def next (p : Phase) : Phase := if p = 3 then 1 else p + 1

/-- Number of equally likely residual ranks at each phase. -/
def size (p : Phase) : Nat := #[1,4,3,2][p.val]'(by simp)

/-- Numerators for the six pairs in lexicographic order, over 18 times size. -/
def numerator (p : Phase) (j : Label) : Nat :=
  if j = 0 then 6 else if j < 3 then (if p = 0 then 3 else 12)
  else #[2,14,8,2][p.val]'(by simp)

def count (p : Phase) (j : Label) : Nat := 16 * numerator p j / 18
def cut (p : Phase) : Nat := size p * 16 - size (next p)

/-- The first label always has five tickets. The next two have equal
counts, as do the final three. Only tickets below cut use this decoder. -/
def label (p : Phase) (t : Nat) : Label :=
  let b := count p 1
  let c := count p 3
  if t < 5 then 0 else if t < 5 + b then 1 else if t < 5 + 2*b then 2
  else if t < 5 + 2*b + c then 3 else if t < 5 + 2*b + 2*c then 4 else 5

def decode (p : Phase) (t : Nat) : Node :=
  if t < cut p then .inr (label p t) else .inl (next p, t - cut p)

/-- Consume a word only at a pending node. -/
def advance (s : Node) (u : Fin 16) : Node :=
  match s with
  | .inl (p,r) => decode p (u.val + 16 * r)
  | .inr j => .inr j

def live (s : Node) : Prop := s.isLeft = true
instance : DecidablePred live := fun s => inferInstanceAs (Decidable (s.isLeft = true))

noncomputable section

def row (p : Phase) : Weight Node :=
  pushforward (fun r : Fin (size p) => .inl (p,r.val)) (Kuno.uniform (size p))

def body (s : Node) : Weight Node := pushforward (advance s) (Kuno.uniform 16)
def read : Node → Weight Label := Sum.elim (fun _ => 0) Weight.pure

def target (p : Phase) (j : Label) : ℝ≥0∞ :=
  (numerator p j : ℝ≥0∞) / (18 * size p : Nat)

def done (p : Phase) (j : Label) : ℝ≥0∞ :=
  (count p j : ℝ≥0∞) / (size p * 16 : Nat)

def retry (p : Phase) : Weight Phase :=
  ((size (next p) : ℝ≥0∞) / (size p * 16 : Nat)) • Weight.pure (next p)

private theorem pos (p : Phase) : 0 < size p := by fin_cases p <;> decide

private theorem cells (p : Phase) (j : Label) :
    ((Finset.range (cut p)).filter (fun t => label p t = j)).card = count p j := by
  fin_cases p <;> fin_cases j <;> decide

private theorem total (p : Phase) : Weight.IsProbability (target p) := by
  have sum : ∑ j : Label, numerator p j = 18 * size p := by fin_cases p <;> decide
  rw [Weight.IsProbability, Weight.mass_eq_tsum, tsum_fintype]
  simp only [target, div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, sum]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast (Nat.mul_pos (by decide : 0 < 18) (pos p)).ne')
    (ENNReal.natCast_ne_top _)

private theorem balance (p : Phase) : target p = done p + Weight.bind (retry p) target := by
  have carry (j : Label) : 16 * numerator p j = 18 * count p j + numerator (next p) j := by
    fin_cases p <;> fin_cases j <;> decide
  funext j
  rw [retry, Weight.smul_bind, Weight.pure_bind, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    target, target, done]
  have nz (p : Phase) : (size p : ℝ≥0∞) ≠ 0 := by exact_mod_cast (pos p).ne'
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  have ok : (size p : ℝ≥0∞) * 16 ≠ 0 := mul_ne_zero (nz p) (by norm_num)
  have fin : (size p : ℝ≥0∞) * 16 ≠ ∞ := ENNReal.mul_ne_top (by simp) (by simp)
  apply (ENNReal.mul_right_inj ok fin).mp
  rw [mul_add, ENNReal.mul_div_cancel ok fin, ← mul_assoc _ (_ / _) _,
    ENNReal.mul_div_cancel ok fin]
  apply (ENNReal.mul_right_inj (a := 18) (by norm_num) (by simp)).mp
  rw [mul_add, ← mul_assoc 18 (size (next p) : ℝ≥0∞), ENNReal.mul_div_cancel
    (mul_ne_zero (by norm_num) (nz _)) (ENNReal.mul_ne_top (by simp) (by simp)),
    mul_comm (size p : ℝ≥0∞) 16, mul_assoc 16, mul_left_comm (18 : ℝ≥0∞) 16, ← mul_assoc 18,
    ENNReal.mul_div_cancel (mul_ne_zero (by norm_num) (nz _))
      (ENNReal.mul_ne_top (by simp) (by simp))]
  exact_mod_cast carry j

private theorem progress : Resolve.Progress retry := by
  apply Resolve.Progress.geometric (q := (4 : ℝ≥0∞)⁻¹) (by norm_num [ENNReal.inv_lt_one])
  intro p
  rw [retry, Weight.mass_smul, Weight.mass_pure, mul_one, ← one_div,
    ENNReal.le_div_iff_mul_le (.inl (by norm_num)) (.inl (by simp)), mul_comm,
    div_eq_mul_inv, ← mul_assoc, ← div_eq_mul_inv, ENNReal.div_le_iff
      (by exact_mod_cast (Nat.mul_pos (pos p) (by decide : 0 < 16)).ne')
      (ENNReal.natCast_ne_top _)]
  rw [one_mul]
  exact_mod_cast (show 4 * size (next p) ≤ size p * 16 by fin_cases p <;> decide)

private theorem round : Resolve.Round row live body read done retry := by
  constructor
  · intro p
    rw [row, Weight.IsProbability, mass_pushforward]
    exact uniform_prob (pos p)
  · intro p s h
    rw [row, pushforward, Weight.mem_support_bind_iff] at h
    obtain ⟨r, _, hit⟩ := h
    rw [Algebra.Weighted.eq_of_mem_support_pure hit]
    rfl
  · intro p f
    let finish := fun t => if live t then f t else read t
    let tail := fun i : Nat => f (.inl (next p, i))
    rw [row, bind_pushforward]
    simp only [body, bind_pushforward]
    refine Eq.trans (Draw.fuse (n := size p) (m := 16)
      (fun z => finish (decode p z.val))).symm ?_
    have split (t : Fin (size p * 16)) : finish (decode p t.val) =
        if t.val < cut p then Weight.pure (label p t.val) else tail (t.val - cut p) := by
      unfold decode
      split <;> rfl
    simp only [split]
    apply (Draw.residual (Nat.mul_pos (pos p) (by decide))
      (show cut p ≤ size p * 16 from Nat.sub_le _ _)
      (fun i => Weight.pure (label p i)) tail _).mpr
    intro j
    have left : (∑ i ∈ Finset.range (cut p), (Weight.pure (label p i) : Weight Label) j) =
        (count p j : ℝ≥0∞) := by
      simp only [Weight.pure_apply, eq_comm (a := j), ← Finset.sum_filter,
        Finset.sum_const, nsmul_eq_mul, mul_one, cells]
    have rem : size p * 16 - cut p = size (next p) := by fin_cases p <;> decide
    rw [left, rem, retry, Weight.smul_bind, Weight.pure_bind, row, bind_pushforward,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Weight.bind_apply, tsum_fintype]
    have nz : ((size p * 16 : Nat) : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (Nat.mul_pos (pos p) (by decide : 0 < 16)).ne'
    rw [done, mul_add, ENNReal.mul_div_cancel nz (ENNReal.natCast_ne_top _), ← mul_assoc,
      ENNReal.mul_div_cancel nz (ENNReal.natCast_ne_top _)]
    simp only [Kuno.uniform, ← Finset.mul_sum]
    rw [ENNReal.mul_inv_cancel_left (by exact_mod_cast (pos (next p)).ne')
      (ENNReal.natCast_ne_top _)]
    exact congrArg (fun z => (count p j : ℝ≥0∞) + z)
      (Fin.sum_univ_eq_sum_range (fun r => tail r j) (size (next p))).symm

/-- The transition function, run with independent four-bit words until
a label is reached, realizes the remaining target law from each phase. -/
theorem law (p : Phase) :
    Weight.bind (Weight.bind (row p) (loopSem live body)) read = target p :=
  round.resolve progress (fun a => (total a).isSubprob) balance p

def sample : Weight Label := Weight.bind (loopSem live body (.inl (0,0))) read

private theorem row_zero : row 0 = Weight.pure (.inl (0,0)) := by
  funext x
  change pushforward (fun r : Fin 1 => (Sum.inl (0,r.val) : Node)) (Kuno.uniform 1) x = _
  simp [pushforward, tsum_fintype, Kuno.uniform]

/-- The initial phase requires no prior random rank. -/
theorem sample_eq : sample = target 0 := by
  simpa only [sample, row_zero, Weight.pure_bind] using law 0

private theorem pending_count (n : Nat) (p : Phase) :
    16 ^ n * (size p : ℝ≥0∞) * Resolve.pending retry n p = size ((next^[n]) p) := by
  induction n generalizing p with
  | zero => simp [Resolve.pending]
  | succ n ih =>
    rw [Resolve.pending, retry, Weight.expectation_smul, Weight.expectation_pure,
      pow_succ, Function.iterate_succ_apply, mul_assoc (16 ^ n : ℝ≥0∞), mul_comm 16,
      ← mul_assoc, ← mul_assoc, mul_assoc (16 ^ n : ℝ≥0∞)]
    rw [show (size p : ℝ≥0∞) * 16 = ((size p * 16 : Nat) : ℝ≥0∞) by simp,
      mul_assoc _ _ (_ / _),
      ENNReal.mul_div_cancel (by
        exact_mod_cast (Nat.mul_pos (pos p) (by decide : 0 < 16)).ne')
        (ENNReal.natCast_ne_top _)]
    exact ih _

/-- After n input words, exactly the current phase width out of 16^n
prefixes are still pending. The extra unfolding checks the exit guard. -/
theorem prefix_mass (n : Nat) :
    Weight.mass (Weight.bind (loopIter live body (n + 1) (.inl (0,0))) read) +
      (size ((next^[n]) 0) : ℝ≥0∞) / 16 ^ n = 1 := by
  have split (p : Phase) : Weight.mass (done p) + Weight.mass (retry p) = 1 := by
    have h := total p
    rw [Weight.IsProbability, balance p, Weight.mass_add,
      Weight.mass_bind_of_isProbability _ _ (fun b _ => total b)] at h
    exact h
  have h := Resolve.mass_exits split n 0
  rw [← round.finite, row_zero, Weight.pure_bind] at h
  have count := pending_count n 0
  rw [show size 0 = 1 from rfl, Nat.cast_one, mul_one] at count
  rw [← count, mul_comm (16 ^ n : ℝ≥0∞), ENNReal.mul_div_cancel_right (by positivity)
    (ENNReal.pow_ne_top (by simp))]
  exact h

open Examples

/-- Decode a label as the matching pair of the reference sampler.
Only the control and memory of this result enter the comparison. -/
def pair (j : Label) : Result 4 :=
  if j = 0 then pairResult 0 0
  else if j < 3 then pairResult 1 (j.val - 1) else pairResult 2 (j.val - 3)

/-- The four-phase algorithm produces the joint law of Kuno's dependent
sampler. The cursor is hidden because every phase reads another word. -/
theorem dependent :
    pushforward (fun j => (pair j).closed) sample =
      pushforward Result.closed (Examples.dependent.law initial) := by
  rw [sample_eq, dependent_law, pushforward_bind]
  funext x
  simp only [pushforward_pushforward]
  simp only [pushforward, Weight.bind_apply, tsum_fintype,
    Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, Kuno.uniform]
  norm_num [pair, target, numerator, size, Fin.sum_univ_succ, mul_add, add_assoc]
  have frac (a b : ℝ≥0∞) (hb : b ≠ 0) (bf : b ≠ ∞) (h : b * a = 18) :
      a / 18 = b⁻¹ := by
    rw [← one_div, ENNReal.div_eq_div_iff hb bf (by norm_num) (by simp), mul_one]
    exact h
  have l := frac 6 3 (by norm_num) (by simp) (by norm_num)
  have m := frac 3 (3 * 2) (by norm_num) (by norm_num) (by norm_num)
  have r := frac 2 (3 * 3) (by norm_num) (by norm_num) (by norm_num)
  rw [ENNReal.mul_inv (.inl (by norm_num)) (.inl (by simp))] at m r
  rw [l, m, r]
  iterate 4 congr 1
  change _ = (3 : ℝ≥0∞)⁻¹ * ∑ i : Fin 2,
    if x = (pairResult 2 (i.val + 1)).closed then (3 : ℝ≥0∞)⁻¹ else 0
  simp only [Fin.sum_univ_two, mul_add, mul_ite, mul_zero]
  rfl

end
end Kuno.Sampling.Digits
