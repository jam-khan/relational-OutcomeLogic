import Kuno.Examples.Draws

/-! # Fusion inside a dependent pair and an adaptive loop -/

namespace Kuno.Sampling.Examples
open Lang RelOL
open RelOL.Prob hiding Cmd
open scoped ENNReal

noncomputable section

/-! ## Dependent draws -/

kuno sampler dependent given 4
  returns Pair(Word, Word)
  scratch 2
where
  var x y
  x ← uniform(3)
  y ← uniform(x + 1)
  return Pair(x, y)

theorem dependent_law : dependent.law initial =
    Weight.bind (Kuno.uniform 3) fun i =>
      pushforward (fun j : Fin (i.val + 1) => pairResult i.val j.val)
        (Kuno.uniform (i.val + 1)) := by
  simp only [Program.law, dependent, Cmd.block, Cmd.done, Cmd.after_seq, Cmd.after_op]
  rw [Cmd.after_uniform _ (n := 3) (by rfl) (by rfl) (by decide)]
  apply congrArg (Weight.bind (Kuno.uniform 3))
  funext i
  rw [Cmd.after_uniform _ (n := i.val + 1) (by rfl) (by fin_cases i <;> rfl) (Nat.succ_pos _)]
  rfl

/-- The six reachable pairs have different weights. For instance
`(0,0)` has mass 1/3 and `(2,0)` has mass 1/9. -/
theorem dependent_point (i : Fin 3) (j : Fin (i.val + 1)) :
    dependent.law initial (pairResult i.val j.val) =
      (3 : ℝ≥0∞)⁻¹ * ((i.val + 1 : Nat) : ℝ≥0∞)⁻¹ := by
  rw [dependent_law, Weight.bind_apply, tsum_eq_single i]
  · have inj : Function.Injective (fun y : Fin (i.val + 1) => pairResult (w := 4) i.val y.val) := by
      intro a b h
      exact Fin.ext (pair_inj (by omega) (by omega) (by omega) (by omega) h).2
    rw [pushforward_point _ inj j]
    norm_num [Kuno.uniform]
  · intro a ne
    rw [pushforward, Weight.bind_apply]
    have diff (b : Fin (a.val + 1)) : pairResult (w := 4) i.val j.val ≠ pairResult a.val b.val := by
      intro h
      exact ne (Fin.ext (pair_inj (by omega) (by omega) (by omega) (by omega) h).1.symm)
    simp [Weight.pure_apply, diff]

/-- The same script can focus on a pair inside a larger sampler. -/
def fusePair {g : Shape} (x : Slot g) (k : Nat) : Schedule.Script g :=
  [.find "pair" (.draw x), .fuse "pair" k]

def pairPlan := dependent.optimize (fusePair dependent.slots.x 5)

def fused := pairPlan.target

section
open scoped Kuno.Lang.Slots
variable {w : Nat}

private abbrev secondBound : Expr w dependent.shape := .add v%0 (.lit 1)
private def finishPair : Cmd w dependent.shape := .done "Pair" [v%0, v%1]

private theorem validPair {n : Nat} (hn : 0 < n) (fit : n < 2 ^ w)
    (tail : Cmd w dependent.shape) (ready : tail.check [i%0] = some none) :
    (Cmd.seq (.uniform i%0 (.lit (.ofNat w n))) tail).valid = true := by
  have hw : 0 < w := by
    cases w
    · simp at fit
      omega
    · exact Nat.succ_pos _
  have nz : (BitVec.ofNat w n) ≠ 0 := by
    intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit] at this
    exact hn.ne' this
  have start : (Cmd.uniform (g := dependent.shape) i%0 (.lit (.ofNat w n))).check [] =
      some (some [i%0]) :=
    Cmd.check_uniform_iff.mpr ⟨fun h => nz (Expr.lit.inj h), by simp [inputs], trivial, rfl⟩
  rw [Cmd.valid, Cmd.check, Bool.and_eq_true]
  refine ⟨by simpa using hw, ?_⟩
  change (Checker.seq _ tail.check [] == some none) = true
  rw [Checker.seq, start]
  change (tail.check [i%0] == some none) = true
  rw [ready]
  rfl

/-- Two draws in a checked word frame at any width. -/
def dependentWith (n : Nat) (hn : 0 < n) (fit : n < 2 ^ w) : Program w dependent.shape where
  body := (Fusion.separate i%0 i%1 n secondBound).append finishPair
  checked := validPair hn fit (.seq (.uniform i%1 secondBound) finishPair) rfl

/-- Fuse with any positive factor whose product fits the word. -/
def fusedWith (n k : Nat) (hn : 0 < n) (hk : 0 < k) (fit : n * k < 2 ^ w) :
    Program w dependent.shape where
  body := (Fusion.fuse i%0 i%1 i%2 i%3 n k secondBound).append finishPair
  checked := by
    unfold Fusion.fuse Fusion.pack
    simp only [Cmd.append]
    apply validPair (Nat.mul_pos hn hk) fit
    rfl

/-- The factor affects the draw schedule and preserves the dependent pair law. -/
theorem fusedWith_closed (n k : Nat) (hn : 0 < n) (hk : 0 < k) (fit : n * k < 2 ^ w) :
    (Sampling.Contract.closed (fun _ => True)).Equivalent
      (dependentWith n hn ((Nat.le_mul_of_pos_right n hk).trans_lt fit))
      (fusedWith n k hn hk fit) := by
  let L : Slots dependent.shape := {i%0, i%1}
  have edit : Fusion.separate i%0 i%1 n (secondBound (w := w)) ≃[L]
      Fusion.fuse i%0 i%1 i%2 i%3 n k secondBound := by kuno_fuse
  have tail : finishPair (w := w) ≃[L] finishPair := by kuno_frame
  exact Relates.closed (L := L) (edit.append tail)

/-- Expected physical words for the reference at any legal first bound. -/
theorem dependentWith_words (n : Nat) (hn : 0 < n) (fit : n < 2 ^ w) :
    (dependentWith n hn fit).words initial = drawWords w n +
      Weight.expectation (Kuno.uniform n) fun i => drawWords w (i.val + 1) := by
  rw [Program.words, dependentWith, Cmd.work_append,
    Fusion.separate_words _ _ _ (by rfl) hn fit,
    show (finishPair (w := w)).work = fun _ => 0 from rfl,
    Weight.expectation_const_zero, add_zero]
  simp only [secondBound, Fusion.successor_value _ _ hn fit]

/-- Every legal fusion factor has a cost certificate. Its effect on the
first rejection rate can outweigh a smaller fallback probability. -/
theorem fusedWith_words (n k : Nat) (hn : 0 < n) (hk : 0 < k) (fit : n * k < 2 ^ w) :
    (fusedWith n k hn hk fit).words initial = drawWords w (n*k) +
      Weight.expectation (Kuno.uniform n) fun i =>
        (k % (i.val + 1) : Nat) / (k : ℝ≥0∞) * drawWords w (i.val + 1) := by
  have safe : Fusion.Safe ({i%0, i%1} : Slots dependent.shape) i%1 i%2 i%3
      (secondBound (w := w)) := by constructor <;> exact of_decide_eq_true rfl
  have fn := (Nat.le_mul_of_pos_right n hk).trans_lt fit
  rw [Program.words, fusedWith, Cmd.work_append, Fusion.fuse_words _ (by rfl) hn hk fit safe
    (by intro i; rw [secondBound, Fusion.successor_value _ _ hn fn]; exact Nat.succ_pos _),
    show (finishPair (w := w)).work = fun _ => 0 from rfl,
    Weight.expectation_const_zero, add_zero]
  simp only [secondBound, Fusion.successor_value _ _ hn fn]

end

/-- Distributional correctness is supplied by the script. -/
theorem fused_closed :
    (Sampling.Contract.closed (fun _ => True)).Equivalent dependent fused :=
  pairPlan.correct

/-- Both 64-bit plans start from the same reference. Six fits at this width. -/
def pair64 := dependentWith (w := 64) 3 (by decide) (by decide)

def five := pair64.optimize (fusePair dependent.slots.x 5)
def six := pair64.optimize (fusePair dependent.slots.x 6)

local macro "pair_cost" : tactic =>
  `(tactic|
    (have diff : (16 : ℝ≥0∞) - 1 = 15 := by
       exact ENNReal.sub_eq_of_eq_add (by simp) (by norm_num)
     norm_num [Weight.expectation, tsum_fintype, Fin.sum_univ_succ, Kuno.uniform, drawWords, diff]
     apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
     simp (disch := finiteness) [ENNReal.toReal_add]
     norm_num))

/-- Expected reads for the original pair with independent four-bit words. -/
theorem dependent_words : dependent.words initial = 94 / 45 := by
  rw [show dependent = dependentWith (w := 4) 3 (by decide) (by decide) from rfl,
    dependentWith_words]
  pair_cost

/-- Expected reads for the same pair after factor-five fusion. -/
theorem fused_words : fused.words initial = 287 / 225 := by
  rw [show fused = fusedWith (w := 4) 3 5 (by decide) (by decide) (by decide) from rfl,
    fusedWith_words]
  pair_cost

/-- The factor-five schedule saves 61/75 of a four-bit word on average. -/
theorem pair_saves : pairPlan.Saves (fun t => t = initial) (61 / 75) := by
  constructor
  · exact fun t _ => dependent.probability (by repeat' constructor) t
  · rintro _ rfl
    rw [dependent_words]
    finiteness
  · rintro _ rfl
    change fused.words initial + _ ≤ _
    rw [dependent_words, fused_words]
    apply le_of_eq
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    simp (disch := finiteness) [ENNReal.toReal_add]
    norm_num

/-- The optimized word entry saves exactly 61/75 of a four-bit word
on average. The contract hides the counter and uses independent refill. -/
theorem fused_improves :
    Logic.Improves (Sampling.Contract.closed (fun t => Lowering.trim t = initial)).freshOnly
      (dependent.lower (some "Empty")).body (fused.lower (some "Empty")).body (61 / 75) :=
  pair_saves.lower (dependent.lower_ok (some "Empty")) (fused.lower_ok (some "Empty"))

/-! ## Replacing a draw inside an adaptive loop

Both calls return the number of committed pairs. The caller also receives
the entire buffer, including the old suffix after an early stop.
-/

kuno sampler collectPairs (enabled : Word) (xs : RWBuffer) given 4
  returns Count(Word)
  scratch 2
where
  var i live x y
  i := 0
  live := 1
  if enabled != 0 then
    while i < len(xs) && live = 1 do
      x ← uniform(3)
      y ← uniform(x + 1)
      xs[i] := x + x + x + y
      i := i + 1
      if y = 0 then live := 0
  return Count(i)

/-- The scheduler discovers the enclosing branch, loop invariant, live
buffer index and available scratch slots from the source. -/
def collectPlan := collectPairs.optimize (fusePair collectPairs.slots.x 5)

def collectFused := collectPlan.target

/-- Bind the loop before changing its body. The cursor survives fusion,
so grouping duplicates the new body and rechecks the sampled stop flag. -/
def collectGrouped := collectPairs.optimize
  ([.find "visits" .loop] ++ fusePair collectPairs.slots.x 5 ++ [.group "visits"])

/-- Save a rank in [0,5) across the dependent second draw, the store and
the stop decision. On another visit only ranks 3 and 4 need a new x. -/
def collectCached := collectPairs.optimize [.find "visits" .loop, .recycle "visits" 5]

namespace Batch
open scoped Kuno.Lang.Slots

abbrev Code := Cmd 4 collectPairs.shape

def live : Slots collectPairs.shape := {i%0, i%1, i%2, i%3, i%4}

abbrev reference : Code := Fusion.separate i%3 i%4 3 (.add v%3 (.lit 1))
abbrev optimized (k : Nat) : Code := Fusion.fuse i%3 i%4 i%5 i%6 3 k (.add v%3 (.lit 1))

/-- One visit preserves both answers, the counter, flag, and all memory. -/
theorem optimize (k : Nat) (hk : 0 < k) (fit : 3 * k < 2 ^ 4) :
    reference ≃[live] optimized k := by
  kuno_fuse

end Batch

/-- The named programs agree on the joint law of control and all memory
for every initial store. The number of source requests is private. -/
theorem collect_closed :
    (Sampling.Contract.closed (fun _ => True)).Equivalent collectPairs collectFused :=
  collectPlan.correct

end
end Kuno.Sampling.Examples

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

/-- The exact tail probability at any depth, including depth zero. -/
theorem pending_probability (n : Nat) :
    Resolve.pending retry n 0 = (size ((next^[n]) 0) : ℝ≥0∞) / 16 ^ n := by
  have count := pending_count n 0
  rw [show size 0 = 1 from rfl, Nat.cast_one, mul_one] at count
  rw [← count, mul_comm (16 ^ n : ℝ≥0∞), ENNReal.mul_div_cancel_right (by positivity)
    (ENNReal.pow_ne_top (by simp))]

/-- After n input words, exactly the current phase width out of 16 ^ n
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
  rwa [← round.finite, row_zero, Weight.pure_bind, pending_probability] at h

/-! ## Expected words and the lower bound for deterministic prefix decoders -/

/-- Each pending transition reads exactly one independent four-bit word. -/
def words : ℝ≥0∞ :=
  costSem live body (fun _ => 1) (fun _ => 0) (.inl (0,0))

private theorem phase_work : words = Resolve.work retry (fun _ => 1) 0 := by
  have fin (p) : done p 0 ≠ ∞ := ENNReal.div_ne_top (by simp)
    (by exact_mod_cast (Nat.mul_pos (pos p) (by decide : 0 < 16)).ne')
  have mean (p) : Weight.expectation (row p) (fun _ => 1) = 1 := by
    rw [Weight.expectation_const, round.rows p, one_mul]
  simpa only [words, row_zero, Weight.expectation_pure] using
    round.work 0 fin (fun _ => 1) (fun _ => 1) mean 0

/-- Solve one recurrence per conditional phase. The bound by two
prevents an infinite tail from carrying unaccounted credit. -/
theorem expected_words : words = 1723 / 1365 := by
  let V (p : Phase) : ℝ≥0∞ := (#[1723/1365, 1432/1365, 4288/4095, 1544/1365] :
    Array ℝ≥0∞)[p.val]'(by simp)
  have bound (p : Phase) : V p ≤ 2 := by
    fin_cases p <;> norm_num [V] <;> rw [ENNReal.div_le_iff (by norm_num) (by simp)] <;> norm_num
  have step (p : Phase) : 1 + Weight.expectation (retry p) V = V p := by
    rw [retry, Weight.expectation_smul, Weight.expectation_pure]
    fin_cases p <;> norm_num [V, size, next]
    all_goals
      apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
      simp (disch := finiteness) [ENNReal.toReal_add]
      norm_num
  exact phase_work.trans (progress.work_eq (fun _ => 1) V 2 (by simp) bound step 0)

/-- Completed prefixes are irrevocable. A deterministic decoder with
no initial entropy has exactly 16 ^ n equiprobable prefixes at depth n.
Its completed mass for each label must fit under the final target law. -/
def SoundPrefix {n : Nat} (d : Fin (16 ^ n) → Option Label) : Prop :=
  ∀ j, pushforward d (Kuno.uniform (16 ^ n)) (some j) ≤ target 0 j

private theorem residue (n : Nat) (j : Label) :
    16 ^ n * numerator 0 j % 18 = numerator ((next^[n]) 0) j := by
  induction n with
  | zero => fin_cases j <;> decide
  | succ n ih =>
    have step (p : Phase) : 16 * numerator p j % 18 = numerator (next p) j := by
      fin_cases p <;> fin_cases j <;> decide
    rw [pow_succ', mul_assoc, ← Nat.mul_mod_mod, ih, Function.iterate_succ_apply', step]

private theorem prefix_count {n : Nat} (d : Fin (16 ^ n) → Option Label) (j : Option Label) :
    pushforward d (Kuno.uniform (16 ^ n)) j =
      ((Finset.univ.filter (fun i => d i = j)).card : ℝ≥0∞) / 16 ^ n := by
  rw [pushforward, Weight.bind_apply, tsum_fintype]
  simp only [Weight.pure_apply, Kuno.uniform, eq_comm (a := j), mul_ite, mul_one, mul_zero,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, Nat.cast_pow,
    Nat.cast_ofNat]

/-- At every depth the decoder leaves the least possible pending mass.
The competing decision tree may use arbitrary memory and computation. -/
theorem prefix_optimal (n : Nat) (d : Fin (16 ^ n) → Option Label) (sound : SoundPrefix d) :
    Resolve.pending retry n 0 ≤ pushforward d (Kuno.uniform (16 ^ n)) none := by
  let hits (j : Option Label) := (Finset.univ.filter (fun i => d i = j)).card
  let p := (next^[n]) 0
  have all : hits none + ∑ j : Label, hits (some j) = 16 ^ n := by
    have parts : ∑ j : Option Label, hits j = 16 ^ n := by
      simpa using Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ d
    rw [Fintype.sum_option] at parts
    exact parts
  have quota (j : Label) : 18 * hits (some j) + numerator p j ≤ 16 ^ n * numerator 0 j := by
    have cap := sound j
    rw [prefix_count, target, show (18 * size 0 : Nat) = 18 from rfl, Nat.cast_ofNat,
      ENNReal.le_div_iff_mul_le (.inl (by norm_num)) (.inl (by simp)), mul_comm,
      div_eq_mul_inv, ← mul_assoc, ← div_eq_mul_inv,
      ENNReal.div_le_iff (by positivity) (ENNReal.pow_ne_top (by simp)),
      mul_comm (numerator 0 j : ℝ≥0∞)] at cap
    have le : 18 * hits (some j) ≤ 16 ^ n * numerator 0 j := by exact_mod_cast cap
    have eq := Nat.div_add_mod (16 ^ n * numerator 0 j) 18
    rw [residue] at eq
    have small : numerator p j < 18 := by
      unfold p
      rw [← residue]
      exact Nat.mod_lt _ (by decide)
    change 18 * _ + numerator p j = _ at eq
    omega
  have sum (q : Phase) : ∑ j : Label, numerator q j = 18 * size q := by fin_cases q <;> decide
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun j _ => quota j)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum, ← Finset.mul_sum, sum,
    show size 0 = 1 from rfl, mul_one, mul_comm (16 ^ n)] at bound
  have best : size p ≤ hits none := by omega
  rw [prefix_count, pending_probability]
  exact ENNReal.div_le_div_right (Nat.cast_le.mpr best) _

/-- Sum the prefix bounds to compare expected consumption. Even
inconsistent choices of a different valid decoder at every depth
cannot improve the bound. -/
theorem optimal (d : (n : Nat) → Fin (16 ^ n) → Option Label)
    (sound : ∀ n, SoundPrefix (d n)) :
    words ≤ ∑' n, pushforward (d n) (Kuno.uniform (16 ^ n)) none := by
  rw [phase_work, Resolve.work_unit]
  exact tsum_le_tsum fun n => prefix_optimal n (d n) (sound n)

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

/-- The exact marginal benefit over factor-five fusion in the same
four-bit model. No claim about machine time is needed. -/
theorem saving :
    words + 272 / 20475 = fused.words initial ∧
    words + 677 / 819 = Examples.dependent.words initial := by
  rw [expected_words, fused_words, dependent_words]
  constructor <;>
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp <;>
    simp (disch := finiteness) [ENNReal.toReal_add] <;> norm_num

end
end Kuno.Sampling.Digits
