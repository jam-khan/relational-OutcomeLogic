import Kuno.X64.Basic

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Parser Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

namespace Kuno.X64

set_option maxHeartbeats 2000000

/-- A caller can compute the threshold by unsigned negation and remainder. -/
theorem threshold_eq (n : Word) (hn : 0 < n.toNat) :
    (-n).toNat % n.toNat = W % n.toNat := by
  have fit : W - n.toNat < W := by unfold W; omega
  rw [BitVec.toNat_neg, Nat.mod_eq_of_lt fit]
  have lt : n.toNat < W := n.isLt
  have eq := Nat.add_mod_right (W - n.toNat) n.toNat
  rw [Nat.sub_add_cancel (Nat.le_of_lt lt)] at eq
  exact eq.symm

/-- Each remaining word can be read in little-endian order with its own frame.
No store occurs, so the load frame need not be reconstructed on each retry. -/
def Readable (m : Mem 64) (base : Word) : Nat → List (Fin W) → Prop
  | _, [] => True
  | i, x :: xs =>
    (∃ F, m =⋆ Eq ((Int.toBytes 8 (BitVec.ofNat 64 x.val).toInt).At
      (base + BitVec.ofNat 64 i * 8#64)) ⋆ F) ∧ Readable m base (i + 1) xs

variable [WellFormedLayout kernels]

private theorem guard_mul (s : MachineData) (P : MachineState → Prop)
    (k : ∀ status, Reach { s with status }
      (if s.regs.r8.toNat < s.regs.rsi.toNat then 6 else 32) P) :
    Reach s 3 P := by
  unfold Reach
  sym => kstep 2; tactic =>
  rename_i v status
  have he : v = s.regs.r8.toBitVec - s.regs.rsi.toBitVec := by grind
  specialize k status
  simp only [he, borrow, UInt64.toNat_toBitVec, Bool.not_eq_true', decide_eq_false_iff_not]
  by_cases h : s.regs.r8.toNat < s.regs.rsi.toNat <;> simp [h] at k ⊢ <;> exact k

private theorem mul_step (s : MachineData) (x : Word) (Rsrc : Mem 64 → Prop) (P : MachineState → Prop)
    (hs : s.dmem =⋆ Eq ((Int.toBytes 8 x.toInt).At
      (s.regs.rdi.toBitVec + s.regs.r8.toBitVec * 8#64)) ⋆ Rsrc)
    (k : ∀ t : MachineData, Kept s t → t.regs.rdi = s.regs.rdi → t.regs.rsi = s.regs.rsi →
      t.regs.r9 = s.regs.r9 → t.regs.rcx = s.regs.rcx →
      t.regs.r8.toNat = (s.regs.r8.toNat + 1) % W →
      t.regs.rdx.toNat = x.toNat * s.regs.r9.toNat / W →
      Reach t (if x.toNat * s.regs.r9.toNat % W < s.regs.rcx.toNat then 3 else 11) P) :
    Reach s 6 P := by
  unfold Reach
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [BitVec.ofInt_mul]; exact hs
  case h_len => exact Int.toBytes_length 8 _
  kstep 4
  tactic =>
  rename_i t _ _ _ _ v status
  have he : v = t.regs.rax.toBitVec - t.regs.rcx.toBitVec := by grind
  have width : (Width.W64 == Width.W8) = false := by decide
  have hlo : t.regs.rax.toBitVec = x * s.regs.r9.toBitVec := by
    simp (config := { zetaDelta := true }) only [width, Bool.false_eq_true, ↓reduceIte,
      BitVec.ofInt_ofBytes_toBytes 64 8 rfl,
      Nat.shiftRight_zero, BitVec.ofNat_toNat]
    rfl
  have hi : t.regs.rdx.toNat = x.toNat * s.regs.r9.toNat / W := by
    simp (config := { zetaDelta := true }) only [width, Bool.false_eq_true, ↓reduceIte,
      BitVec.ofInt_ofBytes_toBytes 64 8 rfl,
      Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.unsigned, ← Int.natCast_mul, Int.shiftRight_eq_div_pow, ← Int.natCast_ediv,
      BitVec.ofInt_natCast]
    change (x.toNat * s.regs.r9.toNat / W) % W = _
    apply Nat.mod_eq_of_lt
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < W)).2
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt x.isLt))
      (Nat.mul_lt_mul_of_pos_left s.regs.r9.toBitVec.isLt (by decide : 0 < W))
  have inc : t.regs.r8.toNat = (s.regs.r8.toNat + 1) % W := by
    simp (config := { zetaDelta := true }) [width, BitVec.toNat_add, W]
    rfl
  specialize k { t with status } ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl inc hi
  simp only [he, borrow, hlo, BitVec.toNat_mul, UInt64.toNat_toBitVec, decide_eq_true_eq]
  rw [show t.regs.rcx = s.regs.rcx from rfl]
  by_cases h : x.toNat * s.regs.r9.toNat % (2^64) < s.regs.rcx.toNat <;>
    simp [h] at k ⊢ <;> exact k

variable {R : Mem 64 → Prop} {ra : Int64} {t s : MachineData}

theorem exhausted (hc : SysV.Call 0 R ra t) (keep : Kept t s) :
    Reach s 32 (goal R ra (none, s.regs.rsi.toNat) t) := by
  unfold Reach
  sym => kstep 2; tactic =>
  refine finish (pc := 35) (Or.inr (Or.inl rfl)) hc ?_ ?_ ?_
  · exact ⟨keep.mem, keep.sp, keep.dir, keep.saved⟩
  · rfl
  · simp (config := { zetaDelta := true })

private theorem accepted (hc : SysV.Call 0 R ra t) (keep : Kept t s) :
    Reach s 11 (goal R ra (some s.regs.rdx.toNat, s.regs.r8.toNat) t) := by
  unfold Reach
  sym => kstep 2; tactic =>
  refine finish (pc := 13) (Or.inl rfl) hc ?_ ?_ ?_
  · exact ⟨keep.mem, keep.sp, keep.dir, keep.saved⟩
  · simp (config := { zetaDelta := true })
  · simp (config := { zetaDelta := true })

private theorem loop (hc : SysV.Call 0 R ra t) (n i : Nat) (xs : List (Fin W))
    (keep : Kept t s) (buf : Readable s.dmem s.regs.rdi.toBitVec i xs)
    (len : s.regs.rsi.toNat = i + xs.length) (cur : s.regs.r8.toNat = i)
    (bound : s.regs.r9.toNat = n) (threshold : s.regs.rcx.toNat = W % n) :
    Reach s 3 (goal R ra (scan n i xs) t) := by
  induction xs generalizing s i with
  | nil =>
    apply guard_mul
    intro flags
    simp only [List.length_nil, Nat.add_zero] at len
    rw [cur, len, ite_eq_right (Nat.lt_irrefl _), scan]
    exact len ▸ exhausted (s := {s with status := flags}) hc
      ⟨keep.mem, keep.sp, keep.dir, keep.saved⟩
  | cons x xs ih =>
    have lim : s.regs.rsi.toNat < W := s.regs.rsi.toBitVec.isLt
    simp only [List.length_cons] at len
    have lt : s.regs.r8.toNat < s.regs.rsi.toNat := by omega
    obtain ⟨⟨F, load⟩, rest⟩ := buf
    rw [← cur, ← UInt64.toNat_toBitVec, BitVec.ofNat_toNat] at load
    apply guard_mul
    intro flags
    rw [ite_eq_left lt]
    apply mul_step { s with status := flags } (BitVec.ofNat 64 x.val) F _ load
    intro u frame base size r9 rcx inc high
    dsimp only at base size r9 rcx inc high ⊢
    have next : u.regs.r8.toNat = i + 1 := by
      simp only [inc, cur, Nat.mod_eq_of_lt (by omega : i + 1 < W)]
    have frame' := keep.trans (s := s)
      ⟨frame.mem, frame.sp, frame.dir, frame.saved⟩
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt, bound, threshold] at high ⊢
    by_cases h : x.val * n % W < W % n
    · simp only [scan, trial, ite_eq_left h]
      apply ih (i + 1) frame' _ _ next
      · exact congrArg UInt64.toNat r9 |>.trans bound
      · exact congrArg UInt64.toNat rcx |>.trans threshold
      · rw [frame.mem, base]
        exact rest
      · rw [size]
        omega
    · simp only [scan, trial, ite_eq_right h]
      have result := accepted hc frame'
      rw [high, next] at result
      exact result

/-- All input words lie in a contiguous, non-wrapping address range. -/
def Input (n : Nat) (xs : List (Fin W)) (t : MachineData) : Prop :=
  0 < n ∧ t.regs.rdx.toNat = n ∧ t.regs.rcx.toNat = W % n ∧
  t.regs.rsi.toNat = xs.length ∧ t.regs.rdi.toNat + 8 * xs.length ≤ W ∧
  Readable t.dmem t.regs.rdi.toBitVec 0 xs

/-- Multiply-high rejection, including arbitrarily many retries and exhaustion. -/
theorem mul_correct (n : Nat) (xs : List (Fin W)) (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec kernels (some "kuno_mul") ra
      (fun t => SysV.Call 0 R ra t ∧ Input n xs t)
      (returns R ra (scan n 0 xs)) := by
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨hc, -, hn, hr, len, -, buf⟩
  sym => kstep 2; tactic =>
  refine loop hc n 0 xs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ buf ?_ ?_ ?_ hr
  · simpa using len
  · simp (config := { zetaDelta := true })
  · simpa (config := { zetaDelta := true }) using hn

end Kuno.X64
