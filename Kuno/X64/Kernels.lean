import Kuno.Samplers.Primitives
import Kraken.X64.Parser
import Kraken.Tactics
import Kraken.X64.Sep
import Kraken.X64.OmniSemantics
import Kraken.X64.SysV

/-! # Handwritten System V x86-64 samplers -/

/-!
## Kernel listings

Keeping the input assembly in a Lean quotation makes it a tracked Lake build
input. `tests/X64Gate.lean` checks the AT&T printer and emits the listing.
-/

namespace Kuno.X64
open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Parser Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap
set_option maxHeartbeats 2000000

/-- Two tape readers, their shared exhaustion return, and the reservoir split. -/
def kernels : Program := ⸨prog|
kuno_mul:
  movq %rdx, %r9
  xorq %r8, %r8
mul_next:
  cmpq %rsi, %r8
  jae tape_end
  movq (%rdi,%r8,8), %rax
  incq %r8
  mulq %r9
  cmpq %rcx, %rax
  jb mul_next
  movq %rdx, %rax
  movq %r8, %rdx
  ret

kuno_batch:
  movq %rdx, %r9
  xorq %r10, %r10
batch_next:
  cmpq %rsi, %r10
  jae tape_end
  movq (%rdi,%r10,8), %rax
  incq %r10
  mulq %r9
  movq %rdx, %r11
  mulq %rcx
  cmpq %r8, %rax
  jb batch_next
  shlq $32, %rdx
  movq %r11, %rax
  orq %rdx, %rax
  movq %r10, %rdx
  ret

tape_end:
  movq $-1, %rax
  movq %rsi, %rdx
  ret

kuno_recycle:
  movq %rdx, %rcx
  movq %rsi, %rax
  xorq %rdx, %rdx
  divq %rcx
  subq %rdx, %rsi
  cmpq %rsi, %rdi
  jae recycled_tail
  movq %rdi, %rax
  xorq %rdx, %rdx
  divq %rcx
  movq %rax, %r8
  movq %rdx, %rax
  movq %r8, %rdx
  ret
recycled_tail:
  movq $-1, %rax
  movq %rdi, %rdx
  subq %rsi, %rdx
  ret⸩

/-! ## Machine conventions -/

section

abbrev W := 2^64
abbrev Word := BitVec 64

/-- Kraken encodes a borrow by a mismatch with unbounded integer subtraction. -/
theorem borrow (x y : Word) :
    ((x - y).unsigned != x.unsigned - y.unsigned) = decide (x.toNat < y.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne, BitVec.unsigned, decide_eq_true_eq]
  by_cases h : x.toNat < y.toNat
  · rw [BitVec.toNat_sub_of_lt (show x < y from h)]
    omega
  · rw [BitVec.toNat_sub_of_le (show y.toNat ≤ x.toNat from Nat.le_of_not_gt h)]
    omega

variable [WellFormedLayout kernels]

abbrev Reach (s : MachineData) (i : Nat) (P : MachineState → Prop) : Prop :=
  Eventually (step1 kernels.toExecutable) P ⟨s, kernels.toExecutable.addrOf i⟩

/-- State that the sampler leaves intact up to the final return. -/
structure Kept (t s : MachineData) : Prop where
  mem : s.dmem = t.dmem
  sp : s.regs.rsp = t.regs.rsp
  dir : s.df = t.df
  saved : SavedRegs t s

omit [WellFormedLayout kernels] in
theorem Kept.trans {t s u : MachineData} (a : Kept t s) (b : Kept s u) : Kept t u := by
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩ := b.saved
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩ := a.saved
  exact ⟨b.mem.trans a.mem, b.sp.trans a.sp, b.dir.trans a.dir,
    b₁.trans a₁, b₂.trans a₂, b₃.trans a₃, b₄.trans a₄, b₅.trans a₅, b₆.trans a₆⟩

/-- Two-word SysV return. RAX carries the sample or UINT64_MAX.
RDX is the cursor for a tape or the remaining value for a reservoir. -/
def returns (R : Mem 64 → Prop) (ra : Int64) (r : Answer) (t s : MachineData) : Prop :=
  SysV.Ret 0 R ra t s ∧ s.dmem = t.dmem ∧
    s.regs.rax.toNat = r.1.getD (W - 1) ∧ s.regs.rdx.toNat = r.2

abbrev goal (R : Mem 64 → Prop) (ra : Int64) (r : Answer) (t : MachineData)
    (st : MachineState) : Prop := st.pc = ra ∧ returns R ra r t st.data

variable {R : Mem 64 → Prop} {ra : Int64} {t s : MachineData}

/-- Discharge the five return sites using the caller's original stack cell. -/
theorem finish {r : Answer} {pc : Nat}
    (loc : pc = 13 ∨ pc = 35 ∨ pc = 50 ∨ pc = 55 ∨ pc = 31)
    (call : SysV.Call 0 R ra t) (keep : Kept t s)
    (out : s.regs.rax.toNat = r.1.getD (W - 1)) (aux : s.regs.rdx.toNat = r.2) :
    Reach s pc (goal R ra r t) := by
  obtain ⟨-, hdf, hm⟩ := call
  rw [← keep.mem, ← keep.sp] at hm
  unfold Reach
  rcases loc with rfl | rfl | rfl | rfl | rfl
  all_goals
    sym => kstep 1; tactic =>
    refine Eventually.done _ ⟨?_, ⟨?_, keep.dir.trans hdf, keep.saved, ?_⟩, keep.mem, out, aux⟩
    · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
    · simp (config := { zetaDelta := true }) [keep.sp]
    · rw [← keep.sp]
      exact Owned.intro hm (Int.toBytes_length _ _)

end

/-! ## Multiply-high rejection -/

section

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

end

/-! ## Product-range batching -/

section

private theorem fit_high (a b : Word) :
    (a.toNat * b.toNat / W) % W = a.toNat * b.toNat / W := by
  apply Nat.mod_eq_of_lt
  apply (Nat.div_lt_iff_lt_mul (by decide : 0 < W)).2
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt a.isLt))
    (Nat.mul_lt_mul_of_pos_left b.isLt (by decide : 0 < W))

variable [WellFormedLayout kernels]

/-- SysV packs the first result in the low lane and the second in the high lane. -/
def pack (i j : Nat) : Nat :=
  (BitVec.ofNat 64 i ||| (BitVec.ofNat 64 j <<< 32)).toNat

omit [WellFormedLayout kernels] in
/-- The two lanes are recoverable and the sentinel cannot encode a valid pair. -/
theorem pack_spec {i j : Nat} (hi : i < 2^32 - 1) (hj : j < 2^32 - 1) :
    pack i j % 2^32 = i ∧ pack i j / 2^32 = j ∧ pack i j < W - 1 := by
  have fit : j <<< 32 < 2^64 := by rw [Nat.shiftLeft_eq]; omega
  have eq : pack i j = 2^32 * j + i := by
    unfold pack
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2^64), Nat.mod_eq_of_lt (by omega : j < 2^64),
      Nat.mod_eq_of_lt fit, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (by omega : i < 2^32),
      Nat.shiftLeft_eq, Nat.mul_comm j]
  have lt : i < 2^32 := by omega
  rw [eq, Nat.mul_add_mod, Nat.mod_eq_of_lt lt, Nat.mul_add_div (by decide : 0 < 2^32),
    Nat.div_eq_of_lt lt, Nat.add_zero]
  unfold W
  exact ⟨rfl, rfl, by omega⟩

private theorem guard_batch (s : MachineData) (P : MachineState → Prop)
    (k : ∀ status, Reach { s with status }
      (if s.regs.r10.toNat < s.regs.rsi.toNat then 20 else 32) P) :
    Reach s 17 P := by
  unfold Reach
  sym => kstep 2; tactic =>
  rename_i v status
  have he : v = s.regs.r10.toBitVec - s.regs.rsi.toBitVec := by grind
  specialize k status
  simp only [he, borrow, UInt64.toNat_toBitVec, Bool.not_eq_true', decide_eq_false_iff_not]
  by_cases h : s.regs.r10.toNat < s.regs.rsi.toNat <;> simp [h] at k ⊢ <;> exact k

private theorem batch_step (s : MachineData) (x : Word) (Rsrc : Mem 64 → Prop) (P : MachineState → Prop)
    (hs : s.dmem =⋆ Eq ((Int.toBytes 8 x.toInt).At
      (s.regs.rdi.toBitVec + s.regs.r10.toBitVec * 8#64)) ⋆ Rsrc)
    (k : ∀ t : MachineData, Kept s t → t.regs.rdi = s.regs.rdi → t.regs.rsi = s.regs.rsi →
      t.regs.r9 = s.regs.r9 → t.regs.rcx = s.regs.rcx →
      t.regs.r8 = s.regs.r8 →
      t.regs.r10.toNat = (s.regs.r10.toNat + 1) % W →
      t.regs.r11.toNat = x.toNat * s.regs.r9.toNat / W →
      t.regs.rdx.toNat = x.toNat * s.regs.r9.toNat % W * s.regs.rcx.toNat / W →
      Reach t (if x.toNat * s.regs.r9.toNat % W * s.regs.rcx.toNat % W < s.regs.r8.toNat
        then 17 else 27) P) :
    Reach s 20 P := by
  unfold Reach
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [BitVec.ofInt_mul]; exact hs
  case h_len => exact Int.toBytes_length 8 _
  kstep 6
  tactic =>
  rename_i t _ _ _ _ v status
  have he : v = t.regs.rax.toBitVec - t.regs.r8.toBitVec := by grind
  have width : (Width.W64 == Width.W8) = false := by decide
  have hlo : t.regs.rax.toBitVec = x * s.regs.r9.toBitVec * s.regs.rcx.toBitVec := by
    simp (config := { zetaDelta := true }) only [width, Bool.false_eq_true, ↓reduceIte,
      BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have hi : t.regs.r11.toNat = x.toNat * s.regs.r9.toNat / W := by
    simp (config := { zetaDelta := true }) only [width, Bool.false_eq_true, ↓reduceIte,
      BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.unsigned, ← Int.natCast_mul, Int.shiftRight_eq_div_pow,
      ← Int.natCast_ediv, BitVec.ofInt_natCast]
    exact fit_high x s.regs.r9.toBitVec
  have hi' : t.regs.rdx.toNat = x.toNat * s.regs.r9.toNat % W * s.regs.rcx.toNat / W := by
    simp (config := { zetaDelta := true }) only [width, Bool.false_eq_true, ↓reduceIte,
      BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.unsigned, ← Int.natCast_mul, Int.shiftRight_eq_div_pow,
      ← Int.natCast_ediv, BitVec.ofInt_natCast]
    have fit := fit_high (x * s.regs.r9.toBitVec) s.regs.rcx.toBitVec
    rw [BitVec.toNat_mul] at fit
    exact fit
  have inc : t.regs.r10.toNat = (s.regs.r10.toNat + 1) % W := by
    simp (config := { zetaDelta := true }) [width, BitVec.toNat_add, W]
    rfl
  specialize k { t with status } ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl rfl rfl rfl rfl inc hi hi'
  simp only [he, borrow, hlo, BitVec.toNat_mul, UInt64.toNat_toBitVec, decide_eq_true_eq]
  rw [show t.regs.r8 = s.regs.r8 from rfl]
  by_cases h : x.toNat * s.regs.r9.toNat % (2^64) * s.regs.rcx.toNat % (2^64) <
      s.regs.r8.toNat <;> simp only [h, ↓reduceIte] at k ⊢ <;> exact k

variable {R : Mem 64 → Prop} {ra : Int64} {t s : MachineData}

private theorem packed (hc : SysV.Call 0 R ra t) (keep : Kept t s) :
    Reach s 27 (goal R ra (some (pack s.regs.r11.toNat s.regs.rdx.toNat), s.regs.r10.toNat) t) := by
  unfold Reach
  sym => kstep 1; tactic =>
  rename_i count
  have shift : count = 32 := by rfl
  simp only [shift, show (32 == 0) = false from rfl, show (32 == 1) = false from rfl,
    Bool.false_eq_true, ite_eq_left (by decide : 32 < 64), ↓reduceIte]
  sym => kstep 3; tactic =>
  refine finish (pc := 31) (by decide) hc ⟨keep.mem, keep.sp, keep.dir, keep.saved⟩ ?_ ?_
  · change _ = pack s.regs.r11.toNat s.regs.rdx.toNat
    simp (config := { zetaDelta := true }) only [pack, ← UInt64.toNat_toBitVec,
      Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · simp (config := { zetaDelta := true })

/-- Encode a product-bound result in two lanes, keeping its cursor. -/
def packRank (b : Nat) (r : Answer) : Answer :=
  (r.1.map (fun k => pack (k / b) (k % b)), r.2)

omit [WellFormedLayout kernels] in
private theorem unpack_cons (a b i : Nat) (hb : 0 < b) (x : Fin W) (xs : List (Fin W)) :
    packRank b (scan (a * b) i (x :: xs)) =
      match batchTrial W a b x.val with
      | none => packRank b (scan (a * b) (i+1) xs)
      | some (j,k) => (some (pack j k), i+1) := by
  rw [scan, batch_trial (by decide : 0 < W) hb]
  cases trial W (a * b) x.val <;> rfl

private theorem batch_loop (hc : SysV.Call 0 R ra t) (a b i : Nat) (hb : 0 < b)
    (xs : List (Fin W)) (keep : Kept t s) (buf : Readable s.dmem s.regs.rdi.toBitVec i xs)
    (len : s.regs.rsi.toNat = i + xs.length) (cur : s.regs.r10.toNat = i)
    (left : s.regs.r9.toNat = a) (right : s.regs.rcx.toNat = b)
    (threshold : s.regs.r8.toNat = W % (a * b)) :
    Reach s 17 (goal R ra (packRank b (scan (a * b) i xs)) t) := by
  induction xs generalizing s i with
  | nil =>
    apply guard_batch
    intro flags
    simp only [List.length_nil, Nat.add_zero] at len
    rw [cur, len, ite_eq_right (Nat.lt_irrefl _), scan]
    exact len ▸ exhausted (s := {s with status := flags}) hc
      ⟨keep.mem, keep.sp, keep.dir, keep.saved⟩
  | cons x xs ih =>
    have lim : s.regs.rsi.toNat < W := s.regs.rsi.toBitVec.isLt
    simp only [List.length_cons] at len
    have lt : s.regs.r10.toNat < s.regs.rsi.toNat := by omega
    obtain ⟨⟨F, load⟩, rest⟩ := buf
    rw [← cur, ← UInt64.toNat_toBitVec, BitVec.ofNat_toNat] at load
    apply guard_batch
    intro flags
    rw [ite_eq_left lt]
    apply batch_step {s with status := flags} (BitVec.ofNat 64 x.val) F _ load
    intro u frame base size r9 rcx r8 inc j k
    dsimp only at base size r9 rcx r8 inc j k ⊢
    have next : u.regs.r10.toNat = i + 1 := by
      simp only [inc, cur, Nat.mod_eq_of_lt (by omega : i + 1 < W)]
    have frame' := keep.trans (s := s)
      ⟨frame.mem, frame.sp, frame.dir, frame.saved⟩
    rw [unpack_cons a b i hb]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt, left, right, threshold] at j k ⊢
    by_cases h : x.val * a % W * b % W < W % (a * b)
    · simp only [batchTrial, ite_eq_left h]
      refine ih (i + 1) frame' ?_ ?_ next ?_ ?_ ?_
      · rw [frame.mem, base]
        exact rest
      · rw [size]
        omega
      · rw [r9, left]
      · rw [rcx, right]
      · rw [r8, threshold]
    · simp only [batchTrial, ite_eq_right h]
      have result := packed hc frame'
      rw [j, k, next] at result
      exact result

def BatchInput (a b : Nat) (xs : List (Fin W)) (t : MachineData) : Prop :=
  0 < a ∧ a < 2^32 ∧ 0 < b ∧ b < 2^32 ∧ t.regs.rdx.toNat = a ∧ t.regs.rcx.toNat = b ∧
  t.regs.r8.toNat = W % (a * b) ∧ t.regs.rsi.toNat = xs.length ∧
  t.regs.rdi.toNat + 8 * xs.length ≤ W ∧ Readable t.dmem t.regs.rdi.toBitVec 0 xs

/-- Two chained multiply-high instructions implement a single product-bound scan. -/
theorem batch_correct (a b : Nat) (xs : List (Fin W)) (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec kernels (some "kuno_batch") ra
      (fun t => SysV.Call 0 R ra t ∧ BatchInput a b xs t)
      (returns R ra (packRank b (scan (a * b) 0 xs))) := by
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨hc, -, -, hb, -, h₁, h₂, hr, len, -, buf⟩
  sym => kstep 2; tactic =>
  refine batch_loop hc a b 0 hb xs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ buf
    ?_ ?_ ?_ h₂ hr
  · simpa using len
  · simp (config := { zetaDelta := true })
  · simpa (config := { zetaDelta := true }) using h₁

end

/-! ## Reservoir splitting -/

section

private def divRc : Directive := .instr (.regular .W64 .W64 (.div (.reg (.low .rcx .W64))))

private theorem div_interp [Kraken.Labels] (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) :
    divRc.interp s p next jmp =
      .require_exec_access p (fun _ =>
        let a := s.regs.get (.low .rax .W64)
        let b := s.regs.get (.low .rcx .W64)
        let d := s.regs.get (.low .rdx .W64)
        let num := d.toNat * W + a.toNat
        let st := (s.setReg (.low .rax .W64) (BitVec.ofNat 64 (num / b.toNat))).setReg
          (.low .rdx .W64) (BitVec.ofNat 64 (num % b.toNat))
        if b == 0 || (BitVec.ofNat 64 (num / b.toNat)).toNat != num / b.toNat then
          .divide_error else .undefined (fun status : StatusFlags => next {st with status})) := rfl

private theorem after_div (s : MachineData) (flags : StatusFlags) (q r : Nat)
    (pq : q < W) (pr : r < W) (P : MachineData → Prop)
    (k : ∀ u, Kept s u → u.regs.rdi = s.regs.rdi → u.regs.rsi = s.regs.rsi →
      u.regs.rcx = s.regs.rcx → u.regs.rax.toNat = q → u.regs.rdx.toNat = r → P u) :
    let st := (s.setReg (.low .rax .W64) (BitVec.ofNat 64 q)).setReg
      (.low .rdx .W64) (BitVec.ofNat 64 r)
    P {st with status := flags} := by
  refine k _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl ?_ ?_
  · exact Nat.mod_eq_of_lt pq
  · exact Nat.mod_eq_of_lt pr

variable [WellFormedLayout kernels]

/-- Division with zero high word cannot overflow. The explicit reduction also
keeps the zero-divisor and quotient-width checks visible in this proof. -/
private theorem divide {pc : Nat}
    (loc : pc = 40 ∨ pc = 46) (s : MachineData) (P : MachineState → Prop) (hn : 0 < s.regs.rcx.toNat)
    (hz : s.regs.rdx.toNat = 0)
    (k : ∀ u : MachineData, Kept s u → u.regs.rdi = s.regs.rdi → u.regs.rsi = s.regs.rsi →
      u.regs.rcx = s.regs.rcx → u.regs.rax.toNat = s.regs.rax.toNat / s.regs.rcx.toNat →
      u.regs.rdx.toNat = s.regs.rax.toNat % s.regs.rcx.toNat → Reach u (pc + 1) P) :
    Reach s pc P := by
  unfold Reach
  have hd : kernels[pc]? = some divRc := by rcases loc with rfl | rfl <;> rfl
  apply step_at hd
  rw [@div_interp kernels.toExecutable.labels]
  let a := s.regs.get (.low .rax .W64)
  let b := s.regs.get (.low .rcx .W64)
  let d := s.regs.get (.low .rdx .W64)
  let num := d.toNat * W + a.toNat
  let st := (s.setReg (.low .rax .W64) (BitVec.ofNat 64 (num / b.toNat))).setReg
    (.low .rdx .W64) (BitVec.ofNat 64 (num % b.toNat))
  change Kraken.Effects.All (Eventually (step1 kernels.toExecutable) P)
    (.require_exec_access ⟨kernels.toExecutable.addrOf pc, kernels.toExecutable.addrOf (pc+1)⟩
    (fun _ => if b == 0 || (BitVec.ofNat 64 (num / b.toNat)).toNat != num / b.toNat then
      .divide_error else .undefined (fun status : StatusFlags =>
        .done ⟨{st with status}, kernels.toExecutable.addrOf (pc + 1)⟩)))
  have bval : b = s.regs.rcx.toBitVec := by
    simp [b, Reg64s.get, Reg64s.get64, Reg.base, Reg.offset, Width.bits,
      BitVec.drop, BitVec.take]
  have aval : a = s.regs.rax.toBitVec := by
    simp [a, Reg64s.get, Reg64s.get64, Reg.base, Reg.offset, Width.bits,
      BitVec.drop, BitVec.take]
  have dval : d = s.regs.rdx.toBitVec := by
    simp [d, Reg64s.get, Reg64s.get64, Reg.base, Reg.offset, Width.bits,
      BitVec.drop, BitVec.take]
  have numval : num = s.regs.rax.toNat := by simp [num, aval, dval, hz]
  have nz : b ≠ 0#64 := by
    intro he
    have := congrArg BitVec.toNat he
    simp [bval] at this
    omega
  have fit : num / b.toNat < W := by
    rw [numval]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) s.regs.rax.toBitVec.isLt
  have cond : (b == 0 || (BitVec.ofNat 64 (num / b.toNat)).toNat != num / b.toNat) = false := by
    simp [nz, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
  rw [cond, ite_eq_right (by decide : ¬ false = true)]
  intro flags
  change Reach {st with status := flags} (pc + 1) P
  have rfit : num % b.toNat < W := by
    rw [numval]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) s.regs.rax.toBitVec.isLt
  refine after_div s flags _ _ fit rfit (fun u => Reach u (pc+1) P) ?_
  rw [numval, bval, UInt64.toNat_toBitVec]
  exact k

variable {R : Mem 64 → Prop} {ra : Int64} {t s : MachineData}

private theorem tail (hc : SysV.Call 0 R ra t) (keep : Kept t s)
    (h : s.regs.rsi.toNat ≤ s.regs.rdi.toNat) :
    Reach s 51 (goal R ra (none, s.regs.rdi.toNat - s.regs.rsi.toNat) t) := by
  unfold Reach
  sym => kstep 3; tactic =>
  refine finish (pc := 55) (by decide) hc ⟨keep.mem, keep.sp, keep.dir, keep.saved⟩ rfl ?_
  simp (config := { zetaDelta := true })
  exact BitVec.toNat_sub_of_le (show s.regs.rsi.toBitVec ≤ s.regs.rdi.toBitVec from h)

private theorem success (hc : SysV.Call 0 R ra t) (keep : Kept t s)
    (hn : 0 < s.regs.rcx.toNat) :
    Reach s 44 (goal R ra (some (s.regs.rdi.toNat % s.regs.rcx.toNat),
      s.regs.rdi.toNat / s.regs.rcx.toNat) t) := by
  unfold Reach
  sym => kstep 2; tactic =>
  refine divide (pc := 46) (by decide) _ _ hn ?_ ?_
  · simp (config := { zetaDelta := true })
  intro u frame _ _ _ q r
  unfold Reach
  sym => kstep 3; tactic =>
  have f := keep.trans (u := u) ⟨frame.mem, frame.sp, frame.dir, frame.saved⟩
  refine finish (pc := 50) (by decide) hc ⟨f.mem, f.sp, f.dir, f.saved⟩ ?_ ?_
  · simpa (config := { zetaDelta := true }) using r
  · simpa (config := { zetaDelta := true }) using q

private theorem branch (hc : SysV.Call 0 R ra t) (keep : Kept t s)
    (hn : 0 < s.regs.rcx.toNat)
    (rem : s.regs.rdx.toNat = s.regs.rsi.toNat % s.regs.rcx.toNat) :
    Reach s 41 (goal R ra (recycle s.regs.rsi.toNat s.regs.rcx.toNat s.regs.rdi.toNat) t) := by
  unfold Reach
  sym => kstep 3; tactic =>
  rename_i cut _ v flags
  have hc' : cut = s.regs.rsi.toBitVec - s.regs.rdx.toBitVec := by grind
  have hv : v = s.regs.rdi.toBitVec - cut := by grind
  have le : s.regs.rdx.toNat ≤ s.regs.rsi.toNat := by rw [rem]; exact Nat.mod_le _ _
  have size : cut.toNat = s.regs.rsi.toNat - s.regs.rsi.toNat % s.regs.rcx.toNat := by
    rw [hc', BitVec.toNat_sub_of_le (show s.regs.rdx.toBitVec ≤ s.regs.rsi.toBitVec from le),
      UInt64.toNat_toBitVec, UInt64.toNat_toBitVec, rem]
  let u : MachineData := {s with regs := {s.regs with rsi := ⟨cut⟩}, status := flags}
  have f : Kept t u := ⟨keep.mem, keep.sp, keep.dir, keep.saved⟩
  have he : BitVec.ofNat 64 (BitVec.ofNat 64 cut.toNat).toNat = cut := by simp
  simp only [hv, he, borrow, UInt64.toNat_toBitVec, Bool.not_eq_true', decide_eq_false_iff_not,
    recycle, ← size]
  by_cases h : s.regs.rdi.toNat < cut.toNat
  · simp only [h, not_true_eq_false, ↓reduceIte]
    exact success hc f hn
  · simp only [h, not_false_eq_true, ↓reduceIte]
    exact tail hc f (Nat.le_of_not_gt h)

/-- Both divisions are safe, including when the reservoir is too small to
produce any sample. Rejection returns the offset within the discarded tail. -/
theorem recycle_correct (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec kernels (some "kuno_recycle") ra
      (fun t => SysV.Call 0 R ra t ∧ 0 < t.regs.rdx.toNat ∧ t.regs.rdi.toNat < t.regs.rsi.toNat)
      (fun t => returns R ra (recycle t.regs.rsi.toNat t.regs.rdx.toNat t.regs.rdi.toNat) t) := by
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨hc, hn, -⟩
  sym => kstep 3; tactic =>
  refine divide (pc := 40) (by decide) _ _ ?_ ?_ ?_
  · simpa (config := { zetaDelta := true }) using hn
  · simp (config := { zetaDelta := true })
  intro u frame a b c _ rem
  simp (config := { zetaDelta := true }) at a b c rem
  have f : Kept t u := ⟨frame.mem, frame.sp, frame.dir, frame.saved⟩
  have result := branch hc f (by rwa [c]) (by rwa [b, c])
  rw [a, b, c] at result
  exact result

end

end Kuno.X64
