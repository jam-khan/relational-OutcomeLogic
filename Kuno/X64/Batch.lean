import Kuno.X64.Mul

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Parser Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

namespace Kuno.X64

set_option maxHeartbeats 2000000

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

end Kuno.X64
