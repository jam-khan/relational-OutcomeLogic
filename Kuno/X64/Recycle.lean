import Kuno.X64.Basic

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Parser Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

namespace Kuno.X64

set_option maxHeartbeats 2000000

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

end Kuno.X64
