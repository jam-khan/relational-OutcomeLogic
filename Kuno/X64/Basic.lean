import Kuno.Tape
import Kuno.X64.Program
import Kraken.Tactics
import Kraken.X64.Parser
import Kraken.X64.Sep
import Kraken.X64.OmniSemantics
import Kraken.X64.SysV

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Parser Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

namespace Kuno.X64

set_option maxHeartbeats 2000000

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

end Kuno.X64
