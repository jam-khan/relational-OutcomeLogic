import Kuno.Compiler.Emit
import Kraken.X64.OmniSemantics
import Kraken.X64.SysV

/-! Small instruction rules, parametric in the enclosing Kraken program and layout. -/

namespace Kuno.Compiler

open Kraken (WellFormedLayout)
set_option maxHeartbeats 1000000
set_option maxRecDepth 2000

/-- A contiguous fragment occupying directive indices [i, j) in the final program. -/
def Span (p : Program) (i j : Nat) (c : Program) : Prop :=
  ∃ a b : Program, p = a ++ (c ++ b) ∧ i = a.length ∧ j = a.length + c.length

variable {p a b : Program} {i j k : Nat} {s : MachineData} {l : String}

theorem Span.cut (h : Span p i j (a ++ b)) : ∃ k, Span p i k a ∧ Span p k j b := by
  obtain ⟨u, v, rfl, rfl, rfl⟩ := h
  exact ⟨_, ⟨u, b ++ v, by simp, rfl, rfl⟩, ⟨u ++ a, v, by simp, by simp, by simp [Nat.add_assoc]⟩⟩

theorem Span.empty (h : Span p i j []) : i = j := by
  obtain ⟨_, _, _, rfl, rfl⟩ := h
  rfl

theorem Span.single {d : Directive} (h : Span p i j [d]) : p[i]? = some d ∧ j = i+1 := by
  obtain ⟨u, v, rfl, rfl, rfl⟩ := h
  exact ⟨by simp, rfl⟩

variable [wf : WellFormedLayout p] {P : MachineState → Prop}

abbrev Go (p : Program) [WellFormedLayout p] (i : Nat) (s : MachineData)
    (P : MachineState → Prop) : Prop :=
  Eventually (step1 p.toExecutable) P ⟨s, p.toExecutable.addrOf i⟩

abbrev Target (p : Program) [WellFormedLayout p] (l : String) (i : Nat) :=
  p.toExecutable.labels.label? l = some (p.toExecutable.addrOf i)

theorem Span.target (h : Span p i j (mark l)) : Target p l i := by
  apply Kraken.label?_eq_some_addrOf
  have hn := wf.unique_labels
  obtain ⟨u, v, rfl, rfl, rfl⟩ := h
  simp only [Kraken.Program.labels, mark, List.filterMap_append, List.cons_append,
    List.nil_append, List.filterMap_cons, List.nodup_append] at hn
  have hnone : u.findIdx? (·.isLabel l) = none := by
    apply List.findIdx?_eq_none_iff.mpr
    intro x hx
    cases x <;> try rfl
    simp only [Kraken.Directive.isLabel, beq_eq_false_iff_ne]
    intro he
    subst l
    exact hn.2.2 _ (List.mem_filterMap.mpr ⟨_, hx, rfl⟩) _ List.mem_cons_self rfl
  rw [List.findIdx?_append, hnone]
  simp [mark, List.findIdx?_cons, Kraken.Directive.isLabel]

theorem Span.label (h : Span p i j (mark l)) (next : Go p j s P) : Go p i s P := by
  obtain ⟨hd, rfl⟩ := h.single
  apply step_at hd
  exact next

theorem Span.jmp (h : Span p i j (jump l)) (dest : Target p l k)
    (next : Go p k s P) : Go p i s P := by
  apply step_at h.single.1
  letI := p.toExecutable.labels
  change Eventually (step1 p.toExecutable) P ⟨s, Int64.ofBitVec
    (p.toExecutable.addrOf (i+1) + (Kraken.label! l - p.toExecutable.addrOf (i+1))).toBitVec⟩
  rw [Int64.ofBitVec_toBitVec, Int64.add_sub_cancel_left, Kraken.Labels.label!_of_label? dest]
  exact next

theorem Span.jcc {cc : CondCode} (h : Span p i j (one (.jcc cc l))) (dest : Target p l k)
    (next : Go p (if cc.interp s.status then k else j) s P) : Go p i s P := by
  obtain ⟨hd, rfl⟩ := h.single
  apply step_at hd
  letI := p.toExecutable.labels
  change Kraken.Effects.All _ (if cc.interp s.status then
    .done ⟨s, Kraken.label! l⟩ else .done ⟨s, p.toExecutable.addrOf (i+1)⟩)
  rw [Kraken.Labels.label!_of_label? dest]
  split <;> rename_i hh <;> simp only [hh, ↓reduceIte] at next <;> exact next

def val (s : MachineData) (r : Reg64) : W := s.regs.get64 r
def set (s : MachineData) (r : Reg64) (v : W) : MachineData :=
  { s with regs := s.regs.set64 r v }

theorem Span.imm {x : W} (h : Span p i j (Compiler.imm x)) (next : Go p j (set s .rax x) P) :
    Go p i s P := by
  obtain ⟨hd, rfl⟩ := h.single
  apply step_at hd
  exact next

theorem Span.immRight {x : W} (h : Span p i j (one (.mov (reg .rcx) (lit x))))
    (next : Go p j (set s .rcx x) P) : Go p i s P := by
  obtain ⟨hd, rfl⟩ := h.single
  apply step_at hd
  exact next

variable {r u : Reg64} {x : W}

private theorem reg64 (rs : Reg64s) (r : Reg64) : rs.get (.low r .W64) = rs.get64 r := by
  simp [Reg64s.get, Reg.base, Reg.offset, BitVec.drop, BitVec.take]

local macro "exec_one " h:ident : tactic => `(tactic| (
  obtain ⟨hd, hj⟩ := Span.single $h
  subst_vars
  apply step_at hd
  dsimp only [ins, Directive.interp, Instr.interp, Operation.interp, reg, arg, lit,
    RegOrMem.interp, Operand.interp, MachineData.set, MachineData.setReg, ConstExpr.interp!,
    Width.bits, Width.bytes, Reg64s.set]
  simp only [reg64, Kraken.Effects.All, Int64.toBitVec_ofBitVec, BitVec.truncate,
    BitVec.setWidth_eq, Bool.false_eq_true, ↓reduceIte] ))

theorem Span.mov (h : Span p i j (one (.mov (reg r) (arg u))))
    (next : Go p j (set s r (val s u)) P) : Go p i s P := by
  exec_one h
  exact next

theorem Span.cmov {cc : CondCode}
    (h : Span p i j (one (.cmovcc cc (.low r _) (reg u))))
    (next : Go p j (set s r (if cc.interp s.status then val s u else val s r)) P) :
    Go p i s P := by
  exec_one h
  exact next

theorem Span.zero (h : Span p i j (one (.mov (reg r) (lit 0))))
    (next : Go p j (set s r 0) P) : Go p i s P := by
  obtain ⟨hd, rfl⟩ := h.single
  apply step_at hd
  exact next

def Has (m : DataMem) (a x : W) : Prop :=
  Mem.loadInt m a 8 = some (Int.ofBytes (Int.toBytes 8 x.toInt))

def write (m : DataMem) (a x : W) := Mem.storeInt m a 8 x.toInt

def offset (base : W) (i : Nat) := base + num (8*i)
def index (base idx : W) := base + idx * 8

private theorem load {a : W} {cont : W → MachineData → Effects}
    {Q : MachineState → Prop} (h : Has s.dmem a x) (next : (cont x s).All Q) :
    (s.load a .W64 cont).All Q := by
  unfold MachineData.load
  rw [Kraken.Effects.All_require_read_access]
  unfold Has at h
  simp only [Width.bytes, Width.bits, h, BitVec.ofInt_ofBytes_toBytes 64 8 rfl]
  exact next

private theorem store {a v : W} {cont : MachineData → Effects}
    {Q : MachineState → Prop} (h : Has s.dmem a x)
    (next : (cont { s with dmem := write s.dmem a v }).All Q) :
    (s.store a (w := .W64) v cont).All Q := by
  unfold MachineData.store
  rw [Kraken.Effects.All_require_write_access]
  unfold Has at h
  simp only [Width.bytes, h]
  exact next

private theorem take64 (x : W) : x.take 64 = x := by simp [BitVec.take]

local macro "addr" : tactic => `(tactic| (
  simp only [frame, indexed, AddrExpr.interp, BitVec.toAddressSize, BitVec.signed, take64,
    ConstExpr.interp!, BitVec.ofInt_add, BitVec.ofInt_mul, Width.bits, Width.bytes,
    Int.add_zero, BitVec.ofInt_toInt, Int64.toInt_ofBitVec, Int64.toInt_zero, BitVec.add_zero] ))

/-- Arithmetic and comparisons may consume a live register, an exact
literal, or an initialized word at a fixed frame offset. -/
inductive Source (s : MachineData) (src : Operand .W64) (v : W) : Prop where
  | reg (r : Reg64) (operand : src = arg r) (value : val s r = v)
  | imm (operand : src = lit v)
  | cell (n : Nat) (operand : src = .regOrMem (frame n))
      (value : Has s.dmem (offset (val s .rdi) n) v)

variable {src : Operand .W64} {v : W}

theorem Span.moveSource (h : Span p i j (one (.mov (reg r) src))) (hv : Source s src v)
    (next : Go p j (set s r v) P) : Go p i s P := by
  rcases hv with ⟨reg', rfl, rfl⟩ | ⟨rfl⟩ | ⟨n, rfl, cell⟩ <;> exec_one h
  · exact next
  · exact next
  · addr
    exact load cell next

theorem Span.addImm (h : Span p i j (one (.add (reg r) (lit v))))
    (next : ∀ f, Go p j { set s r (val s r + v) with status := f } P) : Go p i s P := by
  exec_one h
  rw [BitVec.add_comm v]
  exact next _

theorem Span.add (h : Span p i j (one (.add (reg r) src))) (hv : Source s src v)
    (next : ∀ f, Go p j { set s r (val s r + v) with status := f } P) :
    Go p i s P := by
  rcases hv with ⟨reg', rfl, rfl⟩ | ⟨rfl⟩ | ⟨n, rfl, cell⟩ <;> exec_one h
  · rw [BitVec.add_comm (s.regs.get64 reg')]
    exact next _
  · rw [BitVec.add_comm v]
    exact next _
  · addr
    apply load cell
    rw [BitVec.add_comm v]
    exact next _

theorem Span.sub (h : Span p i j (one (.sub (reg r) src))) (hv : Source s src v)
    (next : ∀ f, Go p j { set s r (val s r - v) with status := f } P) :
    Go p i s P := by
  rcases hv with ⟨reg', rfl, rfl⟩ | ⟨rfl⟩ | ⟨n, rfl, cell⟩ <;> exec_one h
  · exact next _
  · exact next _
  · addr
    apply load cell
    exact next _

theorem Span.mask (h : Span p i j (one (.and (reg r) src))) (hv : Source s src v)
    (next : ∀ f, Go p j { set s r (val s r &&& v) with status := f } P) :
    Go p i s P := by
  rcases hv with ⟨reg', rfl, rfl⟩ | ⟨rfl⟩ | ⟨n, rfl, cell⟩ <;> exec_one h
  · intro; exact next _
  · intro; exact next _
  · addr
    apply load cell
    intro
    exact next _

theorem Span.inc (h : Span p i j (one (.inc (reg .r9))))
    (next : ∀ f, Go p j { set s .r9 (val s .r9 + 1) with status := f } P) :
    Go p i s P := by
  exec_one h
  exact next _

theorem Span.ctz (h : Span p i j (one (.tzcnt .rax (reg .rax))))
    (next : ∀ f, Go p j { set s .rax (val s .rax).ctz with status := f } P) :
    Go p i s P := by
  exec_one h
  intro
  exact next _

theorem Span.mul (h : Span p i j (one (.mul (reg .rcx))))
    (next : ∀ f, let z := (val s .rax).toNat * (val s .rcx).toNat
                 Go p j { set (set s .rax (num z)) .rdx (num (z / 2 ^ 64)) with status := f } P) :
    Go p i s P := by
  exec_one h
  intro _ _ _ _
  simp only [BitVec.unsigned, ← Int.natCast_mul, Int.shiftRight_eq_div_pow,
    ← Int.natCast_ediv, BitVec.ofInt_natCast]
  exact next _

/-- A zero high word bounds the quotient by the low word. Discharge both
exception conditions in Kraken before reasoning about the two outputs. -/
theorem Span.div (h : Span p i j (one (.div (reg .rcx)))) (hi : val s .rdx = 0)
    (nz : val s .rcx ≠ 0)
    (next : ∀ f, Go p j { set (set s .rax (val s .rax / val s .rcx)) .rdx
      (val s .rax % val s .rcx) with status := f } P) : Go p i s P := by
  obtain ⟨hd, rfl⟩ := h.single
  apply step_at hd
  let a := s.regs.get (.low .rax .W64)
  let b := s.regs.get (.low .rcx .W64)
  let d := s.regs.get (.low .rdx .W64)
  let n := d.toNat * 2 ^ 64 + a.toNat
  let st := (s.setReg (.low .rax .W64) (num (n / b.toNat))).setReg
    (.low .rdx .W64) (num (n % b.toNat))
  change Kraken.Effects.All (Eventually (step1 p.toExecutable) P)
    (.require_exec_access ⟨p.toExecutable.addrOf i, p.toExecutable.addrOf (i+1)⟩
      (fun _ => if b == 0 || (num (n / b.toNat)).toNat != n / b.toNat then
        .divide_error else .undefined (fun status : StatusFlags =>
          .done ⟨{ st with status }, p.toExecutable.addrOf (i+1)⟩)))
  have hb : b = val s .rcx := reg64 _ _
  have hn : n = (val s .rax).toNat := by
    have hz : d.toNat = 0 := congrArg BitVec.toNat ((reg64 _ _).trans hi)
    simp only [n, hz, Nat.zero_mul, Nat.zero_add, a, reg64, val]
  have fit : n / b.toNat < 2 ^ 64 := hn ▸
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (val s .rax).isLt
  have nb : b ≠ 0#64 := hb ▸ nz
  have ok : (b == 0 || (num (n / b.toNat)).toNat != n / b.toNat) = false := by
    simp [nb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
  rw [ok, ite_eq_right (by decide : ¬ false = true)]
  intro f
  change Go p (i+1) { st with status := f } P
  have dq : num (n / b.toNat) = val s .rax / val s .rcx := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit, BitVec.toNat_udiv, hn, hb]
  have dr : num (n % b.toNat) = val s .rax % val s .rcx := by
    have fit' : n % b.toNat < 2 ^ 64 := by
      rw [hn]
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (val s .rax).isLt
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit', BitVec.toNat_umod, hn, hb]
  unfold st
  rw [dq, dr]
  exact next _

theorem Span.shift {n : Fin 64} (h : Span p i j (Compiler.shift n))
    (next : ∀ f, Go p j { set s .rax (val s .rax >>> n.val) with status := f } P) :
    Go p i s P := by
  exec_one h
  have hn : ∀ n : Fin 64, ((Int64.ofNat n.val).toBitVec.take 8).toNat &&& 63 = n.val :=
    by decide
  dsimp only [ShiftCountExpr.interpMasked, ShiftCountExpr.interp, ConstExpr.interp!]
  simp only [hn]
  by_cases z : n.val = 0
  · simp [z, Kraken.Effects.All] at next ⊢
    exact next s.status
  · have bound := n.isLt
    simp only [beq_eq_false_iff_ne.mpr z, Bool.false_eq_true, ↓reduceIte, bound,
      Kraken.Effects.All]
    intro
    split <;> simp only [Kraken.Effects.All] <;> intros <;> exact next _

private theorem diff (x y : W) : ((x - y) == BitVec.zero 64) = (x == y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro h
    exact (BitVec.sub_add_cancel x y).symm.trans ((congrArg (· + y) h).trans (BitVec.zero_add y))
  · rintro rfl
    simp

private theorem cf (x y : W) :
    ((x - y).unsigned != x.unsigned - y.unsigned) = x.ult y := by
  rw [BitVec.ult_eq_decide]
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne, BitVec.unsigned, decide_eq_true_eq]
  by_cases h : x.toNat < y.toNat
  · rw [BitVec.toNat_sub_of_lt (show x < y from h)]
    omega
  · rw [BitVec.toNat_sub_of_le (show y ≤ x from Nat.le_of_not_gt h)]
    omega

theorem Span.cmp (h : Span p i j (one (.cmp (reg r) (arg u))))
    (next : ∀ f : StatusFlags, f.zf = (val s r == val s u) → f.cf = (val s r).ult (val s u) →
      Go p j { s with status := f } P) : Go p i s P := by
  exec_one h
  exact next _ (diff _ _) (cf _ _)

theorem Span.compare (h : Span p i j (one (.cmp (reg r) src))) (hv : Source s src v)
    (next : ∀ f : StatusFlags, f.zf = (val s r == v) → f.cf = (val s r).ult v →
      Go p j { s with status := f } P) : Go p i s P := by
  rcases hv with ⟨reg', rfl, rfl⟩ | ⟨rfl⟩ | ⟨n, rfl, cell⟩
  · exact h.cmp next
  · exec_one h
    exact next _ (diff _ _) (cf _ _)
  · exec_one h
    addr
    apply load cell
    exact next _ (diff _ _) (cf _ _)

theorem Span.cmpZero (h : Span p i j (one (.cmp (reg r) (lit 0))))
    (next : ∀ f : StatusFlags, f.zf = (val s r == 0) →
      Go p j { s with status := f } P) : Go p i s P := by
  exec_one h
  exact next _ (diff _ _)

theorem Span.get {n : Nat} (h : Span p i j (Compiler.get r n))
    (hm : Has s.dmem (offset (val s .rdi) n) x)
    (next : Go p j (set s r x) P) : Go p i s P := by
  exec_one h
  addr
  apply load hm
  exact next

theorem Span.put {n : Nat} (h : Span p i j (Compiler.put n r))
    (hm : Has s.dmem (offset (val s .rdi) n) x)
    (next : Go p j { s with dmem := write s.dmem (offset (val s .rdi) n) (val s r) } P) :
    Go p i s P := by
  exec_one h
  addr
  apply store hm
  exact next

theorem Span.fetch {dst : Reg64} (h : Span p i j (one (.mov (reg dst) (.regOrMem (indexed r u)))))
    (hm : Has s.dmem (index (val s r) (val s u)) x)
    (next : Go p j (set s dst x) P) : Go p i s P := by
  exec_one h
  addr
  apply load hm
  exact next

theorem Span.save {v : Reg64} (h : Span p i j (one (.mov (indexed r u) (arg v))))
    (hm : Has s.dmem (index (val s r) (val s u)) x)
    (next : Go p j { s with dmem := write s.dmem (index (val s r) (val s u)) (val s v) } P) :
    Go p i s P := by
  exec_one h
  addr
  apply store hm
  exact next

theorem Span.ret {ra : Int64} (h : Span p i j (one .ret))
    (hm : Has s.dmem (val s .rsp) ra.toBitVec)
    (next : P ⟨set s .rsp (val s .rsp + 8), ra⟩) : Go p i s P := by
  exec_one h
  apply load hm
  rw [Int64.ofBitVec_toBitVec]
  exact Eventually.done _ next

end Kuno.Compiler
