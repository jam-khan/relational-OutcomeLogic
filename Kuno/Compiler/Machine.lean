import Kuno.Compiler.Emit
import Kraken.X64.OmniSemantics
import Kraken.X64.SysV

/-! # Machine model for compiled programs -/

/-!
## Instruction rules

Small instruction rules, parametric in the enclosing Kraken program and layout.
-/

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

theorem Span.mul (h : Span p i j (one (.mul (reg r))))
    (next : ∀ f, let z := (val s .rax).toNat * (val s r).toNat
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

/-!
## Byte memory and the frame invariant

Distinct live cells must have disjoint byte footprints, including the return
address. This is a condition on concrete addresses after all 64-bit arithmetic.
Only slots, outputs, temporaries and writable array elements can change.
-/

namespace Kuno.Compiler
open Lang Std.ExtHashMap

set_option maxHeartbeats 600000

variable {g : Shape} {m : DataMem} {a x y : W}

theorem written (m : DataMem) (a x : W) : Has (write m a x) a x := by
  let bs := Int.toBytes 8 x.toInt
  have len : bs.length = 8 := Int.toBytes_length _ _
  have eq : (List.range 8).map (fun i => (write m a x).get? (a + num i)) = bs.map some := by
    apply List.ext_getElem
    · simp [len]
    intro i hi hj
    have lt : i < 8 := by simpa using hi
    have h := get?_At_idx bs a i (by omega) (by omega)
    rw [get?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h
    simp only [List.getElem_map, List.getElem_range, write, Mem.storeInt, Mem.storeBytes,
      get?_eq_getElem?, union_eq, getElem?_union]
    rw [show (Int.toBytes 8 x.toInt).At a = bs.At a from rfl, h, Option.some_or]
  unfold Has Mem.loadInt Mem.loadBytes
  rw [eq]
  have ok : (bs.map some).mapM id = some bs := by
    rw [List.mapM_map]
    simpa using List.mapM_pure (m := Option) (f := id) (l := bs)
  rw [ok]
  rfl

def Covers (a b : W) := ∃ i < 8, b = a + num i

theorem untouched {b : W} (h : ¬ Covers a b) : (write m a x)[b]? = m[b]? := by
  have hn : b ∉ (Int.toBytes 8 x.toInt).At a := by
    rw [mem_At_iff, Int.toBytes_length]
    exact h
  simp only [write, Mem.storeInt, Mem.storeBytes, union_eq, getElem?_union,
    getElem?_eq_none hn, Option.none_or]

theorem Has.keep {b : W} (h : Has m b y) (apart : ∀ z, Covers b z → ¬ Covers a z) :
    Has (write m a x) b y := by
  unfold Has Mem.loadInt Mem.loadBytes at *
  have eq : (List.range 8).map (fun i => (write m a x).get? (b + num i)) =
      (List.range 8).map (fun i => m.get? (b + num i)) := by
    apply List.map_congr_left
    intro i hi
    rw [get?_eq_getElem?, get?_eq_getElem?]
    exact untouched (apart _ ⟨i, List.mem_range.mp hi, rfl⟩)
  rwa [eq]

inductive Cell (g : Shape) where
  | slot (x : Slot g)
  | len (a : Buffer g)
  | ptr (a : Buffer g)
  | elt (a : Buffer g) (i : Nat)
  | input (i : Nat)
  | out (i : Nat)
  | tmp (i : Nat)
  | ret

structure Env (g : Shape) where
  entry : MachineData
  ra : Int64
  size : Buffer g → Nat
  base : Buffer g → W
  cap : Nat

def Env.count (e : Env g) := (val e.entry .rdx).toNat

def Env.addr (e : Env g) : Cell g → W
  | .slot x => offset (val e.entry .rdi) x.val
  | .len a => offset (val e.entry .rdi) (lenPos a)
  | .ptr a => offset (val e.entry .rdi) (ptrPos a)
  | .elt a i => index (e.base a) (num i)
  | .input i => index (val e.entry .rsi) (num i)
  | .out i => offset (val e.entry .rdi) (outPos g i)
  | .tmp i => offset (val e.entry .rdi) (tmpPos g i)
  | .ret => val e.entry .rsp

def Env.live (e : Env g) : Cell g → Prop
  | .elt a i => i < e.size a
  | .input i => i < e.count
  | .out i | .tmp i => i < e.cap
  | _ => True

def writable : Cell g → Prop
  | .slot _ | .out _ | .tmp _ => True
  | .elt a _ => g.buffers.get a = .rw
  | _ => False

structure Valid (e : Env g) : Prop where
  fit : ∀ a, e.size a < 2 ^ 64
  separate : ∀ c d, e.live c → e.live d → c ≠ d →
    ∀ z, Covers (e.addr c) z → ¬ Covers (e.addr d) z
  aligned : Kraken.X64.Stack.EntryAligned e.entry
  direction : e.entry.df = false

def Framed (e : Env g) (m : DataMem) :=
  ∀ z, (∀ c, e.live c → writable c → ¬ Covers (e.addr c) z) → m[z]? = e.entry.dmem[z]?

/-- The caller sees a complete image by default. During execution only
pending scalar cells may differ, and even those must stay allocated. -/
structure Image (e : Env g) (s : State 64 g) (m : DataMem)
    (pending : Slot g → Prop := fun _ => False) (loan : Option (Loan g) := none)
    (bank : Bank g := []) : Prop where
  valid : Valid e
  frame : Framed e m
  space : ∀ c, e.live c → ∃ v, Has m (e.addr c) v
  ret : Has m (e.addr .ret) e.ra.toBitVec
  len : ∀ a, Has m (e.addr (.len a)) (num (e.size a))
  ptr : ∀ a, Has m (e.addr (.ptr a)) (e.base a)
  slot : ∀ i, ¬ pending i → Has m (e.addr (.slot i)) s.store.slot[i.val]
  size : ∀ a : Buffer g, s.store.mem[a.val].size = e.size a
  data : ∀ a : Buffer g, ∀ i, ∀ v, s.store.mem[a.val][i]? = some v →
    Has m (e.addr (.elt a i)) v
  backup : ∀ l, loan = some l →
    Has m (e.addr (.slot l.x)) (val e.entry .r12) ∧
    Has m (e.addr (.slot l.y)) (val e.entry .r13)
  kept : ∀ i r, (i, r) ∈ bank → Has m (e.addr (.slot i)) (val e.entry r.reg)
  count : s.cursor + s.tape.length = e.count
  tape : ∀ i, ∀ v, s.tape[i]? = some v → Has m (e.addr (.input (s.cursor+i))) (.ofFin v)

variable {e : Env g} {s : State 64 g} {c d : Cell g}
  {pending rest : Slot g → Prop} {loan : Option (Loan g)} {bank : Bank g}

theorem Pins.loan_ok {pin : Pins g} {l : Loan g} (h : pin.loan = some l) :
    pin.buffer = some l.buf ∧ l.x ≠ l.y ∧ pin.pending l.x ∧ pin.pending l.y := by
  unfold Pins.loan at h
  split at h <;> try contradiction
  rename_i a x y buf first second
  split at h <;> try contradiction
  rename_i ok
  cases h
  obtain ⟨wb, ne⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨buf, bne_iff_ne.mp ne, ⟨wb, .inl first⟩, wb, .inr second⟩

theorem Valid.other (h : Valid e) (hw : e.live d) (hr : e.live c)
    (diff : c ≠ d) (old : Has m (e.addr c) y) : Has (write m (e.addr d) x) (e.addr c) y :=
  old.keep (h.separate c d hr hw diff)

theorem Image.update (h : Image e s m pending loan bank) {st : Store 64 g}
    (hw : e.live d) (perm : writable d)
    (apart : ∀ l, loan = some l → Cell.slot l.x ≠ d ∧ Cell.slot l.y ≠ d)
    (free : ∀ i ∈ bank.map Prod.fst, Cell.slot i ≠ d)
    (slots : ∀ i, ¬ rest i → Has (write m (e.addr d) x) (e.addr (.slot i)) st.slot[i.val])
    (size : ∀ a : Buffer g, st.mem[a.val].size = e.size a)
    (data : ∀ a : Buffer g, ∀ i, ∀ v, st.mem[a.val][i]? = some v →
      Has (write m (e.addr d) x) (e.addr (.elt a i)) v) :
    Image e { s with store := st } (write m (e.addr d) x) rest loan bank := by
  refine ⟨h.valid, ?_, ?_, ?_, ?_, ?_, slots, size, data, ?_, ?_, h.count, ?_⟩
  · intro z hz
    exact (untouched (hz d hw perm)).trans (h.frame z hz)
  · intro c hc
    by_cases hd : c = d
    · subst c
      exact ⟨x, written ..⟩
    obtain ⟨v, hv⟩ := h.space c hc
    exact ⟨v, h.valid.other hw hc hd hv⟩
  · exact h.valid.other hw trivial (by rintro rfl; exact perm) h.ret
  · intro a
    exact h.valid.other hw trivial (by rintro rfl; exact perm) (h.len a)
  · intro a
    exact h.valid.other hw trivial (by rintro rfl; exact perm) (h.ptr a)
  · intro l hl
    obtain ⟨hx, hy⟩ := h.backup l hl
    obtain ⟨nx, ny⟩ := apart l hl
    exact ⟨h.valid.other hw trivial nx hx, h.valid.other hw trivial ny hy⟩
  · intro i r hr
    exact h.valid.other hw trivial (free i (List.mem_map_of_mem hr)) (h.kept i r hr)
  · intro i v hv
    have hc := h.count
    have hi := (List.getElem?_eq_some_iff.mp (show s.tape[i]? = some v from hv)).choose
    exact h.valid.other hw (show s.cursor + i < e.count by omega)
      (by rintro rfl; exact perm) (h.tape i v hv)

theorem Image.aux (h : Image e s m pending loan bank) (hw : e.live d)
    (aux : (∃ i, d = .tmp i) ∨ ∃ i, d = .out i) :
    Image e s (write m (e.addr d) x) pending loan bank := by
  apply h.update (st := s.store) hw _
    (by rcases aux with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp)
    (by rcases aux with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp) _ h.size
  · intro a i v hv
    have hi := (Array.getElem?_eq_some_iff.mp hv).choose
    rw [h.size] at hi
    exact h.valid.other hw hi (by rcases aux with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp)
      (h.data a i v hv)
  · rcases aux with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> trivial
  · intro i clean
    exact h.valid.other hw trivial
      (by rcases aux with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp) (h.slot i clean)

theorem Image.put (h : Image e s m pending loan bank) (i : Slot g) (v : W)
    (apart : ∀ l, loan = some l → l.x ≠ i ∧ l.y ≠ i) (free : i ∉ bank.map Prod.fst) :
    Image e { s with store := s.store.put i v } (write m (e.addr (.slot i)) v) pending loan bank := by
  apply h.update (d := .slot i) (st := s.store.put i v) trivial trivial
    (by simpa using apart) (by intro j hj eq; cases eq; exact free hj) _ h.size
  · intro a j x hx
    have hi := (Array.getElem?_eq_some_iff.mp hx).choose
    change j < s.store.mem[a.val].size at hi
    rw [h.size] at hi
    exact h.valid.other (d := .slot i) (c := .elt a j) trivial hi (by simp) (h.data a j x hx)
  · intro j clean
    by_cases eq : i = j
    · subst j
      simp only [Store.put, Vector.getElem_set_self]
      exact written ..
    · have ne : i.val ≠ j.val := fun he => eq (Fin.ext he)
      simp only [Store.put, Vector.getElem_set_ne i.isLt j.isLt ne]
      exact h.valid.other (d := .slot i) (c := .slot j) trivial trivial (by simp [Ne.symm eq]) (h.slot j clean)

theorem Image.relax (h : Image e s m pending loan bank) (incl : ∀ x, pending x → rest x) :
    Image e s m rest loan bank :=
  { h with slot := fun x clean => h.slot x (fun p => clean (incl x p)) }

theorem Image.defer (h : Image e s m pending loan bank) {i : Slot g} (hi : pending i) (v : W) :
    Image e { s with store := s.store.put i v } m pending loan bank := by
  refine { h with slot := ?_ }
  intro j clean
  have ne : i.val ≠ j.val := fun eq => clean ((Fin.ext eq : i = j) ▸ hi)
  simp only [Store.put, Vector.getElem_set_ne i.isLt j.isLt ne]
  exact h.slot j clean

theorem Image.stash (h : Image e s m pending) {i : Slot g} (hi : pending i) (v : W) :
    Image e s (write m (e.addr (.slot i)) v) pending := by
  have res := (h.put i v (by simp) (by simp)).defer hi s.store.slot[i.val]
  simpa [Store.put] using res

theorem Image.release (h : Image e s m pending loan) : Image e s m pending :=
  { h with backup := by simp }

/-- Writing a resident value restores this slot while preserving all other cells. -/
theorem Image.flush (i : Slot g) (h : Image e s m (fun j => some i = some j ∨ rest j)) :
    Image e s (write m (e.addr (.slot i)) s.store.slot[i.val]) rest := by
  have put := h.put i s.store.slot[i.val] (by simp) (by simp)
  simp only [Store.put, Vector.set_getElem_self] at put
  refine { put with slot := ?_ }
  intro j clean
  by_cases eq : i = j
  · subst j
    exact written ..
  exact put.slot j (by simp [eq, clean])

def replace (s : State 64 g) (a : Buffer g) (i : Nat) (v : W) : State 64 g :=
  let buf := s.store.mem[a.val].setIfInBounds i v
  { s with store := { s.store with mem := s.store.mem.set a.val buf } }

theorem Image.save (h : Image e s m pending loan bank) {a : Buffer g} {i : Nat} (perm : g.buffers.get a = .rw)
    (bound : i < e.size a) (v : W) :
    Image e (replace s a i v) (write m (e.addr (.elt a i)) v) pending loan bank := by
  refine h.update (d := .elt a i) (st := (replace s a i v).store) bound perm (by simp) (by simp) ?_ ?_ ?_
  · intro j clean
    exact h.valid.other (d := .elt a i) bound trivial (by simp) (h.slot j clean)
  · intro b
    by_cases eq : a = b
    · subst b
      simp only [replace, Vector.getElem_set_self, Array.size_setIfInBounds, h.size]
    · have ne : a.val ≠ b.val := fun he => eq (Fin.ext he)
      simp only [replace, Vector.getElem_set_ne a.isLt b.isLt ne, h.size]
  · intro b j x hx
    by_cases eq : a = b
    · subst b
      simp only [replace, Vector.getElem_set_self, Array.getElem?_setIfInBounds, h.size,
        bound, ↓reduceIte] at hx
      by_cases he : i = j
      · subst j
        simp only [↓reduceIte, Option.some.injEq] at hx
        subst x
        exact written ..
      · simp only [he, ↓reduceIte] at hx
        have hj := (Array.getElem?_eq_some_iff.mp hx).choose
        rw [h.size] at hj
        exact h.valid.other (d := .elt a i) bound hj (by simp [Ne.symm he]) (h.data a j x hx)
    · have ne : a.val ≠ b.val := fun he => eq (Fin.ext he)
      simp only [replace, Vector.getElem_set_ne a.isLt b.isLt ne] at hx
      have hj := (Array.getElem?_eq_some_iff.mp hx).choose
      rw [h.size] at hj
      exact h.valid.other (d := .elt a i) bound hj (by simp [Ne.symm eq]) (h.data b j x hx)

theorem Image.consume (h : Image e s m pending loan bank) {u : Fin (2 ^ 64)} {us : Tape 64}
    (ht : s.tape = u :: us) :
    Image e { s with cursor := s.cursor+1, tape := us } m pending loan bank := by
  refine { h with count := ?_, tape := ?_ }
  · have hc := h.count
    rw [ht, List.length_cons] at hc
    change s.cursor + 1 + us.length = _
    omega
  · intro i v hv
    have load := h.tape (i+1) v (by rw [ht, List.getElem?_cons_succ]; exact hv)
    rw [show s.cursor + (i+1) = s.cursor + 1 + i by omega] at load
    exact load

def Loan.value (l : Loan g) (e : Env g) := match l.peer with
  | none => num (e.size l.buf)
  | some a => e.base a

/-- Model the cached buffer data in R12 and R13 while the original values reside
in protected frame cells. `Held` separately accounts for the scalar registers. -/
def Env.expected (e : Env g) : Option (Loan g) → MachineData
  | none => e.entry
  | some l => set (set e.entry .r12 (e.base l.buf)) .r13 (l.value e)

def Regs (e : Env g) (cursor : Nat) (s : MachineData) (loan : Option (Loan g) := none) :=
  val s .rdi = val e.entry .rdi ∧ val s .rsi = val e.entry .rsi ∧
  val s .r8 = val e.entry .rdx ∧ val s .r9 = num cursor ∧
  val s .rsp = val e.entry .rsp ∧ s.df = e.entry.df ∧ Kraken.X64.SysV.SavedRegs (e.expected loan) s

def Mirrors (slot : Option (Slot g)) (buf : Option (Buffer g)) (value : Buffer g → W)
    (st : State 64 g) (v : W) :=
  (∀ x : Slot g, slot = some x → v = st.store.slot[x.val]) ∧
  (slot = none → ∀ a, buf = some a → v = value a)

def HoldsLimit (e : Env g) : Option (Buffer g) → W → Prop
  | none => fun _ => True
  | some a => fun v => v = num (e.size a)

/-- The allocation describes both scalar values and immutable buffer metadata. -/
def Cached (pin : Pins g) (e : Env g) (st : State 64 g) (t : MachineData) :=
  Mirrors pin.first pin.buffer (fun a => num (e.size a)) st (val t .r11) ∧
  Mirrors pin.second pin.buffer e.base st (val t .r10) ∧
  HoldsLimit e pin.bound (val t .rdx)

/-- The extra four registers are accounted for separately by Held. -/
def masked (e : Env g) (t : MachineData) :=
  { t with regs := { t.regs with
      r14 := e.entry.regs.r14, r15 := e.entry.regs.r15, rbx := e.entry.regs.rbx, rbp := e.entry.regs.rbp } }

private def readHome (a b c d : UInt64) : Home → W
  | .h14 => a.toBitVec
  | .h15 => b.toBitVec
  | .bx => c.toBitVec
  | .bp => d.toBitVec

def view (s : MachineData) := readHome s.regs.r14 s.regs.r15 s.regs.rbx s.regs.rbp

theorem view_eq (t : MachineData) (r : Home) : view t r = val t r.reg := by cases r <;> rfl

def Held (b : Bank g) (e : Env g) (st : State 64 g) (t : MachineData) :=
  (∀ x r, (x, r) ∈ b → view t r = st.store.slot[x.val]) ∧
  ∀ r, r ∉ b.map Prod.snd → view t r = view e.entry r

def deferred (pin : Pins g) (b : Bank g) (i : Slot g) :=
  pin.pending i ∨ i ∈ b.map Prod.fst

def Active (pin : Pins g) (b : Bank g) (e : Env g) (st : State 64 g) (s : MachineData) :=
  Regs e st.cursor (masked e s) pin.loan ∧ Image e st s.dmem (deferred pin b) pin.loan b ∧
    Cached pin e st s ∧ Held b e st s

abbrev Inv (pin : Pins g) (e : Env g) (st : State 64 g) (s : MachineData) :=
  Active pin pin.bank e st s

theorem Pins.compatible (pin : Pins g) : Compatible pin pin.bank := by
  unfold Pins.bank
  dsimp only
  split
  · assumption
  · simp [Compatible]

theorem bank_mem {i : Slot g} : i ∈ bank.map Prod.fst ↔ (bank.lookup i).isSome := by
  simp

theorem bank_hit {i : Slot g} {r : Home} (h : bank.lookup i = some r) : (i,r) ∈ bank := by
  obtain ⟨_, _, eq, _⟩ := List.lookup_eq_some_iff.mp h
  rw [eq]
  exact List.mem_append_right _ List.mem_cons_self

theorem Inv.extra {pin : Pins g} {t : MachineData} {i : Slot g} {r : Home}
    (iv : Inv pin e s t) (h : pin.bank.lookup i = some r) :
    val t r.reg = s.store.slot[i.val] := by
  rw [← view_eq]
  exact iv.2.2.2.1 i r (bank_hit h)

theorem Inv.loose {pin : Pins g} {t : MachineData} (h : Inv pin e s t) :
    Inv pin.loose e s t :=
  ⟨h.1, h.2.1, ⟨h.2.2.1.1, h.2.2.1.2.1, trivial⟩, h.2.2.2⟩

theorem Inv.scratchDX {pin : Pins g} {t : MachineData} (h : Inv pin e s t)
    (free : pin.bound = none) (v : W) : Inv pin e s (set t .rdx v) :=
  ⟨h.1, h.2.1, ⟨h.2.2.1.1, h.2.2.1.2.1, by simp [free, HoldsLimit]⟩, h.2.2.2⟩

theorem Inv.control {pin : Pins g} {t : MachineData} (h : Inv pin e s t)
    (ctrl : Control 64) :
    Inv pin e { s with store := { s.store with control := ctrl } } t :=
  ⟨h.1, { h.2.1 with }, h.2.2⟩

end Kuno.Compiler
