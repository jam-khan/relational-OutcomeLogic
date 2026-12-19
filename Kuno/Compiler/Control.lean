import Kuno.Compiler.Expr

/-! Control-flow rules, guarded instructions and the common return convention. -/

namespace Kuno.Compiler

open Lang
open Kraken (WellFormedLayout)
set_option maxHeartbeats 300000
set_option maxRecDepth 800

variable {g : Shape} {e : Env g} {st : State 64 g} {s : MachineData} {i j k : Nat}
  {p : Program} [WellFormedLayout p] {P : MachineState → Prop} {l : String}

/-- Concrete System V integer return. The image includes the complete
post-state of every buffer, the unread input, and the caller's frame. -/
structure Final (e : Env g) (st : State 64 g) (t : MachineData) : Prop where
  stack : val t .rsp = val e.entry .rsp + 8
  direction : t.df = false
  preserved : Kraken.X64.SysV.SavedRegs e.entry t
  code : val t .rax = status g st.store.control
  cursor : val t .rdx = num st.cursor
  fields : Outputs e t.dmem 0 (payload st.store.control)
  memory : Image e st t.dmem

def Return (e : Env g) (st : State 64 g) (P : MachineState → Prop) :=
  ∀ t, Final e st t → P ⟨t, e.ra⟩

def Continue (e : Env g) (st : State 64 g) (p : Program) [WellFormedLayout p] (i : Nat)
    (P : MachineState → Prop) := ∀ t, Inv e st t → Go p i t P

/-- A stopped source state has already returned from the procedure. -/
def Boundary (e : Env g) (st : State 64 g) (p : Program) [WellFormedLayout p] (i : Nat)
    (P : MachineState → Prop) :=
  if st.active then Continue e st p i P else Return e st P

theorem Boundary.move (h : Boundary e st p j P)
    (step : ∀ t, Inv e st t → Go p j t P → Go p i t P) : Boundary e st p i P := by
  unfold Boundary at *
  cases hs : st.active <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at h ⊢
  · exact h
  · exact fun t ht => step t ht (h t ht)

theorem Span.leave {x : W} (h : Span p i j (Compiler.leave x))
    (iv : Inv e st s) (code : x = status g st.store.control)
    (outs : Outputs e s.dmem 0 (payload st.store.control)) (next : Return e st P) :
    Go p i s P := by
  obtain ⟨_, h, hr⟩ := h.cut
  obtain ⟨_, ha, hd⟩ := h.cut
  apply ha.imm
  apply hd.mov
  obtain ⟨_, _, _, cur, sp, dir, saved⟩ := iv.1
  apply hr.ret (ra := e.ra)
  · change Has s.dmem (val s .rsp) _
    rw [sp]
    exact iv.2.ret
  · apply next
    exact ⟨congrArg (· + 8) sp, dir.trans iv.2.valid.direction, saved, code, cur, outs, iv.2⟩

def stop (s : State 64 g) (c : Control 64) : State 64 g :=
  { s with store := { s.store with control := c } }

theorem Span.fault {f : Fault} (h : Span p i j (Compiler.leave (faultId f)))
    (iv : Inv e st s) (next : Boundary e (stop st (.fault f)) p k P) : Go p i s P :=
  h.leave (iv.control (.fault f)) rfl (by simp [payload, Outputs]) next

theorem Span.checkLT {a b : Reg64} {bad : Program}
    (h : Span p i j (Compiler.check l a (arg b) .c bad))
    (yes : (val s a).ult (val s b) = true → ∀ f, Go p j { s with status := f } P)
    (no : (val s a).ult (val s b) = false → ∀ u v, Span p u v bad →
      ∀ f, Go p u { s with status := f } P) : Go p i s P := by
  obtain ⟨_, h, hm⟩ := h.cut
  obtain ⟨_, h, hbad⟩ := h.cut
  obtain ⟨_, hc, hj⟩ := h.cut
  apply hc.cmp
  intro f _ hcf
  apply hj.jcc hm.target
  simp only [CondCode.interp, hcf]
  cases he : (val s a).ult (val s b) with
  | true => exact hm.label (yes he f)
  | false => exact no he _ _ hbad f

theorem Span.checkNZ {a : Reg64} {f : Fault}
    (h : Span p i j (Compiler.check l a (lit 0) .nz (Compiler.leave (faultId f))))
    (iv : Inv e st s)
    (yes : val s a ≠ 0 → ∀ flags, Go p j { s with status := flags } P)
    (no : val s a = 0 → Boundary e (stop st (.fault f)) p k P) : Go p i s P := by
  obtain ⟨_, h, hm⟩ := h.cut
  obtain ⟨_, h, hbad⟩ := h.cut
  obtain ⟨_, hc, hj⟩ := h.cut
  apply hc.cmpZero
  intro flags hz
  apply hj.jcc hm.target
  simp only [CondCode.interp, hz]
  by_cases z : val s a = 0
  · simp only [z, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact hbad.fault (s := { s with status := flags }) iv (no z)
  · simp only [beq_eq_false_iff_ne.mpr z, Bool.not_false, ↓reduceIte]
    exact hm.label (yes z flags)

theorem Span.bounds {a : Buffer g} (h : Span p i j (Compiler.bounds l a))
    (iv : Inv e st s)
    (yes : (val s .rax).toNat < st.store.mem[a.val].size →
      ∀ f, Go p j { set s .r10 (e.base a) with status := f } P)
    (no : ¬ (val s .rax).toNat < st.store.mem[a.val].size →
      Boundary e (stop st (.fault .bounds)) p k P) : Go p i s P := by
  obtain ⟨_, h, hp⟩ := h.cut
  obtain ⟨_, hl, hc⟩ := h.cut
  apply hl.frameLoad iv (iv.2.len a)
  have he : (val (set s .r10 (num (e.size a))) .rax).ult
      (val (set s .r10 (num (e.size a))) .r10) =
      decide ((val s .rax).toNat < st.store.mem[a.val].size) := by
    change (val s .rax).ult (num (e.size a)) = _
    rw [BitVec.ult_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (iv.2.valid.fit a), iv.2.size]
  apply hc.checkLT
  · rw [he]
    intro ht f
    refine hp.frameLoad (e := e) (st := st) ?_ (iv.2.ptr a) ?_
    · exact iv
    exact yes (of_decide_eq_true ht) f
  · rw [he]
    intro ht u v hbad f
    refine hbad.fault (e := e) (st := st) ?_ (no (of_decide_eq_false ht))
    exact iv

theorem Span.compareTo {a b : Expr 64 g} {cc : CondCode} {y n : String} {u v : Nat}
    (h : Span p i j (Compiler.compareTo a b cc y n))
    (iv : Inv e st s) (hd : pairDepth a b ≤ e.cap)
    (hy : Target p y u) (hn : Target p n v)
    (next : ∀ t, Inv e st t →
      t.status.zf = (a.eval st.store == b.eval st.store) →
      t.status.cf = (a.eval st.store).ult (b.eval st.store) →
      Go p (if cc.interp t.status then u else v) t P) : Go p i s P := by
  obtain ⟨_, h, hj⟩ := h.cut
  obtain ⟨_, h, hb⟩ := h.cut
  obtain ⟨_, hp, hc⟩ := h.cut
  apply hp.pair iv hd
  intro t ht hx hz
  apply hc.cmp
  intro f zf cf
  apply hb.jcc hy
  rw [hx, hz] at zf cf
  have g' := next { t with status := f } ht zf cf
  cases hcc : cc.interp f <;> simp only [hcc, Bool.false_eq_true, ↓reduceIte] at g' ⊢
  · exact hj.jmp hn g'
  exact g'

theorem Span.test {q : Test 64 g} {y n : String} {u v : Nat}
    (h : Span p i j (Compiler.test l y n q))
    (iv : Inv e st s) (hd : testDepth q ≤ e.cap)
    (hy : Target p y u) (hn : Target p n v)
    (next : Continue e st p (if q.eval st.store then u else v) P) : Go p i s P := by
  induction q generalizing s i j l y n u v with
  | eq a b =>
    apply h.compareTo iv hd hy hn
    intro t ht hz _
    rw [CondCode.interp, hz]
    exact next t ht
  | lt a b =>
    apply h.compareTo iv hd hy hn
    intro t ht _ hc
    rw [CondCode.interp, hc]
    exact next t ht
  | neg q ih =>
    apply ih (l := l) h iv hd hn hy
    cases he : q.eval st.store <;> simpa [Test.eval, he] using next
  | both a b ia ib =>
    simp only [testDepth, maxBound] at hd
    obtain ⟨_, h, hb⟩ := h.cut
    obtain ⟨_, ha, hm⟩ := h.cut
    apply ia ha iv hd.1 hm.target hn
    cases he : a.eval st.store with
    | false =>
      simpa [Test.eval, he] using next
    | true =>
      intro t ht
      apply hm.label
      apply ib hb ht hd.2 hy hn
      simpa [Test.eval, he] using next

end Kuno.Compiler
