import Kuno.Compiler.Expr
import Kuno.Compiler.Bounds

/-! Control-flow rules, guarded instructions and the common return convention. -/

namespace Kuno.Compiler

open Lang
open Kraken (WellFormedLayout)
set_option maxHeartbeats 300000
set_option maxRecDepth 800

variable {g : Shape} {pin : Pins g} {opt : Passes} {e : Env g}
  {st : State 64 g} {s : MachineData} {i j k : Nat}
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

def Continue (pin : Pins g) (e : Env g) (st : State 64 g)
    (p : Program) [WellFormedLayout p] (i : Nat) (P : MachineState → Prop) := ∀ t, Inv pin e st t → Go p i t P

/-- A stopped source state has already returned from the procedure. -/
def Boundary (pin : Pins g) (e : Env g) (st : State 64 g)
    (p : Program) [WellFormedLayout p] (i : Nat) (P : MachineState → Prop) :=
  if st.active then Continue pin e st p i P else Return e st P

theorem Boundary.move (h : Boundary pin e st p j P)
    (step : ∀ t, Inv pin e st t → Go p j t P → Go p i t P) : Boundary pin e st p i P := by
  unfold Boundary at *
  cases hs : st.active <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at h ⊢
  · exact h
  · exact fun t ht => step t ht (h t ht)

theorem Span.leave {x : W} (h : Span p i j (Compiler.leave x))
    (iv : Inv pin e st s) (code : x = status g st.store.control)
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
    exact iv.2.1.ret
  · apply next
    exact ⟨congrArg (· + 8) sp, dir.trans iv.2.1.valid.direction, saved, code, cur, outs, iv.2.1⟩

def stop (s : State 64 g) (c : Control 64) : State 64 g :=
  { s with store := { s.store with control := c } }

theorem Span.fault {f : Fault} (h : Span p i j (Compiler.leave (faultId f)))
    (iv : Inv pin e st s) (next : Boundary pin e (stop st (.fault f)) p k P) : Go p i s P :=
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
    (iv : Inv pin e st s)
    (yes : val s a ≠ 0 → ∀ flags, Go p j { s with status := flags } P)
    (no : val s a = 0 → Boundary pin e (stop st (.fault f)) p k P) : Go p i s P := by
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

private theorem base_inv (iv : Inv pin e st s) (v : W) (f : StatusFlags) :
    Inv pin e st { set s pin.base v with status := f } := by
  rcases pin with ⟨x, _ | y⟩
  · exact ⟨iv.1, iv.2.1, iv.2.2.1, fun _ h => nomatch h⟩
  · exact iv

theorem Span.bounds {a : Buffer g} (h : Span p i j (Compiler.bounds pin l a))
    (iv : Inv pin e st s)
    (yes : (val s .rax).toNat < st.store.mem[a.val].size →
      ∀ t, Inv pin e st t → val t .rax = val s .rax → val t .rcx = val s .rcx →
        val t pin.base = e.base a → Go p j t P)
    (no : ¬ (val s .rax).toNat < st.store.mem[a.val].size →
      Boundary pin e (stop st (.fault .bounds)) p k P) : Go p i s P := by
  obtain ⟨_, h, hp⟩ := h.cut
  obtain ⟨_, hl, hc⟩ := h.cut
  apply hl.frameLoad iv (iv.2.1.len a)
  have he : (val (set s pin.base (num (e.size a))) .rax).ult
      (val (set s pin.base (num (e.size a))) pin.base) =
      decide ((val s .rax).toNat < st.store.mem[a.val].size) := by
    have eq : (val s .rax).ult (num (e.size a)) =
        decide ((val s .rax).toNat < st.store.mem[a.val].size) := by
      rw [BitVec.ult_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (iv.2.1.valid.fit a), iv.2.1.size]
    unfold Pins.base
    split <;> exact eq
  apply hc.checkLT
  · rw [he]
    intro ht f
    apply hp.frameLoad (base_inv iv _ f) (iv.2.1.ptr a)
    refine yes (of_decide_eq_true ht) _ ?_ ?_ ?_ ?_
    · have h' := base_inv iv (e.base a) f
      unfold Pins.base at *
      split <;> split at h' <;> first | contradiction | exact h'
    all_goals unfold Pins.base; split <;> rfl
  · rw [he]
    intro ht u v hbad f
    exact hbad.fault (base_inv iv _ f) (no (of_decide_eq_false ht))

theorem Span.checkedBase {a : Buffer g} {fact : Guard g} {idx : Expr 64 g}
    (h : Span p i j (Compiler.checkedBase pin l a (guardedBy fact a idx)))
    (iv : Inv pin e st s) (safe : ValidGuard fact st) (hx : val s .rax = idx.eval st.store)
    (yes : (val s .rax).toNat < st.store.mem[a.val].size →
      ∀ t, Inv pin e st t → val t .rax = val s .rax → val t .rcx = val s .rcx →
        val t pin.base = e.base a → Go p j t P)
    (no : ¬ (val s .rax).toNat < st.store.mem[a.val].size →
      Boundary pin e (stop st (.fault .bounds)) p k P) : Go p i s P := by
  unfold Compiler.checkedBase at h
  split at h
  · rename_i cond
    have lt : (val s .rax).toNat < st.store.mem[a.val].size := by
      rw [hx]
      cases idx <;> try contradiction
      exact safe _ a (of_decide_eq_true cond)
    apply h.frameLoad iv (iv.2.1.ptr a)
    refine yes lt _ (base_inv iv _ s.status) ?_ ?_ ?_
    all_goals unfold Pins.base; split <;> rfl
  · exact h.bounds iv yes no

theorem Span.chooseBranch {lt fall : Bool} {y n : String} {u v : Nat}
    (h : Span p i j (Compiler.chooseBranch lt fall y n))
    (hy : Target p y u) (hn : Target p n v) (adj : fall = true → u = j)
    (next : Go p (if (if lt then s.status.cf else s.status.zf) then u else v) s P) :
    Go p i s P := by
  cases fall with
  | false =>
    change Span p i j (_ ++ jump n) at h
    obtain ⟨_, hb, hj⟩ := h.cut
    apply hb.jcc hy
    cases lt
    · cases he : s.status.zf <;> simp only [CondCode.interp, he, Bool.false_eq_true,
        ↓reduceIte] at next ⊢
      · exact hj.jmp hn next
      exact next
    · cases he : s.status.cf <;> simp only [CondCode.interp, he, Bool.false_eq_true,
        ↓reduceIte] at next ⊢
      · exact hj.jmp hn next
      exact next
  | true =>
    apply h.jcc hn
    rw [adj rfl] at next
    cases lt
    · cases hz : s.status.zf <;> simpa [CondCode.interp, hz] using next
    · cases hc : s.status.cf <;> simpa [CondCode.interp, hc] using next

theorem Span.compareTo {a b : Expr 64 g} {lt fall : Bool} {y n : String} {u v : Nat}
    (h : Span p i j (Compiler.compareTo pin opt a b lt fall y n))
    (iv : Inv pin e st s) (hd : pairDepth a b ≤ e.cap)
    (hy : Target p y u) (hn : Target p n v) (adj : fall = true → u = j)
    (next : Continue pin e st p (if (if lt then (a.eval st.store).ult (b.eval st.store)
      else a.eval st.store == b.eval st.store) then u else v) P) : Go p i s P := by
  obtain ⟨_, h, hb⟩ := h.cut
  simp only [pairDepth, maxBound] at hd
  apply evalBinary (b := b) (opt := opt) (d := 0) (by omega)
    (evalExpr opt a st (by omega)) (evalExpr opt b st (by omega)) h iv
  intro k t src hc ht _ hx hz
  apply hc.compare hz
  intro f zf cf
  apply hb.chooseBranch hy hn adj
  rw [hx] at zf cf
  change Go p (if (if lt then f.cf else f.zf) then u else v) _ _
  rw [zf, cf]
  exact next _ ht

theorem Span.test {q : Test 64 g} {y n : String} {u v : Nat} {fall : Bool}
    (h : Span p i j (Compiler.test pin opt fall l y n q))
    (iv : Inv pin e st s) (hd : testDepth q ≤ e.cap)
    (hy : Target p y u) (hn : Target p n v) (adj : fall = true → u = j)
    (next : Continue pin e st p (if q.eval st.store then u else v) P) : Go p i s P := by
  induction q generalizing s i j l y n u v fall with
  | eq a b => exact h.compareTo iv hd hy hn adj next
  | lt a b => exact h.compareTo iv hd hy hn adj next
  | neg q ih =>
    apply ih (l := l) (fall := false) h iv hd hn hy (by simp)
    cases he : q.eval st.store <;> simpa [Test.eval, he] using next
  | both a b ia ib =>
    simp only [testDepth, maxBound] at hd
    obtain ⟨_, h, hb⟩ := h.cut
    obtain ⟨_, ha, hm⟩ := h.cut
    apply ia ha iv hd.1 hm.target hn (fun _ => rfl)
    cases he : a.eval st.store with
    | false =>
      simpa [Test.eval, he] using next
    | true =>
      intro t ht
      apply hm.label
      apply ib hb ht hd.2 hy hn adj
      simpa [Test.eval, he] using next

end Kuno.Compiler
