import Kuno.Compiler.Control

/-! Destination-directed loads, copies and arithmetic for a single writable slot. -/

namespace Kuno.Compiler

open Lang
open Kraken (WellFormedLayout)
set_option maxHeartbeats 300000
set_option maxRecDepth 800

variable {g : Shape} {pin : Pins g} {opt : Passes} {e : Env g}
  {st : State 64 g} {s : MachineData} {i j k : Nat}
  {p : Program} [WellFormedLayout p] {P : MachineState → Prop} {l : String}


theorem destination_eq {x : Slot g} {r : Reg64} (hr : destination pin opt x = some r) :
    counterReg pin x = some r := by
  unfold destination at hr
  split at hr <;> first | assumption | contradiction

theorem Span.fetchTo {x : Slot g} {b r : Reg64} {v : W}
    (h : Span p i j (Compiler.fetchTo pin opt x b r)) (iv : Inv pin e st s)
    (cell : Has s.dmem (index (val s b) (val s r)) v)
    (next : Continue pin e {st with store := st.store.put x v} p j P) : Go p i s P := by
  unfold Compiler.fetchTo at h
  split at h
  · rename_i dst hr
    exact h.fetch cell (next _ ((iv.counter (destination_eq hr)).2 _))
  · obtain ⟨_, fetch, store⟩ := h.cut
    apply fetch.fetch cell
    refine store.assign (x := x) (e := e) (st := st) ?_ rfl ?_
    · exact iv
    exact fun _ ht _ => next _ ht

private theorem Span.destructive {x y : Slot g} {b : Expr 64 g} {code : Program}
    {alu : RegOrMem .W64 → Operand .W64 → Operation .W64}
    (h : Span p i j code) (eq : Compiler.destructive pin opt x y b alu = some code)
    (iv : Inv pin e st s) (hd : depth b ≤ e.cap)
    (next : ∀ k t r src, Span p k j (one (alu (reg r) src)) → Inv pin e st t →
      x = y → counterReg pin x = some r → Source t src (b.eval st.store) → Go p k t P) :
    Go p i s P := by
  unfold Compiler.destructive at eq
  split at eq <;> try contradiction
  rename_i ok
  have same := beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).2
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp eq
  split at h
  · rename_i src hs
    exact next _ s r src h iv same hr (direct_value hs iv)
  · obtain ⟨_, eval, step⟩ := h.cut
    apply evalExpr opt b st (by simpa using hd) eval iv
    exact fun t ht _ hx _ => next _ t r _ step ht same hr (.reg .rax rfl hx)

private theorem Span.update {x : Slot g} {a : Expr 64 g} {code : Program}
    (h : Span p i j code) (eq : Compiler.update pin opt x a = some code)
    (iv : Inv pin e st s) (hd : depth a ≤ e.cap)
    (next : Continue pin e { st with store := st.store.put x (a.eval st.store) } p j P) :
    Go p i s P := by
  unfold Compiler.update at eq
  split at eq <;> try contradiction
  all_goals
    apply h.destructive eq iv (by simp only [depth] at hd; omega)
    intro _ t r src inst ht same ok input
    subst_vars
    obtain ⟨old, write⟩ := ht.counter ok
    first | apply inst.add input | apply inst.sub input | apply inst.mask input
    intro flags
    rw [old]
    exact next _ (write _)

private theorem Span.advance {x : Slot g} {a : Expr 64 g} {code : Program}
    (h : Span p i j code) (eq : Compiler.advance pin opt x a = some code)
    (iv : Inv pin e st s)
    (next : Continue pin e { st with store := st.store.put x (a.eval st.store) } p j P) :
    Go p i s P := by
  unfold Compiler.advance at eq
  split at eq <;> try contradiction
  rename_i y k
  split at eq <;> try contradiction
  rename_i ok
  have same := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  subst y
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp eq
  obtain ⟨current, update⟩ := iv.counter hr
  apply h.addImm
  intro flags
  rw [current]
  exact next _ (update _)

theorem Span.setCode {x : Slot g} {a : Expr 64 g}
    (h : Span p i j (Compiler.setCode pin opt x a)) (iv : Inv pin e st s) (hd : depth a ≤ e.cap)
    (next : Continue pin e { st with store := st.store.put x (a.eval st.store) } p j P) :
    Go p i s P := by
  unfold Compiler.setCode at h
  split at h
  · rename_i self
    subst a
    rw [h.empty]
    simp only [Expr.eval, Store.put, Vector.set_getElem_self] at next
    exact next s iv
  split at h
  · rename_i dst src hr hs
    exact h.moveSource (direct_value hs iv) (next _ ((iv.counter (destination_eq hr)).2 _))
  · cases eq : Compiler.update pin opt x a <;> rw [eq] at h
    case some => exact h.update eq iv hd next
    simp only [Option.getD_none] at h
    cases eq : Compiler.advance pin opt x a <;> rw [eq] at h
    case some => exact h.advance eq iv next
    simp only [Option.getD_none] at h
    obtain ⟨_, he, hp⟩ := h.cut
    apply evalExpr opt a st (Nat.zero_add _ ▸ hd) he iv
    intro t ht _ hx _
    apply hp.assign (x := x) ht hx
    exact fun u hu _ => next u hu

end Kuno.Compiler
