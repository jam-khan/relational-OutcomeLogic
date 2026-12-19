import Kuno.Compiler.Operations

/-! Register forwarding for indexed loads and conditional moves for scalar updates. -/

namespace Kuno.Compiler
open Lang
open Kraken (WellFormedLayout)
set_option maxHeartbeats 600000
set_option maxRecDepth 1000

variable {g : Shape} {pin : Pins g} {e : Env g} {st last : State 64 g} {i j : Nat}
  {p : Program} [WellFormedLayout p] {P : MachineState → Prop}

theorem Span.indexedLoad {a b : Stmt 64 g} {opt : Passes} {l : String} {normal : Program}
    (h : Span p i j ((Compiler.indexedLoad pin opt l a b).getD normal))
    (run : Exec (.seq a b) st last) (hd : budget (.seq a b) ≤ e.cap)
    (next : Boundary pin e last p j P)
    (fallback : Span p i j normal → Boundary pin e st p i P) : Boundary pin e st p i P := by
  cases eq : Compiler.indexedLoad pin opt l a b with
  | none => rw [eq] at h; exact fallback h
  | some code =>
    rw [eq] at h
    change Span p i j code at h
    unfold Compiler.indexedLoad at eq
    split at eq <;> try contradiction
    rename_i x value y buf idx
    split at eq <;> try contradiction
    rename_i same
    have := beq_iff_eq.mp (Bool.and_eq_true_iff.mp same).2
    subst idx
    cases eq
    cases run with
    | seq r q =>
      cases r
      cases q
      cases hs : st.active with
      | false => simpa [Boundary, State.perform, hs] using next
      | true =>
        have active : (st.perform (.set x value)).active = true := by
          rw [State.perform, ite_eq_left hs]
          exact hs
        rw [State.perform, ite_eq_left active, State.perform, ite_eq_left hs] at next
        rw [Boundary, ite_eq_left hs]
        intro m iv
        obtain ⟨_, h, read⟩ := h.cut
        obtain ⟨_, he, store⟩ := h.cut
        rw [budget, maxBound] at hd
        apply evalExpr opt value st (Nat.zero_add _ ▸ hd.1) he iv
        intro t ht _ hx _
        apply store.assign ht hx
        intro z hz regs
        refine read.loadAt (st := { st with store := st.store.put x (value.eval st.store) })
          (noGuard (by exact hs)) hz (by exact hs) ?_ next
        rw [regs.1, hx]
        simp [Store.put, Expr.eval]

private theorem putSame (s : Store 64 g) (x : Slot g) : s.put x s.slot[x.val] = s := by
  simp [Store.put]

private theorem Span.updates {a b x u y v : Slot g} {k : W}
    (h : Span p i j (selectUpdates pin a b x u y v k))
    (next : Continue pin e { st with store := (
      if BitVec.ult st.store.slot[a.val] st.store.slot[b.val] then st.store.put x st.store.slot[u.val]
      else st.store.put y (st.store.slot[v.val] + k)) } p j P) : Continue pin e st p i P := by
  intro s iv
  obtain ⟨_, h, sy⟩ := h.cut
  obtain ⟨_, h, cy⟩ := h.cut
  obtain ⟨_, h, ly⟩ := h.cut
  obtain ⟨_, h, sx⟩ := h.cut
  obtain ⟨_, h, cx⟩ := h.cut
  obtain ⟨_, h, lu⟩ := h.cut
  obtain ⟨_, h, lx⟩ := h.cut
  obtain ⟨_, h, cmp⟩ := h.cut
  obtain ⟨_, h, lb⟩ := h.cut
  obtain ⟨_, h, la⟩ := h.cut
  obtain ⟨_, h, mov⟩ := h.cut
  obtain ⟨_, lv, add⟩ := h.cut
  apply lv.slotRead iv
  apply add.add (v := k) (.imm rfl)
  intro flags
  apply mov.mov
  apply la.slotRead (st := st) (e := e) (by exact iv)
  apply lb.slotRead (st := st) (e := e) (by exact iv)
  apply cmp.cmp
  intro f _ cf
  change f.cf = BitVec.ult st.store.slot[a.val] st.store.slot[b.val] at cf
  apply lx.slotRead (st := st) (e := e) (by exact iv)
  apply lu.slotRead (st := st) (e := e) (by exact iv)
  apply cx.cmov
  let first := if f.cf then st.store.slot[u.val] else st.store.slot[x.val]
  refine sx.assign (st := st) (e := e) (v := first) (by exact iv) rfl ?_
  intro t ht regs
  have ry : val t .rdx = st.store.slot[v.val] + k := regs.2.1
  have fs : t.status = f := regs.2.2
  apply ly.slotRead ht
  apply cy.cmov
  let updated := st.store.put x first
  let second := if !f.cf then st.store.slot[v.val] + k else updated.slot[y.val]
  refine sy.assign (st := { st with store := updated }) (e := e) (v := second) (by exact ht) ?_ ?_
  · change (if !t.status.cf then val t .rdx else updated.slot[y.val]) = second
    rw [fs, ry]
  intro z hz _
  apply next z
  change Inv pin e { st with store := updated.put y second } z at hz
  rw [← cf]
  cases hc : f.cf <;> simpa [second, updated, first, hc, putSame] using hz

/-- Selection leaves the generic lowering available for every other branch.
The argument applies even when source and destination slots alias. -/
theorem Span.select {enabled : Bool} {q : Test 64 g} {a b : Stmt 64 g} {normal : Program}
    (h : Span p i j ((selectCode enabled pin q a b).getD normal))
    (run : Exec (.branch q a b) st last) (next : Boundary pin e last p j P)
    (fallback : Span p i j normal → Boundary pin e st p i P) : Boundary pin e st p i P := by
  cases eq : selectCode enabled pin q a b with
  | none => rw [eq] at h; exact fallback h
  | some code =>
    rw [eq] at h
    change Span p i j code at h
    unfold selectCode at eq
    split at eq <;> try contradiction
    split at eq <;> try contradiction
    cases eq
    cases run with
    | yes hp r =>
      cases r
      obtain ⟨active, lt⟩ := Bool.and_eq_true_iff.mp hp
      rw [Boundary, ite_eq_left active]
      apply h.updates
      simp only [Test.eval, Expr.eval] at lt
      rw [ite_eq_left lt]
      simp only [State.perform, active, ↓reduceIte] at next
      exact next.resume active
    | no hp r =>
      cases r
      cases active : st.active with
      | false => simpa [Boundary, State.perform, active] using next
      | true =>
        rw [Boundary, ite_eq_left active]
        apply h.updates
        simp only [Test.holds, active, Bool.true_and, Test.eval, Expr.eval] at hp
        rw [hp]
        simp only [State.perform, active, ↓reduceIte] at next
        exact next.resume active

end Kuno.Compiler
