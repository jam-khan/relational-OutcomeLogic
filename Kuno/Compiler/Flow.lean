import Kuno.Compiler.Draw

/-! Redundant conditions, fall-through edges and empty joins. -/

namespace Kuno.Compiler

open Lang
open Kraken (WellFormedLayout)
set_option maxHeartbeats 300000
set_option maxRecDepth 800

variable {g : Shape} {e : Env g} {st : State 64 g} {s : MachineData} {i j k : Nat}
  {p : Program} [WellFormedLayout p] {P : MachineState → Prop} {l : String}

private theorem inactive {c : Stmt 64 g} {last : State 64 g}
    (run : Exec c st last) (h : terminal c = true) : last.active = false := by
  induction run with
  | op a s =>
    cases a <;> try contradiction
    cases hs : s.active
    · simp only [State.perform, hs, Bool.false_eq_true, ↓reduceIte]
    · rw [State.perform, ite_eq_left hs]
      rfl
  | seq _ _ _ ih => exact ih h
  | yes _ _ ih => exact ih (Bool.and_eq_true_iff.mp h).1
  | no _ _ ih => exact ih (Bool.and_eq_true_iff.mp h).2
  | read | stop | step => contradiction

theorem Span.joinJump {opt : Passes} {a : Stmt 64 g} {last : State 64 g} {pin : Pins g}
    (h : Span p i j (Compiler.joinJump opt a l)) (dest : Target p l k)
    (run : Exec a st last) (next : Boundary pin e last p k P) : Boundary pin e last p i P := by
  unfold Compiler.joinJump at h
  split at h
  · rename_i ht
    simpa [Boundary, inactive run (Bool.and_eq_true_iff.mp ht).2] using next
  · exact next.move (fun _ _ h' => h.jmp dest h')


variable {pin : Pins g} {opt : Passes} {fact : Guard g} {q : Test 64 g}
  {n : String} {a : Stmt 64 g} {other : Program} {last : State 64 g}

private theorem known_true (iv : Inv pin e st s) (safe : ValidGuard fact st)
    (hit : known fact q = true) : q.eval st.store = true := by
  unfold known at hit
  split at hit <;> try contradiction
  · exact (BitVec.ult_eq_decide ..).trans (decide_eq_true (safe _ (of_decide_eq_true hit)))
  · rename_i x a
    simp only [Test.eval, Expr.eval, BitVec.ult_eq_decide, BitVec.toNat_ofNat,
      iv.2.1.size, Nat.mod_eq_of_lt (iv.2.1.valid.fit a), decide_eq_true_eq]
    rw [← iv.2.1.size]
    exact safe _ (of_decide_eq_true hit)
  · simp only [Test.eval, Expr.eval, BitVec.ult_eq_decide, Bool.not_eq_true',
      decide_eq_false_iff_not, Nat.not_lt]
    exact safe _ (of_decide_eq_true hit)

private theorem Span.fallTest {code : Program}
    (h : Span p i j code) (eq : Compiler.fallTest pin opt n q = some code)
    (iv : Inv pin e st s) (hd : testDepth q ≤ e.cap) (hn : Target p n k)
    (next : Continue pin e st p (if q.eval st.store then j else k) P) : Go p i s P := by
  unfold Compiler.fallTest at eq
  split at eq <;> try contradiction
  all_goals
    cases eq
    obtain ⟨_, cmp, branch⟩ := h.cut
    apply cmp.comparison iv hd
    intro t ht zf cf
    apply branch.jcc hn
    have post := next t ht
    cases hc : t.status.cf <;> cases hz : t.status.zf <;>
      simpa only [CondCode.interp, Test.eval, ← cf, ← zf, hc, hz, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, ↓reduceIte] using post

private theorem highClear (safe : ValidGuard fact st) (hit : noOverflow fact q = true) :
    q.eval st.store = true := by
  unfold noOverflow at hit
  split at hit <;> try contradiction
  obtain ⟨clear, holds⟩ := Bool.and_eq_true_iff.mp hit
  exact beq_iff_eq.mpr ((show _ = _ from safe _ (List.contains_iff_mem.mp holds)).trans
    (beq_iff_eq.mp clear).symm)

theorem Span.decision (h : Span p i j (Compiler.decision pin opt fact l n q))
    (iv : Inv pin e st s) (safe : ValidGuard fact st) (hd : testDepth q ≤ e.cap) (hn : Target p n k)
    (next : Continue pin e st p (if q.eval st.store then j else k) P) : Go p i s P := by
  have normal (body : Span p i j (Compiler.test pin opt opt.fallthrough (l ++ "t") (l ++ "yes") n q ++
      mark (l ++ "yes"))) : Go p i s P := by
    obtain ⟨_, ht, yes⟩ := body.cut
    apply ht.test iv hd yes.target hn (fun _ => rfl)
    cases eq : q.eval st.store <;> simp only [eq, Bool.false_eq_true, ↓reduceIte] at next ⊢
    · exact next
    · exact fun _ ht => yes.label (next _ ht)
  unfold Compiler.decision at h
  dsimp only at h
  split at h
  · rename_i hit
    rw [h.empty]
    rw [ite_eq_left (highClear safe (Bool.and_eq_true_iff.mp hit).2)] at next
    exact next _ iv
  split at h
  · split at h
    · rename_i hit
      rw [h.empty]
      rw [ite_eq_left (known_true iv safe hit)] at next
      exact next _ iv
    · cases eq : Compiler.fallTest pin opt n q <;> rw [eq] at h
      · exact normal h
      · exact h.fallTest eq iv hd hn next
  · exact normal h

theorem Span.trueTail (h : Span p i j (branchTail opt a l other)) (run : Exec a st last)
    (next : Boundary pin e last p j P) :
    ∃ k, Target p (l ++ "no") k ∧ Boundary pin e last p i P := by
  unfold branchTail at h
  split at h
  · exact ⟨_, h.target, next.move (fun _ _ go => h.label go)⟩
  obtain ⟨_, h, endLabel⟩ := h.cut
  obtain ⟨_, h, _⟩ := h.cut
  obtain ⟨_, jump, no⟩ := h.cut
  exact ⟨_, no.target, jump.joinJump endLabel.target run
    (next.move (fun _ _ go => endLabel.label go))⟩

theorem Span.falseTail (h : Span p i j (branchTail opt a l other))
    (run : ∀ {u v}, Span p u v other → Boundary pin e last p v P → Boundary pin e st p u P)
    (next : Boundary pin e last p j P) :
    ∃ k, Target p (l ++ "no") k ∧ Boundary pin e st p k P := by
  unfold branchTail at h
  split at h
  · rename_i empty
    have eq : other = [] := by simpa using (Bool.and_eq_true_iff.mp empty).2
    have body : Span p j j other := by
      rw [eq]
      obtain ⟨a,b,rfl,_,rfl⟩ := h
      exact ⟨a ++ mark (l ++ "no"), b, by simp, by simp, by simp⟩
    exact ⟨_, h.target, (run body next).move (fun _ _ go => h.label go)⟩
  obtain ⟨_, h, endLabel⟩ := h.cut
  obtain ⟨_, h, code⟩ := h.cut
  obtain ⟨_, _, no⟩ := h.cut
  exact ⟨_, no.target, (run code (next.move (fun _ _ go => endLabel.label go))).move
    (fun _ _ go => no.label go)⟩

/-- A repeated pure threshold is live in RAX at the subtraction. The taken
return uses the original fields and the original scratch convention. -/
theorem Span.reuse {b : Stmt 64 g} {normal : Program}
    (h : Span p i j ((reuseCode pin opt l q a b).getD normal))
    (run : Exec (.branch q a b) st last) (hd : budget (.branch q a b) ≤ e.cap)
    (next : Boundary pin e last p j P)
    (fallback : Span p i j normal → Boundary pin e st p i P) : Boundary pin e st p i P := by
  cases eq : reuseCode pin opt l q a b <;> rw [eq] at h
  · exact fallback h
  unfold reuseCode at eq
  split at eq <;> try contradiction
  rename_i x threshold tag es y z other
  split at eq <;> try contradiction
  rename_i ok
  obtain ⟨_, rfl, rfl, rfl⟩ := ok
  obtain ⟨r, live, rfl⟩ := Option.map_eq_some_iff.mp eq
  simp only [Option.getD_some] at h
  obtain ⟨_, h, sub⟩ := h.cut
  obtain ⟨no, h, label⟩ := h.cut
  obtain ⟨yes, h, ret⟩ := h.cut
  obtain ⟨_, h, branch⟩ := h.cut
  obtain ⟨_, eval, cmp⟩ := h.cut
  simp only [budget, maxBound, testDepth, pairDepth] at hd
  let lt := st.store.slot[x.val].ult (threshold.eval st.store)
  have decidePath (m : MachineData) (iv : Inv pin e st m)
      (post : ∀ t, Inv pin e st t → val t .rax = threshold.eval st.store →
        Go p (if lt then yes else no) t P) : Go p i m P := by
    apply evalExpr opt threshold st (by simpa using hd.1.2) eval iv
    intro t ht _ ax _
    apply cmp.cmp
    intro f _ cf
    rw [(ht.counter live).1, ax] at cf
    apply branch.jcc label.target
    have after := post {t with status := f} ht ax
    change f.cf = lt at cf
    cases hl : lt <;> simpa [CondCode.interp, cf, hl] using after
  cases run with
  | yes hp run =>
    cases run
    obtain ⟨active, yes⟩ := Bool.and_eq_true_iff.mp hp
    rw [Boundary, ite_eq_left active]
    rw [State.perform, ite_eq_left active] at next
    intro s iv
    apply decidePath s iv
    rw [ite_eq_left (show lt = true from yes)]
    exact fun t ht _ => ret.op (noGuard active) ht active hd.2.1 next
  | no hp run =>
    cases run
    cases active : st.active with
    | false => simpa [State.perform, active, Boundary] using next
    | true =>
      rw [Boundary, ite_eq_left active]
      rw [State.perform, ite_eq_left active] at next
      simp only [Test.holds, active, Bool.true_and] at hp
      intro s iv
      apply decidePath s iv
      rw [show lt = false from hp, ite_eq_right (by decide : ¬ false = true)]
      intro t ht ax
      apply label.label
      apply sub.sub (.reg .rax rfl ax)
      intro flags
      rw [(ht.counter live).1]
      exact next.resume active _ ((ht.counter live).2 _)

end Kuno.Compiler
