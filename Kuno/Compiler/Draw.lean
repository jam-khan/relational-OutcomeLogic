import Kuno.Compiler.Select

/-! Forward a tape word into MUL, and the low product into a retry test. -/

namespace Kuno.Compiler
open Lang
open Kraken (WellFormedLayout)
set_option maxHeartbeats 600000
set_option maxRecDepth 1000

variable {g : Shape} {pin : Pins g} {opt : Passes} {e : Env g} {st last : State 64 g}
  {i j k : Nat} {p : Program} [WellFormedLayout p] {P : MachineState → Prop}
  {l : String} {d : Attempt g} {code : Program}

private theorem recognized {a : Stmt 64 g} (h : attempt? a = some d) : a = d.body := by
  unfold attempt? at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i eq
  obtain ⟨rfl, rfl⟩ := eq
  obtain rfl := Option.some.inj h
  rfl

private def Ready (pin : Pins g) (e : Env g) (d : Attempt g) (st : State 64 g)
    (p : Program) [WellFormedLayout p] (i : Nat) (P : MachineState → Prop) :=
  if st.active then ∀ s, Inv pin e st s → val s .rax = st.store.slot[d.lo.val] → Go p i s P
  else Return e st P pin.scratch

private theorem Span.attempt (h : Span p i j code) (eq : d.emit pin opt l = some code)
    (run : Exec d.body st last) (hd : budget d.body ≤ e.cap)
    (next : Ready pin e d last p j P) : Boundary pin e st p i P := by
  unfold Attempt.emit at eq
  split at eq <;> try contradiction
  rename_i ok
  obtain ⟨_, free, clean⟩ := ok
  obtain ⟨_, mul, rfl⟩ := Option.map_eq_some_iff.mp eq
  cases run with
  | seq read multiply =>
    cases read
    cases multiply
    cases hs : st.active with
    | false => simpa [Boundary, Ready, State.perform, State.read, hs] using next
    | true =>
      rw [Boundary, ite_eq_left hs]
      intro s iv
      obtain ⟨_, check, pull⟩ := h.cut
      rw [Attempt.body, budget, maxBound] at hd
      apply check.request iv hd.1
      · intro word us ht f cell
        obtain ⟨_, pull, writeLo⟩ := pull.cut
        obtain ⟨_, pull, writeHi⟩ := pull.cut
        obtain ⟨_, pull, product⟩ := pull.cut
        obtain ⟨_, load, inc⟩ := pull.cut
        apply load.fetch (s := {s with status := f}) cell
        apply inc.inc
        intro flags
        refine product.multiplier mul (st := {st with cursor := st.cursor+1, tape := us})
          (e := e) ?_ free ?_
        · obtain ⟨a, t, c, cur, sp, dir, saved⟩ := iv.1
          refine ⟨⟨a, t, c, ?_, sp, dir, saved⟩, iv.2.1.consume ht, iv.2.2⟩
          change val s .r9 + 1 = num (st.cursor+1)
          change val s .r9 = num st.cursor at cur
          rw [cur]
          exact (BitVec.ofNat_add st.cursor 1).symm
        intro u hu
        dsimp only
        intro ax dx
        apply writeHi.assign hu dx
        intro v hv same
        apply writeLo.assign hv (same.1.trans ax)
        intro t inv regs
        have live : (st.read d.x d.tag d.payloads).active = true := by
          simp only [State.read, hs, ht, ↓reduceIte]; exact hs
        have slot : ∀ (s : Store 64 g) (v : W), (Expr.slot d.x).eval (s.put d.x v) = v := by
          simp [Expr.eval, Store.put]
        have overwrite : ∀ (s : Store 64 g) (v w : W), (s.put d.x v).put d.x w = s.put d.x w := by
          simp [Store.put]
        rw [State.perform, ite_eq_left live] at next
        simp only [State.read, hs, ht, ↓reduceIte, State.fill, Op.eval, slot, independent clean,
          overwrite, Ready] at next
        split at next
        case isFalse dead => exact False.elim (dead hs)
        apply next t inv
        rw [regs.1, same.1, ax]
        simp [Store.put, num]
        rfl
      · intro ht
        simp only [State.read, hs, ht, ↓reduceIte] at next
        unfold stop
        rw [ht]
        exact next

theorem Span.drawCode {a b : Stmt 64 g} {normal : Program}
    (h : Span p i j ((Compiler.drawCode pin opt l a b).getD normal))
    (run : Exec (.seq a b) st last) (hd : budget (.seq a b) ≤ e.cap)
    (next : Boundary pin e last p j P)
    (fallback : Span p i j normal → Boundary pin e st p i P) : Boundary pin e st p i P := by
  cases eq : Compiler.drawCode pin opt l a b <;> rw [eq] at h
  · exact fallback h
  obtain ⟨d, ok, emit⟩ := Option.bind_eq_some_iff.mp eq
  rw [recognized ok] at hd run
  apply Span.attempt h emit run hd
  unfold Ready Boundary at *
  split <;> rename_i live
  · rw [ite_eq_left live] at next
    exact fun t inv _ => next t inv
  · rwa [ite_eq_right live] at next

private theorem retryTail {threshold : Expr 64 g} {src : Operand .W64} {start body : Nat}
    (head : Span p start body (mark (l ++ "retry")))
    (pull : Span p body i code)
    (cmp : Span p i k (one (.cmp (reg .rax) src)))
    (back : Span p k j (one (.jcc .c (l ++ "retry"))))
    (emit : d.emit pin opt l = some code)
    (source : directSource pin {opt with direct := true, foldInputs := true} threshold = some src)
    (hd : budget d.body ≤ e.cap)
    (run : Exec (.loop (.lt (.slot d.lo) threshold) d.body) st last)
    (next : Boundary pin e last p j P) : Ready pin e d st p i P := by
  generalize eq : Stmt.loop (.lt (.slot d.lo) threshold) d.body = c at run
  induction run <;> cases eq
  · rename_i s hp
    cases hs : s.active with
    | false => simpa [Ready, Boundary, hs] using next
    | true =>
      rw [Ready, ite_eq_left hs]
      intro m iv lo
      apply cmp.compare (direct_value source iv)
      intro f _ cf
      apply back.jcc head.target
      simp only [Test.holds, hs, Bool.true_and, Test.eval, Expr.eval] at hp
      simp only [CondCode.interp, cf, lo, hp, Bool.false_eq_true, ↓reduceIte]
      exact next.resume hs _ iv
  · rename_i hp step _ _ ih
    obtain ⟨live, rejected⟩ := Bool.and_eq_true_iff.mp hp
    have again := pull.attempt emit step hd (ih next rfl)
    rw [Ready, ite_eq_left live]
    intro m iv lo
    apply cmp.compare (direct_value source iv)
    intro f _ cf
    apply back.jcc head.target
    simp only [Test.eval, Expr.eval] at rejected
    simp only [CondCode.interp, cf, lo, rejected, ↓reduceIte]
    exact head.label (again.resume live _ iv)

theorem Span.retryCode {a b : Stmt 64 g} {normal : Program}
    (h : Span p i j ((Compiler.retryCode pin opt l a b).getD normal))
    (run : Exec (.seq a b) st last) (hd : budget (.seq a b) ≤ e.cap)
    (next : Boundary pin e last p j P)
    (fallback : Span p i j normal → Boundary pin e st p i P) : Boundary pin e st p i P := by
  cases eq : Compiler.retryCode pin opt l a b <;> rw [eq] at h
  · exact fallback h
  unfold Compiler.retryCode at eq
  split at eq <;> try contradiction
  simp only [bind, Option.bind_eq_some_iff] at eq
  obtain ⟨d, ok, eq⟩ := eq
  split at eq <;> try contradiction
  rename_i matchBody
  obtain ⟨same, rfl⟩ := matchBody
  obtain ⟨_, source, eq⟩ := Option.bind_eq_some_iff.mp eq
  obtain ⟨_, emit, done⟩ := Option.bind_eq_some_iff.mp eq
  cases done
  rw [recognized ok, recognized same] at run hd
  rw [budget, maxBound] at hd
  cases run with
  | seq first retries =>
    obtain ⟨_, h, back⟩ := h.cut
    obtain ⟨_, h, cmp⟩ := h.cut
    obtain ⟨_, head, pull⟩ := h.cut
    have tail := retryTail head pull cmp back emit source hd.1 retries next
    exact (pull.attempt emit first hd.1 tail).move fun _ _ => head.label

end Kuno.Compiler
