import Kuno.Schedule.Rewrite

/-! Guarded motion of pure loop-invariant expressions. -/

namespace Kuno.Schedule
open Lang

variable {w : Nat} {g : Shape} {p : Test w g} {c : Stmt w g} {x : Slot g}
  {e : Expr w g} {s t : State w g}

export Lang (writes)

def testInputs : Test w g → List (Slot g)
  | .eq a b | .lt a b => inputs a ++ inputs b
  | .neg t => testInputs t
  | .both a b => testInputs a ++ testInputs b

private theorem guardStable (h : x ∉ testInputs p) (s : Store w g) (v : Word w) :
    p.eval (s.put x v) = p.eval s := by
  induction p with
  | eq a b | lt a b =>
    simp only [testInputs, List.mem_append, not_or] at h
    rw [Test.eval, independent h.1, independent h.2, Test.eval]
  | neg _ ih => rw [Test.eval, ih h, Test.eval]
  | both _ _ ha hb =>
    simp only [testInputs, List.mem_append, not_or] at h
    rw [Test.eval, ha h.1, hb h.2, Test.eval]

private def Fixed (x : Slot g) (e : Expr w g) (s : State w g) :=
  s.store.slot[x.val] = e.eval s.store

private theorem preserved (run : Exec c s t)
    (clean : ∀ y ∈ writes c, y ∉ x :: inputs e) (h : Fixed x e s) : Fixed x e t := by
  have keep := run.stable (e := .slot x) (fun y hy mem => clean y hy (by
    simp only [inputs, List.mem_singleton] at mem
    simp [mem]))
  exact keep.trans (h.trans (run.stable (fun y hy mem => clean y hy (List.mem_cons_of_mem _ mem))).symm)

private theorem noop (h : Fixed x e s) : s.perform (.set x e) = s := by
  unfold Fixed at h
  simp [State.perform, Op.eval, ← h, Store.put]

/-- Once initialized, the assignment can be dropped on every back edge. -/
private theorem residual (clean : ∀ y ∈ writes c, y ∉ x :: inputs e) (h : Fixed x e s) :
    Exec (.loop p (.seq (.op (.set x e)) c)) s t ↔ Exec (.loop p c) s t := by
  constructor
  · intro r
    refine loop_ind (motive := fun s t => Fixed x e s → Exec (.loop p c) s t)
      (fun _ hp _ => .stop hp) ?_ r h
    intro s u t hp body ih fix
    obtain ⟨_, set, rest⟩ := seq_iff.mp body
    rw [← op_iff.mp set, noop fix] at rest
    exact .step hp rest (ih (preserved rest clean fix))
  · intro r
    refine loop_ind (motive := fun s t => Fixed x e s →
      Exec (.loop p (.seq (.op (.set x e)) c)) s t) (fun _ hp _ => .stop hp) ?_ r h
    intro s u t hp body ih fix
    exact .step hp (.seq (op_iff.mpr (noop fix)) body) (ih (preserved body clean fix))

/-- Guard the hoisted write so that a zero-trip loop retains all private slots. -/
theorem hoist (guard : x ∉ testInputs p) (indep : x ∉ inputs e)
    (clean : ∀ y ∈ writes c, y ∉ x :: inputs e) :
    Same (.loop p (.seq (.op (.set x e)) c))
      (.branch p (.seq (.op (.set x e)) (.loop p c)) (.op .skip)) := by
  intro s t
  cases hp : p.holds s with
  | false =>
    constructor
    · intro r
      rw [r.deterministic (.stop hp)]
      exact .no hp skip
    · intro r
      rw [r.deterministic (.no hp skip)]
      exact .stop hp
  | true =>
    have hs := (Bool.and_eq_true_iff.mp hp).1
    have fix : Fixed x e (s.perform (.set x e)) := by
      simp only [Fixed, State.perform, hs, ↓reduceIte, Op.eval, independent indep]
      simp [Store.put]
    have test : p.holds (s.perform (.set x e)) = true := by
      simp only [Test.holds, State.perform, hs, ↓reduceIte, Op.eval, guardStable guard]
      exact hp
    constructor
    · intro r
      cases r with
      | stop no => simp [hp] at no
      | step _ body tail =>
        obtain ⟨_, set, rest⟩ := seq_iff.mp body
        rw [← op_iff.mp set] at rest
        exact .yes hp (.seq (.op ..) (.step test rest
          ((residual clean (preserved rest clean fix)).mp tail)))
    · intro r
      cases r with
      | no no => simp [hp] at no
      | yes _ body =>
        obtain ⟨_, set, loop⟩ := seq_iff.mp body
        rw [← op_iff.mp set] at loop
        cases loop with
        | stop no => simp [test] at no
        | step _ rest tail =>
          exact .step hp (.seq (.op ..) rest)
            ((residual clean (preserved rest clean fix)).mpr tail)

/-- A nonempty guard lets the allocator place the prologue on the taken
path. Zero-trip executions see neither a write nor a register save. -/
theorem enterLoop (p : Test w g) (c : Stmt w g) :
    Same (.loop p c) (.branch p (.loop p c) (.op .skip)) := by
  intro s t
  rw [branch_iff]
  cases hp : p.holds s
  · simp only [Bool.false_eq_true, false_and, true_and, false_or]
    constructor
    · intro r; rw [r.deterministic (.stop hp)]; exact skip
    · intro r; rw [skip_eq r]; exact .stop hp
  · simp

/-- Two identical source paths allow the compiler to use a stronger
precondition in one version. A failed test runs the entire original path. -/
theorem version (p : Test w g) (c : Stmt w g) : Same c (.branch p c c) := by
  intro s t
  rw [branch_iff]
  cases p.holds s <;> simp

private theorem fixedTest (run : Exec c s t)
    (clean : ∀ x ∈ writes c, x ∉ testInputs p) :
    p.eval t.store = p.eval s.store := by
  induction p with
  | eq a b | lt a b =>
    simp only [testInputs, List.mem_append, not_or] at clean
    rw [Test.eval, run.stable (fun x hx => (clean x hx).1),
      run.stable (fun x hx => (clean x hx).2), Test.eval]
  | both _ _ ia ib =>
    simp only [testInputs, List.mem_append, not_or] at clean
    rw [Test.eval, ia (fun x hx => (clean x hx).1), ib (fun x hx => (clean x hx).2), Test.eval]
  | neg _ ih => rw [Test.eval, ih clean, Test.eval]

private theorem specializeLoop {q : Test w g} {d : Stmt w g} {v : Bool}
    (clean : ∀ x ∈ writes c, x ∉ testInputs p)
    (step : ∀ s t, s.active = true → p.eval s.store = v → (Exec c s t ↔ Exec d s t))
    (init : p.eval s.store = v) : Exec (.loop q c) s t ↔ Exec (.loop q d) s t := by
  constructor
  · intro run
    refine loop_ind (motive := fun s t => p.eval s.store = v → Exec (.loop q d) s t)
      (fun _ h _ => .stop h) ?_ run init
    intro s u t h r ih val
    exact .step h ((step s u (Bool.and_eq_true_iff.mp h).1 val).mp r)
      (ih ((fixedTest r clean).trans val))
  · intro run
    refine loop_ind (motive := fun s t => p.eval s.store = v → Exec (.loop q c) s t)
      (fun _ h _ => .stop h) ?_ run init
    intro s u t h r ih val
    have old := (step s u (Bool.and_eq_true_iff.mp h).1 val).mpr r
    exact .step h old (ih ((fixedTest old clean).trans val))

/-- Unswitch the invariant part of a conjunction. The remaining test
can still depend on the induction variable and change every iteration. -/
theorem unswitch {q r : Test w g} {a b : Stmt w g}
    (clean : ∀ x ∈ writes (.branch (.both p r) a b), x ∉ testInputs p) :
    Same (.loop q (.branch (.both p r) a b))
      (.branch p (.loop q (.branch r a b)) (.loop q b)) := by
  intro s t
  rw [branch_iff]
  cases live : s.active with
  | false =>
    have off : q.holds s = false := by simp [Test.holds, live]
    simp only [Test.holds, live, Bool.false_and, Bool.false_eq_true, false_and, false_or, true_and]
    constructor <;> intro run <;> rw [run.deterministic (.stop off)] <;> exact .stop off
  | true =>
    simp only [Test.holds, live, Bool.true_and]
    cases test : p.eval s.store <;> simp only [Bool.false_eq_true, Bool.true_eq_false,
      true_and, false_and, or_false, false_or]
    · apply specializeLoop clean _ test
      intro s t hs h
      simp [branch_iff, Test.holds, hs, Test.eval, h]
    · apply specializeLoop clean _ test
      intro s t hs h
      simp [branch_iff, Test.holds, hs, Test.eval, h]

end Kuno.Schedule
