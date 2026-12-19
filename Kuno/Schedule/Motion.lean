import Kuno.Schedule.Rewrite

/-! Guarded motion of pure loop-invariant expressions. -/

namespace Kuno.Schedule
open Lang

variable {w : Nat} {g : Shape} {p : Test w g} {c : Stmt w g} {x : Slot g}
  {e : Expr w g} {s t : State w g}

def writes : Stmt w g → List (Slot g)
  | .op (.set y _) | .op (.ctz y _) | .op (.load y ..) | .read y .. => [y]
  | .op (.mulWide y z ..) | .op (.divRem y z ..) => [y, z]
  | .seq a b | .branch _ a b => writes a ++ writes b
  | .loop _ a => writes a
  | _ => []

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

private theorem evalControl (s : Store w g) (k : Control w) (a : Expr w g) :
    a.eval {s with control := k} = a.eval s := by
  induction a with
  | add _ _ l r | sub _ _ l r | mask _ _ l r => rw [Expr.eval, l, r, Expr.eval]
  | shr _ _ ih => rw [Expr.eval, ih, Expr.eval]
  | _ => rfl

private theorem stable (run : Exec c s t) (h : ∀ y ∈ writes c, y ∉ inputs e) :
    e.eval t.store = e.eval s.store := by
  induction run with
  | op a s =>
    simp only [State.perform]
    split
    · cases a <;> simp only [writes, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at h <;> simp only [Op.eval]
      all_goals repeat' first | rfl | split | apply evalStore | apply evalControl |
        (rw [independent (by first | exact h | exact h.1 | exact h.2)])
    · rfl
  | read x k es s =>
    have hx : x ∉ inputs e := h _ (by simp [writes])
    simp only [State.read]
    split
    · split
      · apply evalControl
      · exact independent hx _
    · rfl
  | seq _ _ ha hb =>
    rw [hb (fun y hy => h y (List.mem_append_right _ hy))]
    exact ha (fun y hy => h y (List.mem_append_left _ hy))
  | yes _ _ ha => exact ha (fun y hy => h y (List.mem_append_left _ hy))
  | no _ _ hb => exact hb (fun y hy => h y (List.mem_append_right _ hy))
  | stop => rfl
  | step _ _ _ ha hb => exact (hb h).trans (ha h)

private def Fixed (x : Slot g) (e : Expr w g) (s : State w g) :=
  s.store.slot[x.val] = e.eval s.store

private theorem preserved (run : Exec c s t)
    (clean : ∀ y ∈ writes c, y ∉ x :: inputs e) (h : Fixed x e s) : Fixed x e t := by
  have keep := stable (e := .slot x) run (fun y hy mem => clean y hy (by
    simp only [inputs, List.mem_singleton] at mem
    simp [mem]))
  exact keep.trans (h.trans (stable run (fun y hy mem => clean y hy (List.mem_cons_of_mem _ mem))).symm)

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

end Kuno.Schedule
