import Kuno.Lang.Run

/-! Dependency facts shared by scheduling and the compiler's bounds analysis. -/

namespace Kuno.Lang
variable {w : Nat} {g : Shape} {c : Stmt w g} {e : Expr w g} {s t : State w g}

/-- The dependency check is computed from the expression, never supplied by a caller. -/
def inputs : Expr w g → List (Slot g)
  | .lit _ | .len _ => []
  | .slot x => [x]
  | .shr e _ => inputs e
  | .add a b | .sub a b | .mask a b => inputs a ++ inputs b

theorem independent {x : Slot g} {v : Word w} {e : Expr w g} (h : x ∉ inputs e)
    (s : Store w g) : e.eval (s.put x v) = e.eval s := by
  induction e with
  | slot y =>
    have ne : x.val ≠ y.val := fun eq => h (by simp [inputs, Fin.ext eq])
    simp [Expr.eval, Store.put, Vector.getElem_set_ne x.isLt y.isLt ne]
  | add _ _ l r | sub _ _ l r | mask _ _ l r =>
    simp only [inputs, List.mem_append, not_or] at h
    rw [Expr.eval, l h.1, r h.2, Expr.eval]
  | shr _ _ ih => rw [Expr.eval, ih h, Expr.eval]
  | _ => rfl

/-- Scalar expressions depend on buffer lengths but cannot read buffer contents. -/
theorem evalStore (s : Store w g) (a : Buffer g) (i : Nat) (v : Word w) (e : Expr w g) :
    e.eval {s with mem := s.mem.set a.val (s.mem[a.val].setIfInBounds i v)} = e.eval s := by
  induction e with
  | len b =>
    by_cases h : a.val = b.val
    · simp [Expr.eval, h]
    · simp [Expr.eval, Vector.getElem_set_ne a.isLt b.isLt h]
  | add _ _ l r | sub _ _ l r | mask _ _ l r => rw [Expr.eval, l, r, Expr.eval]
  | shr _ _ ih => rw [Expr.eval, ih, Expr.eval]
  | _ => rfl

def writes : Stmt w g → List (Slot g)
  | .op (.set y _) | .op (.ctz y _) | .op (.load y ..) | .read y .. => [y]
  | .op (.mulWide y z ..) | .op (.divRem y z ..) => [y, z]
  | .seq a b | .branch _ a b => writes a ++ writes b
  | .loop _ a => writes a
  | _ => []

private theorem evalControl (s : Store w g) (k : Control w) (a : Expr w g) :
    a.eval {s with control := k} = a.eval s := by
  induction a with
  | add _ _ l r | sub _ _ l r | mask _ _ l r => rw [Expr.eval, l, r, Expr.eval]
  | shr _ _ ih => rw [Expr.eval, ih, Expr.eval]
  | _ => rfl

theorem Exec.stable (run : Exec c s t) (h : ∀ y ∈ writes c, y ∉ inputs e) :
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

/-- Stores can replace elements but cannot resize a buffer. -/
theorem Exec.bufferSize (run : Exec c s t) (b : Buffer g) :
    t.store.mem[b.val].size = s.store.mem[b.val].size := by
  induction run with
  | op a s =>
    unfold State.perform
    split
    · cases a <;> simp only [Op.eval] <;> try rfl
      case load x a i =>
        have same : ((Op.load x a i).eval s.store).mem = s.store.mem := by
          simp only [Op.eval]
          split <;> rfl
        exact congrArg (fun m => m[b.val].size) same
      case store a i v =>
        split
        · rfl
        split
        · by_cases h : a.val = b.val
          · simp [h]
          · simp [Vector.getElem_set_ne a.isLt b.isLt h]
        · rfl
      all_goals split <;> rfl
    · rfl
  | read => unfold State.read; split <;> first | rfl | (split <;> rfl)
  | seq _ _ h k | step _ _ _ h k => exact k.trans h
  | yes _ _ h | no _ _ h => exact h
  | stop => rfl

theorem Exec.active_start (run : Exec c s t) (ht : t.active = true) : s.active = true := by
  induction run with
  | op | read =>
    first | unfold State.perform at ht | unfold State.read at ht
    split at ht <;> assumption
  | seq _ _ h k | step _ _ _ h k => exact h (k ht)
  | yes _ _ h | no _ _ h => exact h ht
  | stop => exact ht

end Kuno.Lang
