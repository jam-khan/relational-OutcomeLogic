import Kuno.Lang.Run

/-! Local transformations preserve whole executions in both directions. -/

namespace Kuno.Schedule

open Lang
variable {w : Nat} {g : Shape} {a b c d : Stmt w g} {p : Test w g}
  {s t : State w g}

/-- Exact equivalence sees every field, including the unread suffix and private store. -/
def Same (a b : Stmt w g) : Prop := ∀ s t, Exec a s t ↔ Exec b s t

theorem Same.refl (a : Stmt w g) : Same a a := fun _ _ => Iff.rfl

theorem Same.trans (h : Same a b) (k : Same b c) : Same a c :=
  fun s t => (h s t).trans (k s t)

theorem seq_iff : Exec (.seq a b) s t ↔ ∃ u, Exec a s u ∧ Exec b u t := by
  constructor
  · intro h
    cases h with
    | seq r q => exact ⟨_, r, q⟩
  · rintro ⟨_, r, q⟩
    exact .seq r q

theorem branch_iff : Exec (.branch p a b) s t ↔
    (p.holds s = true ∧ Exec a s t) ∨ (p.holds s = false ∧ Exec b s t) := by
  constructor
  · intro h
    cases h with
    | yes e r => exact .inl ⟨e, r⟩
    | no e r => exact .inr ⟨e, r⟩
  · rintro (⟨e, r⟩ | ⟨e, r⟩)
    · exact .yes e r
    · exact .no e r

theorem group (a b c : Stmt w g) :
    Same (.seq a (.seq b c)) (.seq (.seq a b) c) := by
  intro s t
  simp only [seq_iff]
  constructor
  · rintro ⟨u, h, v, k, l⟩
    exact ⟨v, ⟨u, h, k⟩, l⟩
  · rintro ⟨v, ⟨u, h, k⟩, l⟩
    exact ⟨u, h, v, k, l⟩

theorem Same.seq (h : Same a b) (k : Same c d) : Same (.seq a c) (.seq b d) := by
  intro s t
  unfold Same at h k
  simp only [seq_iff, h, k]

theorem Same.branch (p : Test w g) (h : Same a b) (k : Same c d) :
    Same (.branch p a c) (.branch p b d) := by
  intro s t
  unfold Same at h k
  simp only [branch_iff, h, k]

theorem loop_ind {motive : State w g → State w g → Prop}
    (stop : ∀ s, p.holds s = false → motive s s)
    (step : ∀ s u t, p.holds s = true → Exec a s u → motive u t → motive s t)
    (run : Exec (.loop p a) s t) : motive s t := by
  generalize he : Stmt.loop p a = loop at run
  induction run <;> cases he
  · exact stop _ (by assumption)
  · apply step _ _ _ (by assumption) (by assumption)
    rename_i ih
    exact ih rfl

theorem Same.loop (p : Test w g) (h : Same a b) : Same (.loop p a) (.loop p b) := by
  intro s t
  constructor
  · exact loop_ind (motive := Exec (.loop p b)) (fun _ hp => .stop hp)
      (fun s u _ hp r ih => .step hp ((h s u).mp r) ih)
  · exact loop_ind (motive := Exec (.loop p a)) (fun _ hp => .stop hp)
      (fun s u _ hp r ih => .step hp ((h s u).mpr r) ih)

theorem skip : Exec (.op .skip) s s := by
  simpa [State.perform, Op.eval] using (Exec.op .skip s)

theorem skip_eq (r : Exec (.op .skip) s t) : t = s := r.deterministic skip

/-- Move a guarded first iteration outside a loop. -/
theorem peel (p : Test w g) (a : Stmt w g) :
    Same (.loop p a) (.branch p (.seq a (.loop p a)) (.op .skip)) := by
  intro s t
  rw [branch_iff, seq_iff]
  constructor
  · intro r
    cases r with
    | stop hp => exact .inr ⟨hp, skip⟩
    | step hp r k => exact .inl ⟨hp, _, r, k⟩
  · rintro (⟨hp, _, r, k⟩ | ⟨hp, r⟩)
    · exact .step hp r k
    · rw [skip_eq r]
      exact .stop hp

/-- Re-test after the first copy. A request, fault, or return makes the test false. -/
def twice (p : Test w g) (a : Stmt w g) := Stmt.seq a (.branch p a (.op .skip))

theorem unroll (p : Test w g) (a : Stmt w g) :
    Same (.loop p a) (.loop p (twice p a)) := by
  intro s t
  let loop := Stmt.loop p (twice p a)
  constructor
  · intro r
    suffices Exec loop s t ∧ Exec (.seq (.branch p a (.op .skip)) loop) s t from this.1
    apply loop_ind (p := p) (a := a) _ _ r
    · exact fun _ hp => ⟨.stop hp, .seq (.no hp skip) (.stop hp)⟩
    · rintro _ _ _ hp ra ⟨even, odd⟩
      obtain ⟨_, rb, rc⟩ := seq_iff.mp odd
      exact ⟨.step hp (.seq ra rb) rc, .seq (.yes hp ra) even⟩
  · apply loop_ind (motive := Exec (.loop p a)) (fun _ hp => .stop hp)
    intro s u t hp r ih
    obtain ⟨m, ra, rb⟩ := seq_iff.mp r
    apply Exec.step hp ra
    rcases branch_iff.mp rb with ⟨hq, r⟩ | ⟨_, r⟩
    · exact .step hq r ih
    · rw [skip_eq r] at ih
      exact ih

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

theorem op_iff {a : Op w g} :
    Exec (.op a) s t ↔ s.perform a = t :=
  ⟨fun h => (Exec.op ..).deterministic h, fun h => h ▸ Exec.op ..⟩

theorem two_ops {u v : Op w g} :
    Exec (.seq (.op u) (.op v)) s t ↔ (s.perform u).perform v = t := by
  simp only [seq_iff, op_iff, exists_eq_left']

/-- Exchange two total scalar assignments with disjoint writes and no dependencies. -/
theorem interchange {x y : Slot g} {u v : Expr w g}
    (xy : x ≠ y) (hu : y ∉ inputs u) (hv : x ∉ inputs v) :
    Same (.seq (.op (.set x u)) (.op (.set y v))) (.seq (.op (.set y v)) (.op (.set x u))) := by
  intro s t
  rw [two_ops, two_ops]
  cases h : s.active
  · simp [State.perform, h]
  · have eq (z : Slot g) (n : Word w) : ({s with store := s.store.put z n}).active = true := h
    simp only [State.perform, h, Op.eval, eq, ↓reduceIte, independent hu, independent hv]
    have comm (a b : Word w) :
        (s.store.put x a).put y b = (s.store.put y b).put x a := by
      simp only [Store.put]
      congr 1
      ext i
      have ne : x.val ≠ y.val := fun e => xy (Fin.ext e)
      simp [Vector.getElem_set]
      grind
    rw [comm]

/-- A second load from the same address can use the first value. The original
bounds check remains, so an invalid index produces exactly the same fault. -/
theorem forwardLoad {x y : Slot g} {a : Buffer g} {i : Expr w g} (safe : x ∉ inputs i) :
    Same (.seq (.op (.load x a i)) (.op (.load y a i)))
      (.seq (.op (.load x a i)) (.op (.set y (.slot x)))) := by
  intro s t
  rw [two_ops, two_ops]
  cases h : s.active
  · simp [State.perform, h]
  · cases he : s.store.mem[a.val][(i.eval s.store).toNat]? with
    | none =>
      simp only [State.perform, h, Op.eval, he, ↓reduceIte]
      rfl
    | some v =>
      simp only [State.perform, h, Op.eval, he, ↓reduceIte, independent safe]
      simp [Store.put, Expr.eval, he]

/-- An overwritten scalar is dead only if the replacement ignores it.
Do not remove a possibly faulting operation or any write visible on exit. -/
theorem deadSet {x : Slot g} {a b : Expr w g} (h : x ∉ inputs b) :
    Same (.seq (.op (.set x a)) (.op (.set x b))) (.op (.set x b)) := by
  intro s t
  rw [two_ops, op_iff]
  cases hs : s.active
  · simp [State.perform, hs]
  · have eq (z : Word w) : ({s with store := s.store.put x z}).active = true := hs
    simp only [State.perform, hs, eq, Op.eval, ↓reduceIte, independent h]
    simp [Store.put]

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

/-- Reuse the value written by a store. A failed store still stops the program. -/
theorem forwardStore (x : Slot g) (a : Buffer g) (i v : Expr w g) :
    Same (.seq (.op (.store a i v)) (.op (.load x a i)))
      (.seq (.op (.store a i v)) (.op (.set x v))) := by
  intro s t
  rw [two_ops, two_ops]
  cases hs : s.active
  · simp [State.perform, hs]
  simp only [State.perform, hs, Op.eval, ↓reduceIte]
  split
  · rfl
  split
  · rename_i bound
    simp [evalStore, bound]
  · rfl

end Kuno.Schedule
