import Kuno.Schedule.Liveness
import Kuno.Compiler.Decode

/-! Dead scalar elimination for the caller-visible contract. Only total,
pure operations can disappear. Tape, buffer and faulting operations stay. -/

namespace Kuno.Schedule
open Lang
variable {g : Shape} {s t : State 64 g} {xs ys out : Live}

def prune : Code g → Live → Code g
  | .op op, out => .op (pruneOp out op)
  | .read x k es, _ => .read x k es
  | .seq a b, out => .seq (prune a (backward true b out)) (prune b out)
  | .branch p a b, out => .branch p (prune a out) (prune b out)
  | .loop p a, out => .loop p (prune a (backward true (.loop p a) out))

/-- The suffix and all public state agree even on a stopped path. -/
structure Agree (xs : Live) (s t : State 64 g) : Prop where
  ctrl : s.store.control = t.store.control
  mem : s.store.mem = t.store.mem
  cursor : s.cursor = t.cursor
  tape : s.tape = t.tape
  slots : s.active = true → ∀ i : Slot g, i.val ∈ xs → s.store.slot[i.val] = t.store.slot[i.val]

namespace Agree

theorem refl (s : State 64 g) (xs : Live) : Agree xs s s :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩

private theorem weak (h : Agree xs s t) (sub : ∀ i : Slot g, i.val ∈ ys → i.val ∈ xs) :
    Agree ys s t :=
  { h with slots := fun a i hi => h.slots a i (sub i hi) }

private theorem active (h : Agree xs s t) : s.active = t.active := by
  simp [State.active, h.ctrl]

private theorem stopped (h : Agree xs s t) (hs : s.active = false) : Agree ys s t :=
  { h with slots := by simp [hs] }

private theorem left (h : Agree (union xs ys) s t) : Agree xs s t :=
  h.weak (by simp [union]; grind)

private theorem right (h : Agree (union xs ys) s t) : Agree ys s t :=
  h.weak (by simp [union]; grind)

private theorem values (h : Agree xs s t) (hs : s.active = true) (a : Expr 64 g)
    (need : ∀ i ∈ inputs a, i.val ∈ xs) : a.eval s.store = a.eval t.store := by
  induction a with
  | lit => rfl
  | slot i => exact h.slots hs i (need i List.mem_cons_self)
  | len => simp [Expr.eval, h.mem]
  | shr _ _ ih => rw [Expr.eval, ih need, Expr.eval]
  | add _ _ l r | sub _ _ l r | mask _ _ l r =>
    rw [Expr.eval, l (fun i hi => need i (List.mem_append_left _ hi)),
      r (fun i hi => need i (List.mem_append_right _ hi)), Expr.eval]

private theorem fields {es : List (Expr 64 g)} (h : Agree (reads es) s t) (hs : s.active = true) :
    es.map (Expr.eval s.store) = es.map (Expr.eval t.store) := by
  apply List.map_congr_left
  intro a ha
  exact h.values hs a (fun i hi => by
    unfold reads
    rw [List.mem_eraseDups]
    exact List.mem_map_of_mem (List.mem_flatMap.mpr ⟨a, ha, hi⟩))

private theorem test {q : Test 64 g} (h : Agree (guardReads q) s t) :
    q.holds s = q.holds t := by
  unfold Test.holds
  rw [← h.active]
  cases hs : s.active with
  | false => rfl
  | true =>
    simp only [Bool.true_and]
    induction q with
    | eq a b | lt a b =>
      have vals := fields (es := [a,b]) h hs
      simp only [List.map_cons, List.cons.injEq] at vals
      rw [Test.eval, vals.1, vals.2.1, Test.eval]
    | neg _ ih => rw [Test.eval, ih h, Test.eval]
    | both _ _ ia ib =>
      rw [Test.eval, ia h.left, ib h.right, Test.eval]

private def before (out : Live) (x : Slot g) := out.filter fun i => i != x.val

private theorem put {x : Slot g} (h : Agree (before out x) s t) (v : Word 64) :
    Agree out {s with store := s.store.put x v} {t with store := t.store.put x v} := by
  refine ⟨h.ctrl, h.mem, h.cursor, h.tape, ?_⟩
  intro hs i hi
  by_cases eq : x = i
  · subst i; simp [Store.put]
  have ne : x.val ≠ i.val := fun e => eq (Fin.ext e)
  simpa [Store.put, Vector.getElem_set_ne x.isLt i.isLt ne] using
    h.slots hs i (by simp [before, hi, Ne.symm ne])

private theorem drop {x : Slot g} (h : Agree (before out x) s t) (unused : x.val ∉ out) (v : Word 64) :
    Agree out {s with store := s.store.put x v} t := by
  refine ⟨h.ctrl, h.mem, h.cursor, h.tape, ?_⟩
  intro hs i hi
  have ne : x.val ≠ i.val := by grind
  simpa [Store.put, Vector.getElem_set_ne x.isLt i.isLt ne] using
    h.slots hs i (by simp [before, hi, Ne.symm ne])

private theorem pair {x y : Slot g}
    (h : Agree (union xs (out.filter fun i => ![x.val,y.val].contains i)) s t) :
    Agree (before (before out y) x) s t := by
  apply h.right.weak
  simp [before]

private theorem single {x : Slot g}
    (h : Agree (union xs (out.filter fun i => ![x.val].contains i)) s t) :
    Agree (before out x) s t := by
  apply h.right.weak
  simp [before]

private theorem finished (h : Agree xs s t) (ctrl : Control 64) (off : (ctrl == .running) = false) :
    Agree out {s with store := {s.store with control := ctrl}}
      {t with store := {t.store with control := ctrl}} :=
  ⟨rfl, h.mem, h.cursor, h.tape, by simp [State.active, off]⟩

private theorem op {a : Op 64 g} (h : Agree (backward true (.op a) out) s t) :
    Agree out (s.perform a) (t.perform (pruneOp out a)) := by
  simp only [State.perform, ← h.active]
  split
  case isFalse h' => exact h.stopped (Bool.eq_false_iff.mpr h')
  rename_i hs
  cases a <;> simp only [backward, effects, pruneOp, ↓reduceIte] at h <;> simp only [pruneOp, Op.eval]
  case skip => exact h.right.weak (by simp)
  case set x a =>
    by_cases used : x.val ∈ out <;> simp only [used, ↓reduceIte, effects] at h ⊢
    · have eq := fields (es := [a]) h.left hs
      simp only [List.map_cons, List.cons.injEq] at eq
      rw [eq.1]
      exact h.single.put _
    · exact h.single.drop used _
  case mulWide x y a b =>
    by_cases used : x.val ∈ out ∨ y.val ∈ out <;> simp only [used, ↓reduceIte, effects] at h ⊢
    · have eq := fields (es := [a,b]) h.left hs
      simp only [List.map_cons, List.cons.injEq] at eq
      rw [eq.1, eq.2.1]
      exact (h.pair.put _).put _
    · obtain ⟨ux, uy⟩ := not_or.mp used
      exact (h.pair.drop (by simp [before, ux]) _).drop uy _
  case divRem x y a b =>
    have eq := fields (es := [a,b]) h.left hs
    simp only [List.map_cons, List.cons.injEq] at eq
    rw [eq.1, eq.2.1]
    split
    · refine h.finished _ ?_ <;> rfl
    · exact (h.pair.put _).put _
  case ctz x a =>
    have eq := fields (es := [a]) h.left hs
    simp only [List.map_cons, List.cons.injEq] at eq
    rw [eq.1]
    split
    · refine h.finished _ ?_ <;> rfl
    · exact h.single.put _
  case load x a i =>
    have eq := fields (es := [i]) h.left hs
    simp only [List.map_cons, List.cons.injEq] at eq
    rw [eq.1, h.mem]
    split
    · exact h.single.put _
    · exact ⟨rfl, rfl, h.cursor, h.tape, by simp [State.active]⟩
  case store a i v =>
    have eq := fields (es := [i,v]) h.left hs
    simp only [List.map_cons, List.cons.injEq] at eq
    rw [eq.1, eq.2.1, h.mem]
    split
    · exact ⟨rfl, rfl, h.cursor, h.tape, by simp [State.active]⟩
    split
    · exact ⟨h.ctrl, rfl, h.cursor, h.tape, (h.right.weak (ys := out) (by simp)).slots⟩
    · exact ⟨rfl, rfl, h.cursor, h.tape, by simp [State.active]⟩
  case ret tag es =>
    rw [h.fields hs]
    refine h.finished _ ?_ <;> rfl

private theorem read {x : Slot g} {tag : String} {es : List (Expr 64 g)}
    (h : Agree (backward true (.read x tag es) out) s t) :
    Agree out (s.read x tag es) (t.read x tag es) := by
  simp only [State.read, ← h.active]
  split
  case isFalse hs => exact h.stopped (Bool.eq_false_iff.mpr hs)
  rename_i hs
  simp only [backward, effects] at h
  rw [h.tape]
  split
  · rw [fields (es := es) h.left hs]
    exact ⟨rfl, h.mem, h.cursor, rfl, by simp [State.active]⟩
  · rename_i u us _
    exact ⟨h.ctrl, h.mem, congrArg (· + 1) h.cursor, rfl, (h.single.put (.ofFin u)).slots⟩

end Agree

/-- Even if the heuristic exhausts its fuel, the loop invariant includes
every slot needed by the guard, continuation and next iteration. -/
private theorem fixClosed (step : Live → Live) (n : Nat) (i : Slot g)
    (h : i.val ∈ xs ∨ i.val ∈ step (fixLive g.slots step n xs)) :
    i.val ∈ fixLive g.slots step n xs := by
  induction n generalizing xs with
  | zero => exact List.mem_range.mpr i.isLt
  | succ n ih =>
    simp only [fixLive] at h ⊢
    split at h
    · rename_i fixed
      rw [ite_eq_left fixed]
      exact h.elim id fun hi => by simpa using List.all_eq_true.mp fixed _ hi
    · rename_i more
      rw [ite_eq_right more]
      exact ih (h.imp_left fun hi => by simp [union, hi])

private theorem loopAgree {q : Test 64 g} {a : Code g}
    (h : Agree (backward true (.loop q a) out) s t) :
    Agree (guardReads q) s t ∧ Agree out s t ∧
    Agree (backward true a (backward true (.loop q a) out)) s t := by
  simp only [backward] at h ⊢
  exact ⟨h.weak fun i hi => fixClosed _ _ i (.inl (by simp [union, hi])),
    h.weak fun i hi => fixClosed _ _ i (.inl (by simp [union, hi])),
    h.weak fun i hi => fixClosed _ _ i (.inr hi)⟩

/-- Per-tape simulation. Dead values may differ only outside live ranges. -/
theorem prune_correct {c : Code g} {u : State 64 g}
    (run : Exec c s u) (h : Agree (backward true c out) s t) :
    ∃ v, Exec (prune c out) t v ∧ Agree out u v := by
  induction run generalizing t out with
  | op => exact ⟨_, .op .., h.op⟩
  | read => exact ⟨_, .read .., h.read⟩
  | seq _ _ ia ib =>
    simp only [backward] at h
    obtain ⟨_, ra, ha⟩ := ia h
    obtain ⟨_, rb, hb⟩ := ib ha
    exact ⟨_, .seq ra rb, hb⟩
  | yes hp _ ih =>
    simp only [backward] at h
    obtain ⟨_, ra, ha⟩ := ih h.right.left
    exact ⟨_, .yes (h.left.test.symm.trans hp) ra, ha⟩
  | no hp _ ih =>
    simp only [backward] at h
    obtain ⟨_, rb, hb⟩ := ih h.right.right
    exact ⟨_, .no (h.left.test.symm.trans hp) rb, hb⟩
  | stop hp =>
    obtain ⟨guard, done, _⟩ := loopAgree h
    exact ⟨_, .stop (guard.test.symm.trans hp), done⟩
  | step hp _ _ body again =>
    obtain ⟨guard, _, before⟩ := loopAgree h
    obtain ⟨_, ra, ha⟩ := body before
    obtain ⟨_, rb, hb⟩ := again ha
    exact ⟨_, .step (guard.test.symm.trans hp) ra rb, hb⟩

open Compiler

/-- Recheck definite initialization and the original frame capacity after
pruning. A conservative rejection keeps the already checked original tree. -/
structure Pruned (f : Entry 64 g) where
  entry : Entry 64 g
  fits : budget entry.body ≤ budget f.body
  sound : ∀ {s t}, Exec f.body s t → ∃ u, Exec entry.body s u ∧ Agree [] t u

def eliminate (f : Entry 64 g) : Pruned f :=
  let c := prune f.body []
  if ok : c.valid = true ∧ budget c ≤ budget f.body then
    ⟨⟨c, ok.1⟩, ok.2, fun run => prune_correct run (.refl ..)⟩
  else ⟨f, Nat.le_refl _, fun run => ⟨_, run, .refl ..⟩⟩

theorem Agree.final {e : Env g} {m : MachineData} (h : Agree xs s t)
    (post : Final e t m true) : Final e s m true := by
  refine ⟨post.stack, post.direction, post.preserved, h.ctrl.symm ▸ post.code,
    h.cursor.symm ▸ post.cursor, ?_, ?_⟩
  · rw [h.ctrl]; exact post.fields
  · obtain ⟨_, _, _, _, _, _, _, size, data, _, _, count, tape⟩ := post.memory
    rw [← h.mem] at size data
    rw [← h.cursor, ← h.tape] at count tape
    exact { post.memory with size, data, count, tape, slot := by simp [privateCells] }

end Kuno.Schedule
