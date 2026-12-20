import Kuno.Schedule.Color
import Kuno.Compiler.Decode

/-! Dead scalar elimination for the caller-visible contract. Only total,
pure operations can disappear. Tape, buffer and faulting operations stay. -/

namespace Kuno.Schedule
open Lang
variable {g : Shape} {s t : State 64 g} {xs ys out : Live}

/-- The suffix and all public state agree even on a stopped path. -/
structure Agree (xs : Live) (s t : State 64 g) (ρ : Homes g := id) : Prop where
  ctrl : s.store.control = t.store.control
  mem : s.store.mem = t.store.mem
  cursor : s.cursor = t.cursor
  tape : s.tape = t.tape
  slots : s.active = true → ∀ i : Slot g, i.val ∈ xs → s.store.slot[i.val] = t.store.slot[(ρ i).val]

namespace Agree

theorem refl (s : State 64 g) (xs : Live) : Agree xs s s :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩

private theorem changeHomes {ρ σ : Homes g} (h : Agree xs s t ρ)
    (eq : ∀ i : Slot g, i.val ∈ xs → ρ i = σ i) : Agree xs s t σ :=
  { h with slots := fun a i hi =>
      (h.slots a i hi).trans (congrArg (fun x : Slot g => t.store.slot[x.val]) (eq i hi)) }

variable {ρ : Homes g}

private theorem weak (h : Agree xs s t ρ) (sub : ∀ i : Slot g, i.val ∈ ys → i.val ∈ xs) :
    Agree ys s t ρ :=
  { h with slots := fun a i hi => h.slots a i (sub i hi) }

private theorem active (h : Agree xs s t ρ) : s.active = t.active := by
  simp [State.active, h.ctrl]

private theorem stopped (h : Agree xs s t ρ) (hs : s.active = false) : Agree ys s t ρ :=
  { h with slots := by simp [hs] }

private theorem left (h : Agree (union xs ys) s t ρ) : Agree xs s t ρ :=
  h.weak (by simp [union]; grind)

private theorem right (h : Agree (union xs ys) s t ρ) : Agree ys s t ρ :=
  h.weak (by simp [union]; grind)

private theorem values (h : Agree xs s t ρ) (hs : s.active = true) (a : Expr 64 g)
    (need : ∀ i ∈ inputs a, i.val ∈ xs) : a.eval s.store = (moveExpr ρ a).eval t.store := by
  induction a <;> simp only [moveExpr]
  case lit => rfl
  case slot i => exact h.slots hs i (need i List.mem_cons_self)
  case len => simp [Expr.eval, h.mem]
  case shr ih => rw [Expr.eval, ih need, Expr.eval]
  all_goals
    rename_i l r
    rw [Expr.eval, l (fun i hi => need i (List.mem_append_left _ hi)),
      r (fun i hi => need i (List.mem_append_right _ hi)), Expr.eval]

private theorem fields {es : List (Expr 64 g)} (h : Agree (reads es) s t ρ) (hs : s.active = true) :
    es.map (Expr.eval s.store) = (es.map (moveExpr ρ)).map (Expr.eval t.store) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro a ha
  exact h.values hs a (fun i hi => by
    unfold reads
    rw [List.mem_eraseDups]
    exact List.mem_map_of_mem (List.mem_flatMap.mpr ⟨a, ha, hi⟩))

private theorem test {q : Test 64 g} (h : Agree (guardReads q) s t ρ) :
    q.holds s = (moveTest ρ q).holds t := by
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
      rw [moveTest, Test.eval, vals.1, vals.2.1, Test.eval]
    | neg _ ih => rw [moveTest, Test.eval, ih h, Test.eval]
    | both _ _ ia ib =>
      rw [moveTest, Test.eval, ia h.left, ib h.right, Test.eval]

private def before (out : Live) (x : Slot g) := out.filter fun i => i != x.val

private theorem put {x : Slot g} (h : Agree (before out x) s t ρ) (sep : Separate ρ out x) (v : Word 64) :
    Agree out {s with store := s.store.put x v} {t with store := t.store.put (ρ x) v} ρ := by
  refine ⟨h.ctrl, h.mem, h.cursor, h.tape, ?_⟩
  intro hs i hi
  by_cases eq : x = i
  · subst i; simp [Store.put]
  have ne : x.val ≠ i.val := fun e => eq (Fin.ext e)
  have diff : (ρ x).val ≠ (ρ i).val := fun e => sep i hi eq (Fin.ext e)
  simpa [Store.put, Vector.getElem_set_ne x.isLt i.isLt ne,
    Vector.getElem_set_ne (ρ x).isLt (ρ i).isLt diff] using
    h.slots hs i (by simp [before, hi, Ne.symm ne])

private theorem drop {x : Slot g} (h : Agree (before out x) s t ρ) (unused : x.val ∉ out) (v : Word 64) :
    Agree out {s with store := s.store.put x v} t ρ := by
  refine ⟨h.ctrl, h.mem, h.cursor, h.tape, ?_⟩
  intro hs i hi
  have ne : x.val ≠ i.val := by grind
  simpa [Store.put, Vector.getElem_set_ne x.isLt i.isLt ne] using
    h.slots hs i (by simp [before, hi, Ne.symm ne])

private theorem pair {x y : Slot g}
    (h : Agree (union xs (out.filter fun i => ![x.val,y.val].contains i)) s t ρ) :
    Agree (before (before out y) x) s t ρ := by
  apply h.right.weak
  simp [before]

private theorem single {x : Slot g}
    (h : Agree (union xs (out.filter fun i => ![x.val].contains i)) s t ρ) :
    Agree (before out x) s t ρ := by
  apply h.right.weak
  simp [before]

private theorem finished (h : Agree xs s t ρ) (ctrl : Control 64) (off : (ctrl == .running) = false) :
    Agree out {s with store := {s.store with control := ctrl}}
      {t with store := {t.store with control := ctrl}} ρ :=
  ⟨rfl, h.mem, h.cursor, h.tape, by simp [State.active, off]⟩

private theorem op {a : Op 64 g} (h : Agree (backward true (.op a) out) s t ρ) :
    (safe : safeOp ρ out a = true) → Agree out (s.perform a) (t.perform (moveOp ρ (pruneOp out a))) ρ := by
  intro safe
  simp only [State.perform, ← h.active]
  split
  case isFalse h' => exact h.stopped (Bool.eq_false_iff.mpr h')
  rename_i hs
  cases a <;> simp only [backward, effects, pruneOp, ↓reduceIte] at h <;>
    simp only [safeOp, Bool.and_eq_true, decide_eq_true_eq] at safe <;> simp only [pruneOp, moveOp, Op.eval]
  case skip => exact h.right.weak (by simp)
  case set x a =>
    by_cases used : x.val ∈ out <;> simp only [used, ↓reduceIte, effects] at h ⊢
    · have eq := fields (es := [a]) h.left hs
      simp only [List.map_cons, List.cons.injEq] at eq
      rw [eq.1]
      exact h.single.put safe _
    · exact h.single.drop used _
  case mulWide x y a b =>
    by_cases used : x.val ∈ out ∨ y.val ∈ out <;> simp only [used, ↓reduceIte, effects] at h ⊢
    · have eq := fields (es := [a,b]) h.left hs
      simp only [List.map_cons, List.cons.injEq] at eq
      rw [eq.1, eq.2.1]
      exact (h.pair.put (fun i hi => safe.1 i (List.mem_filter.mp hi).1) _).put safe.2 _
    · obtain ⟨ux, uy⟩ := not_or.mp used
      exact (h.pair.drop (by simp [before, ux]) _).drop uy _
  case divRem x y a b =>
    have eq := fields (es := [a,b]) h.left hs
    simp only [List.map_cons, List.cons.injEq] at eq
    rw [eq.1, eq.2.1]
    split
    · refine h.finished _ ?_ <;> rfl
    · exact (h.pair.put (fun i hi => safe.1 i (List.mem_filter.mp hi).1) _).put safe.2 _
  case ctz x a =>
    have eq := fields (es := [a]) h.left hs
    simp only [List.map_cons, List.cons.injEq] at eq
    rw [eq.1]
    split
    · refine h.finished _ ?_ <;> rfl
    · exact h.single.put safe _
  case load x a i =>
    have eq := fields (es := [i]) h.left hs
    simp only [List.map_cons, List.cons.injEq] at eq
    rw [eq.1, h.mem]
    split
    · exact h.single.put safe _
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
    (h : Agree (backward true (.read x tag es) out) s t ρ) :
    (sep : Separate ρ out x) → Agree out (s.read x tag es) (t.read (ρ x) tag (es.map (moveExpr ρ))) ρ := by
  intro sep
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
    exact ⟨h.ctrl, h.mem, congrArg (· + 1) h.cursor, rfl, (h.single.put sep (.ofFin u)).slots⟩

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

private theorem loopAgree {ρ : Homes g} {q : Test 64 g} {a : Code g}
    (h : Agree (backward true (.loop q a) out) s t ρ) :
    Agree (guardReads q) s t ρ ∧ Agree out s t ρ ∧
    Agree (backward true a (backward true (.loop q a) out)) s t ρ := by
  simp only [backward] at h ⊢
  exact ⟨h.weak fun i hi => fixClosed _ _ i (.inl (by simp [union, hi])),
    h.weak fun i hi => fixClosed _ _ i (.inl (by simp [union, hi])),
    h.weak fun i hi => fixClosed _ _ i (.inr hi)⟩

private theorem boundary {ρ : Homes g} {cfg : Option Coloring} {c : Code g}
    (i : Slot g) (hi : i.val ∈ backward true c out ∨ i.val ∈ out) :
    localHomes cfg c out ρ i = ρ i := by
  cases cfg <;> simp [localHomes, union, hi]

/-- Per-tape simulation. A scoped assignment is used on both sides of a
sequence. The allocator need not be trusted, even at a nested split. -/
theorem place_correct {c : Code g} {u : State 64 g} {ρ : Homes g} {cfg : Option Coloring}
    (run : Exec c s u) (h : Agree (backward true c out) s t ρ)
    (ok : (place cfg c out ρ).2 = true) :
    ∃ v, Exec (place cfg c out ρ).1 t v ∧ Agree out u v ρ := by
  induction run generalizing t out ρ cfg with
  | op => exact ⟨_, .op .., h.op ok⟩
  | read => exact ⟨_, .read .., h.read (of_decide_eq_true ok)⟩
  | @seq a b _ _ _ _ _ ia ib =>
    have start := h.changeHomes (σ := localHomes cfg (.seq a b) out ρ)
      (fun i hi => (boundary i (.inl hi)).symm)
    simp only [place, Bool.and_eq_true] at ok
    obtain ⟨_, ra, ha⟩ := ia start ok.1
    obtain ⟨_, rb, hb⟩ := ib ha ok.2
    exact ⟨_, .seq ra rb, hb.changeHomes (fun i hi => boundary i (.inr hi))⟩
  | yes hp _ ih =>
    simp only [backward] at h
    simp only [place, Bool.and_eq_true] at ok
    obtain ⟨_, ra, ha⟩ := ih h.right.left ok.1
    exact ⟨_, .yes (h.left.test.symm.trans hp) ra, ha⟩
  | no hp _ ih =>
    simp only [backward] at h
    simp only [place, Bool.and_eq_true] at ok
    obtain ⟨_, rb, hb⟩ := ih h.right.right ok.2
    exact ⟨_, .no (h.left.test.symm.trans hp) rb, hb⟩
  | stop hp =>
    obtain ⟨guard, done, _⟩ := loopAgree h
    exact ⟨_, .stop (guard.test.symm.trans hp), done⟩
  | step hp _ _ body again =>
    obtain ⟨guard, _, before⟩ := loopAgree h
    have cont := ok
    rw [place] at ok
    obtain ⟨_, ra, ha⟩ := body before ok
    obtain ⟨_, rb, hb⟩ := again ha cont
    exact ⟨_, .step (guard.test.symm.trans hp) ra rb, hb⟩

def prune (c : Code g) (out : Live) := (place none c out id).1

private theorem unchanged (c : Code g) (out : Live) : (place none c out id).2 = true := by
  have sep : ∀ (ys : Live) (x : Slot g), Separate id ys x := fun _ _ _ _ ne => ne
  induction c generalizing out with
  | op a => cases a <;> simp [place, safeOp, sep]
  | read => simp [place, sep]
  | seq _ _ ia ib | branch _ _ _ ia ib => simp [place, localHomes, nested, ia, ib]
  | loop _ _ ih => simp [place, ih]

theorem prune_correct {c : Code g} {u : State 64 g}
    (run : Exec c s u) (h : Agree (backward true c out) s t) :
    ∃ v, Exec (prune c out) t v ∧ Agree out u v :=
  place_correct run h (unchanged ..)

open Compiler


/-- Recheck definite initialization and the original frame capacity after
pruning. A conservative rejection keeps the already checked original tree. -/
structure Pruned (f : Entry 64 g) where
  entry : Entry 64 g
  applied : Bool
  fits : budget entry.body ≤ budget f.body
  sound : ∀ {s t}, Exec f.body s t → ∃ u, Exec entry.body s u ∧ Agree [] t u

def eliminate (f : Entry 64 g) (cfg : Option Coloring := none) : Pruned f :=
  let ρ := localHomes cfg f.body [] id
  let result := place (nested cfg) f.body [] ρ
  let c := result.1
  if ok : c.valid = true ∧ budget c ≤ budget f.body ∧ result.2 = true then
    ⟨⟨c, ok.1⟩, true, ok.2.1, by
      intro s t run
      have start : Agree (backward true f.body []) s s ρ :=
        (Agree.refl ..).changeHomes (fun i hi => (boundary i (.inl hi)).symm)
      obtain ⟨v, exec, eq⟩ := place_correct run start ok.2.2
      exact ⟨v, exec, eq.changeHomes (by simp)⟩⟩
  else ⟨f, false, Nat.le_refl _, fun run => ⟨_, run, .refl ..⟩⟩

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
