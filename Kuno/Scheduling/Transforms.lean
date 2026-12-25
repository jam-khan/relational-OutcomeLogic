import Kuno.Word.Execution

/-! # Checked source transformations -/

/-! ## Local equivalences -/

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

export Lang (inputs independent evalStore)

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

/-! ## Loop-invariant code motion -/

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

/-!
## Addressing and editing statements

Addressing and checked local rewrites. A path is relative to the current
tree. Keep a named cursor across edits to follow the same occurrence.
-/

namespace Kuno.Schedule
open Lang

inductive Side where
  | left | right | body
  deriving BEq, Repr, DecidableEq

abbrev Path := List Side

inductive Action where
  | peel | unroll | group | swap | forward | dead | hoist
  | nonempty | unswitch | version (peer : Nat)
  deriving BEq, Repr

structure Edit where
  path : Path
  action : Action

variable {g : Shape}
abbrev Code (g : Shape) := Stmt 64 g

def lookup : Code g → Path → Option (Code g)
  | c, [] => some c
  | .seq a _, .left :: r | .branch _ a _, .left :: r => lookup a r
  | .seq _ b, .right :: r | .branch _ _ b, .right :: r => lookup b r
  | .loop _ a, .body :: r => lookup a r
  | _, _ => none

/-- After duplication, loop cursors track the residual loop and body cursors
track its first copy. Grouping destroys one internal sequence node. -/
def Action.forwardPath (act : Action) (path : Path) : Except String Path :=
  match act, path with
  | .dead, .left :: _ => throw "dead would destroy a named write"
  | .dead, .right :: r => pure r
  | .hoist, [] => pure [.left, .right]
  | .hoist, [.body] => throw "hoist would destroy a named sequence"
  | .hoist, .body :: .left :: r => pure (.left :: .left :: r)
  | .hoist, .body :: .right :: r => pure (.left :: .right :: .body :: r)
  | .nonempty, r | .unswitch, r | .version _, r => pure (.left :: r)
  | .peel, r => pure (.left :: .right :: r)
  | .unroll, .body :: r => pure (.body :: .left :: r)
  | .group, .left :: r => pure (.left :: .left :: r)
  | .group, [.right] => throw "group would destroy a named sequence, bind its children instead"
  | .group, .right :: .left :: r => pure (.left :: .right :: r)
  | .group, .right :: .right :: r => pure (.right :: r)
  | .swap, .left :: r => pure (.right :: r)
  | .swap, .right :: r => pure (.left :: r)
  | _, r => pure r

def Edit.rebase (e : Edit) (path : Path) : Except String Path := do
  if e.path.isPrefixOf path then
    return e.path ++ (← e.action.forwardPath (path.drop e.path.length))
  return path

/-- A new tree carries the proof for its old tree. -/
structure Change (c : Code g) where
  out : Code g
  sound : Same c out

private def swapSets (x y : Slot g) (a b : Expr 64 g) :
    Except String (Change (.seq (.op (.set x a)) (.op (.set y b)))) := do
  if h : x = y then throw s!"both assignments write slot {x.val}"
  else if ha : y ∈ inputs a then throw s!"first assignment reads slot {y.val} written by second"
  else if hb : x ∈ inputs b then throw s!"second assignment reads slot {x.val} written by first"
  else return ⟨_, interchange h ha hb⟩

private def loads (x y : Slot g) (a b : Buffer g) (i j : Expr 64 g) :
    Except String (Change (.seq (.op (.load x a i)) (.op (.load y b j)))) := do
  if h : a = b then
    if e : i = j then
      if safe : x ∈ inputs i then throw s!"first load changes index slot {x.val}"
      else return h ▸ e ▸ (⟨_, forwardLoad (x := x) (y := y) (a := a) safe⟩ :
        Change (.seq (.op (.load x a i)) (.op (.load y a i))))
    else throw "load indices differ"
  else throw "loads address different buffers"

private def kill (x y : Slot g) (a b : Expr 64 g) :
    Except String (Change (.seq (.op (.set x a)) (.op (.set y b)))) := do
  if eq : x = y then
    if live : x ∈ inputs b then throw "replacement reads the old slot"
    else return eq ▸ (⟨_, deadSet (a := a) live⟩ :
      Change (.seq (.op (.set x a)) (.op (.set x b))))
  else throw "assignments write different slots"

private def stored (a b : Buffer g) (i j v : Expr 64 g) (x : Slot g) :
    Except String (Change (.seq (.op (.store a i v)) (.op (.load x b j)))) := do
  if eq : a = b then
    if same : i = j then
      return eq ▸ same ▸ (⟨_, forwardStore x a i v⟩ :
        Change (.seq (.op (.store a i v)) (.op (.load x a i))))
    else throw "store and load indices differ"
  else throw "store and load address different buffers"

private def motion (p : Test 64 g) (x : Slot g) (e : Expr 64 g) (body : Code g) :
    Except String (Change (.loop p (.seq (.op (.set x e)) body))) := do
  if guard : x ∈ testInputs p then throw "loop guard reads the destination"
  else if self : x ∈ inputs e then throw "assignment depends on its own destination"
  else if clean : ∀ y ∈ writes body, y ∉ x :: inputs e then
    return ⟨_, hoist guard self clean⟩
  else throw "loop changes the destination or an input"

def Action.run (act : Action) (c : Code g) : Except String (Change c) :=
  match c, act with
  | .loop p a, .nonempty => pure ⟨_, enterLoop p a⟩
  | .loop _ (.branch (.both p r) a b), .unswitch =>
    if h : ∀ x ∈ writes (.branch (.both p r) a b), x ∉ testInputs p then
      pure ⟨_, Schedule.unswitch h⟩
    else throw "loop changes an input to the invariant test"
  | .loop (.lt (.slot _) (.len a)) _, .version i =>
    if ok : i < g.buffers.length then
      if i == a.val then throw "version requires two distinct buffers"
      else pure ⟨_, Schedule.version (.neg (.lt (.len ⟨i, ok⟩) (.len a))) _⟩
    else throw "second buffer outside entry"
  | .loop p a, .peel => pure ⟨_, Schedule.peel p a⟩
  | .loop p a, .unroll => pure ⟨_, Schedule.unroll p a⟩
  | .seq a (.seq b d), .group => pure ⟨_, Schedule.group a b d⟩
  | .seq (.op (.set x a)) (.op (.set y b)), .swap => swapSets x y a b
  | .seq (.op (.set x a)) (.op (.set y b)), .dead => kill x y a b
  | .loop p (.seq (.op (.set x e)) body), .hoist => motion p x e body
  | .seq (.op (.store a i v)) (.op (.load x b j)), .forward => stored a b i j v x
  | .seq (.op (.load x a i)) (.op (.load y b j)), .forward => loads x y a b i j
  | _, .swap => throw "swap requires two scalar assignments. Group adjacent assignments first"
  | _, .forward => throw "forward requires a load or store followed by a load"
  | _, .dead => throw "dead requires two adjacent scalar assignments"
  | _, .unswitch => throw "unswitch requires a loop starting with a conjunctive branch"
  | _, .version _ => throw "version requires a loop guarded by index < length"
  | _, .hoist => throw "hoist requires a loop starting with a scalar assignment"
  | _, .group => throw "group requires a right-nested sequence"
  | _, _ => throw "expected a loop"

def transform (act : Action) : (c : Code g) → Path → Except String (Change c)
  | c, [] => act.run c
  | .seq a b, .left :: r => do
    let x ← transform act a r
    return ⟨_, x.sound.seq (.refl b)⟩
  | .seq a b, .right :: r => do
    let x ← transform act b r
    return ⟨_, (Same.refl a).seq x.sound⟩
  | .branch p a b, .left :: r => do
    let x ← transform act a r
    return ⟨_, Same.branch p x.sound (.refl b)⟩
  | .branch p a b, .right :: r => do
    let x ← transform act b r
    return ⟨_, Same.branch p (.refl a) x.sound⟩
  | .loop p a, .body :: r => do
    let x ← transform act a r
    return ⟨_, Same.loop p x.sound⟩
  | _, _ => throw "cursor is outside this tree"

end Kuno.Schedule

/-!
## Queries for scheduling policies

Scheduling queries use source roles, so the same policy works at different
slot offsets. Footprints conservatively include both paths of a branch.
-/

namespace Kuno.Schedule
open Lang
variable {g : Shape}

structure Effects where
  reads : List Nat := []
  writes : List Nat := []
  loads : List Nat := []
  stores : List Nat := []
  tape : Bool := false
  fault : Bool := false
  exits : Bool := false
  deriving Repr

def Effects.merge (a b : Effects) : Effects where
  reads := (a.reads ++ b.reads).eraseDups
  writes := (a.writes ++ b.writes).eraseDups
  loads := (a.loads ++ b.loads).eraseDups
  stores := (a.stores ++ b.stores).eraseDups
  tape := a.tape || b.tape
  fault := a.fault || b.fault
  exits := a.exits || b.exits

def reads (es : List (Expr 64 g)) : List Nat :=
  ((es.flatMap inputs).map Fin.val).eraseDups

def guardReads : Test 64 g → List Nat
  | .lt a b | .eq a b => reads [a, b]
  | .neg t => guardReads t
  | .both p q => (guardReads p ++ guardReads q).eraseDups

def effects : Code g → Effects
  | .op .skip => {}
  | .op (.set x a) => { reads := reads [a], writes := [x] }
  | .op (.ctz x a) => { reads := reads [a], writes := [x], fault := true }
  | .op (.load x a i) => { reads := reads [i], writes := [x], loads := [a], fault := true }
  | .op (.store a i b) => { reads := reads [i,b], stores := [a], fault := true }
  | .op (.mulWide x y a b) => { reads := reads [a,b], writes := [x,y] }
  | .op (.divRem x y a b) => { reads := reads [a,b], writes := [x,y], fault := true }
  | .op (.ret _ es) => { reads := reads es, exits := true }
  | .read x _ es => { reads := reads es, writes := [x], tape := true, exits := true }
  | .seq a b => (effects a).merge (effects b)
  | .branch p a b => ({ reads := guardReads p } : Effects).merge
      ((effects a).merge (effects b))
  | .loop p a => (effects a).merge { reads := guardReads p }

def kind : Code g → String
  | .op .skip => "skip"
  | .op (.set ..) => "set"
  | .op (.ctz ..) => "ctz"
  | .op (.load ..) => "load"
  | .op (.store ..) => "store"
  | .op (.mulWide ..) => "mulWide"
  | .op (.divRem ..) => "divRem"
  | .op (.ret ..) => "return"
  | .read .. => "read"
  | .seq .. => "seq"
  | .branch .. => "branch"
  | .loop .. => "loop"

/-- Identify the midpoint recurrence by use of the guard slots. This is a
search hint only. The proof for each edit checks the actual subtree. -/
def searchRoles : Code g → Option (List (String × Nat))
  | .loop (.lt (.slot lo) (.slot hi))
      (.seq (.op (.set mid (.add (.slot l) (.shr (.sub (.slot h) (.slot l')) bits))))
        (.seq (.op (.load pivot _ (.slot m))) _)) =>
    if lo == l && lo == l' && hi == h && mid == m && bits.val == 1 then
      some [("lo", lo), ("hi", hi), ("mid", mid), ("pivot", pivot)]
    else none
  | _ => none

def roles (c : Code g) : List (String × Nat) :=
  let slots := (searchRoles c).getD []
  match c with
  | .loop p _ => ((guardReads p).take 1).map (fun i => ("guard", i)) ++ slots
  | _ => ((effects c).writes.take 1).map (fun i => ("dst", i))

/-- Enumerate occurrences in preorder. User predicates may inspect the entire subtree. -/
def walk (atPath : Path) (c : Code g) : List (Path × Code g) :=
  (atPath, c) :: match c with
    | .seq a b | .branch _ a b => walk (atPath ++ [.left]) a ++ walk (atPath ++ [.right]) b
    | .loop _ a => walk (atPath ++ [.body]) a
    | _ => []

def matchesKind (pattern : String) (c : Code g) : Bool :=
  kind c == pattern || (pattern == "search" && (searchRoles c).isSome)

def pathString (path : Path) : String :=
  String.ofList (path.map fun | .right => 'b' | _ => 'a')

end Kuno.Schedule
