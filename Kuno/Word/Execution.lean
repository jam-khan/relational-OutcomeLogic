import Kuno.Word.Syntax

/-!
# Execution on an explicit tape

Words are consumed from the front. An empty read returns the checkpoint
without rolling back the store. A timeout is a property of the evaluator,
not an outcome of the language.
-/

namespace Kuno.Lang

inductive Fault where
  | divideZero | zeroCtz | bounds | readOnly
  deriving DecidableEq, Repr

inductive Control (w : Nat) where
  | running
  | done (tag : String) (fields : List (Word w))
  | need (tag : String) (fields : List (Word w))
  | fault (reason : Fault)
  deriving DecidableEq, Repr

structure Store (w : Nat) (g : Shape) where
  slot : Vector (Word w) g.slots
  mem : Vector (Array (Word w)) g.buffers.length
  control : Control w := .running

abbrev Tape (w : Nat) := List (Fin (2 ^ w))

structure State (w : Nat) (g : Shape) where
  store : Store w g
  cursor : Nat := 0
  tape : Tape w := []

/-- Caller-visible exit record before projection to a particular interface. -/
structure Result (w : Nat) where
  control : Control w
  memory : Array (Array (Word w))
  cursor : Nat
  deriving DecidableEq, Repr

variable {w : Nat} {g : Shape}

def Control.needs : Control w → Bool
  | .need .. => true
  | _ => false

def State.result (s : State w g) : Result w :=
  ⟨s.store.control, s.store.mem.toArray, s.cursor⟩

def State.active (s : State w g) : Bool := s.store.control == .running

/-- Check the shapes of the arguments and that buffer lengths fit in a word. -/
def start (g : Shape) (args : List (Word w)) (mem : Array (Array (Word w)))
    (xs : Tape w) : Option (State w g) := do
  guard (args.length == g.args && mem.size == g.buffers.length &&
    mem.all fun a => a.size < 2 ^ w)
  return {
    store := {
      slot := Vector.ofFn fun x => args.getD x.val 0
      mem := Vector.ofFn fun a => mem.getD a.val #[] }
    tape := xs }

def Expr.eval (s : Store w g) : Expr w g → Word w
  | .slot x => s.slot[x.val]
  | .lit v => v
  | .len a => BitVec.ofNat w s.mem[a.val].size
  | .add a b => a.eval s + b.eval s
  | .sub a b => a.eval s - b.eval s
  | .mask a b => a.eval s &&& b.eval s
  | .shr a d => a.eval s >>> d.val

def Test.eval (s : Store w g) : Test w g → Bool
  | .eq a b => a.eval s == b.eval s
  | .lt a b => (a.eval s).ult (b.eval s)
  | .neg p => !p.eval s
  | .both p q => p.eval s && q.eval s

def Store.put (s : Store w g) (x : Slot g) (v : Word w) : Store w g :=
  { s with slot := s.slot.set x.val v }

def Op.eval (s : Store w g) : Op w g → Store w g
  | .skip => s
  | .set x e => s.put x (e.eval s)
  | .mulWide hi lo a b =>
    let z := (a.eval s).toNat * (b.eval s).toNat
    (s.put hi (BitVec.ofNat w (z / 2^w))).put lo (BitVec.ofNat w z)
  | .divRem q r a b =>
    let u := a.eval s
    let v := b.eval s
    if v == 0 then { s with control := .fault .divideZero }
    else (s.put q (u / v)).put r (u % v)
  | .ctz x a =>
    let u := a.eval s
    if u == 0 then { s with control := .fault .zeroCtz } else s.put x u.ctz
  | .load x a i =>
    match s.mem[a.val][(i.eval s).toNat]? with
    | some v => s.put x v
    | none => { s with control := .fault .bounds }
  | .store a i e =>
    let j := (i.eval s).toNat
    if g.buffers.get a == .ro then { s with control := .fault .readOnly }
    else if j < s.mem[a.val].size then
      let buf := s.mem[a.val].setIfInBounds j (e.eval s)
      { s with mem := s.mem.set a.val buf }
    else { s with control := .fault .bounds }
  | .ret tag es => { s with control := .done tag (es.map (Expr.eval s)) }

def State.perform (s : State w g) (a : Op w g) : State w g :=
  if s.active then { s with store := a.eval s.store } else s

def State.fill (s : State w g) (x : Slot g) (u : Fin (2 ^ w)) : State w g :=
  { s with store := s.store.put x (.ofFin u), cursor := s.cursor + 1 }

def State.read (s : State w g) (x : Slot g) (tag : String) (es : List (Expr w g)) : State w g :=
  if s.active then
    match s.tape with
    | [] => { s with store := { s.store with control := .need tag (es.map (Expr.eval s.store)) } }
    | u :: us => {s.fill x u with tape := us }
  else s

def Test.holds (p : Test w g) (s : State w g) : Bool := s.active && p.eval s.store

/-- Big-step semantics. All operations on a stopped store are inert. -/
inductive Exec : Stmt w g → State w g → State w g → Prop where
  | op (a s) : Exec (.op a) s (s.perform a)
  | read (x tag es s) : Exec (.read x tag es) s (s.read x tag es)
  | seq {c d s t u} : Exec c s t → Exec d t u → Exec (.seq c d) s u
  | yes {p c d s t} : Test.holds p s = true → Exec c s t → Exec (.branch p c d) s t
  | no {p c d s t} : Test.holds p s = false → Exec d s t → Exec (.branch p c d) s t
  | stop {p c s} : Test.holds p s = false → Exec (.loop p c) s s
  | step {p c s t u} : Test.holds p s = true → Exec c s t → Exec (.loop p c) t u →
      Exec (.loop p c) s u

/-- An exit freezes the entire remaining program, including reads and loops. -/
theorem Exec.inert {t : State w g} (c : Stmt w g) (off : t.active = false) : Exec c t t := by
  induction c with
  | op a => simpa [State.perform, off] using Exec.op a t
  | read x tag fields => simpa [State.read, off] using Exec.read x tag fields t
  | seq _ _ h k => exact .seq h k
  | branch _ _ _ _ h => exact .no (by simp [Test.holds, off]) h
  | loop => exact .stop (by simp [Test.holds, off])

/-- Fuel bounds derivation depth. A returned `need` is a successful evaluation. -/
def runSteps : Nat → Stmt w g → State w g → Option (State w g)
  | 0, _, _ => none
  | n+1, c, s =>
    match c with
    | .op a => some (s.perform a)
    | .read x tag es => some (s.read x tag es)
    | .seq a b => (runSteps n a s).bind (runSteps n b)
    | .branch p a b => if p.holds s then runSteps n a s else runSteps n b s
    | .loop p a => if p.holds s then (runSteps n a s).bind (runSteps n (.loop p a))
      else some s

/-- A call also checks argument shape. `none` signals invalid inputs or insufficient fuel. -/
def Entry.run (e : Entry w g) (fuel : Nat) (args : List (Word w))
    (xs : Tape w := []) (mem : Array (Array (Word w)) := #[]) : Option (Result w) := do
  let s ← start g args mem xs
  return (← runSteps fuel e.body s).result

variable {s t u : State w g} {c : Stmt w g} {n : Nat}

theorem runSteps_sound (h : runSteps n c s = some t) : Exec c s t := by
  induction n generalizing c s t with
  | zero => simp [runSteps] at h
  | succ n ih =>
    cases c with
    | op a => simp only [runSteps, Option.some.injEq] at h; exact h ▸ .op a s
    | read x k es => simp only [runSteps, Option.some.injEq] at h; exact h ▸ .read x k es s
    | seq c d =>
      simp only [runSteps, Option.bind_eq_some_iff] at h
      obtain ⟨_, hc, hd⟩ := h
      exact .seq (ih hc) (ih hd)
    | branch p c d =>
      simp only [runSteps] at h
      cases hp : p.holds s with
      | true => exact .yes hp (ih (by simpa [hp] using h))
      | false => exact .no hp (ih (by simpa [hp] using h))
    | loop p c =>
      simp only [runSteps] at h
      cases hp : p.holds s with
      | true =>
        simp only [hp, ite_true, Option.bind_eq_some_iff] at h
        obtain ⟨_, hc, hd⟩ := h
        exact .step hp (ih hc) (ih hd)
      | false =>
        have e : s = t := by simpa [hp] using h
        exact e ▸ .stop hp

/-- Raising the depth bound beyond any terminating derivation preserves its answer. -/
theorem Exec.eventually (h : Exec c s t) :
    ∃ k, ∀ n ≥ k, runSteps n c s = some t := by
  induction h with
  | op | read => exact ⟨1, fun | 0, h => by contradiction | _+1, _ => rfl⟩
  | seq _ _ h₁ h₂ =>
    obtain ⟨a, ha⟩ := h₁
    obtain ⟨b, hb⟩ := h₂
    exact ⟨max a b + 1, fun
      | 0, h => by contradiction
      | n+1, h => by simp [runSteps, ha n (by omega), hb n (by omega)]⟩
  | yes hp _ ih | no hp _ ih =>
    obtain ⟨a, ha⟩ := ih
    exact ⟨a + 1, fun
      | 0, h => by contradiction
      | n+1, h => by simp [runSteps, hp, ha n (by omega)]⟩
  | stop hp =>
    exact ⟨1, fun | 0, h => by contradiction | _+1, _ => by simp [runSteps, hp]⟩
  | step hp _ _ h₁ h₂ =>
    obtain ⟨a, ha⟩ := h₁
    obtain ⟨b, hb⟩ := h₂
    exact ⟨max a b + 1, fun
      | 0, h => by contradiction
      | n+1, h => by simp [runSteps, hp, ha n (by omega), hb n (by omega)]⟩

theorem exec_iff_runSteps : Exec c s t ↔ ∃ n, runSteps n c s = some t := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h.eventually
    exact ⟨k, hk k (Nat.le_refl k)⟩
  · rintro ⟨_, h⟩
    exact runSteps_sound h

theorem Exec.deterministic (h : Exec c s t) (h' : Exec c s u) : t = u := by
  obtain ⟨a, ha⟩ := h.eventually
  obtain ⟨b, hb⟩ := h'.eventually
  exact Option.some.inj ((ha (max a b) (Nat.le_max_left _ _)).symm.trans
    (hb (max a b) (Nat.le_max_right _ _)))

/-- The cursor advances by precisely the length of the consumed prefix,
including rejected words. This also applies to requests and faults. -/
theorem Exec.consumes (h : Exec c s t) :
    ∃ used : Tape w, s.tape = used ++ t.tape ∧ t.cursor = s.cursor + used.length := by
  induction h with
  | op a s =>
    refine ⟨[], ?_⟩
    unfold State.perform
    split <;> exact ⟨rfl, rfl⟩
  | read x k es s =>
    unfold State.read
    split
    · cases s.tape with
      | nil => exact ⟨[], rfl, rfl⟩
      | cons a xs => exact ⟨[a], rfl, rfl⟩
    · exact ⟨[], rfl, rfl⟩
  | seq _ _ h₁ h₂ | step _ _ _ h₁ h₂ =>
    obtain ⟨xs, hx, hi⟩ := h₁
    obtain ⟨ys, hy, hj⟩ := h₂
    exact ⟨xs ++ ys, by rw [hx, hy, List.append_assoc],
      by rw [hj, hi, List.length_append, Nat.add_assoc]⟩
  | yes _ _ ih | no _ _ ih => exact ih
  | stop => exact ⟨[], rfl, rfl⟩

/-- Exit tags and field counts are determined by the entry signature.
A terminal statement cannot finish in the running state. -/
def Control.declared (g : Shape) (terminal : Bool) : Control w → Prop
  | .running => terminal = false
  | .done k vs => g.results.lookup k = some vs.length
  | .need k vs => g.requests.lookup k = some vs.length
  | .fault _ => True

private theorem Exec.declared {b : Bool} (run : Exec c s t) (h : c.exits b)
    (start : s.store.control.declared g false) : t.store.control.declared g b := by
  induction run generalizing b with
  | op a s =>
    unfold State.perform
    split
    · cases a <;> simp only [Stmt.exits] at h <;>
        simp only [Op.eval, Store.put]
      all_goals try split
      all_goals try split
      all_goals simp_all [Control.declared]
    · rename_i idle
      cases hc : s.store.control <;> simp_all [State.active, Control.declared]
  | read x k es s =>
    obtain ⟨rfl,he⟩ := h
    unfold State.read
    split
    · cases s.tape <;> first | exact start | simpa [Control.declared] using he
    · exact start
  | seq _ _ ia ib => exact ib h.2 (ia h.1 start)
  | yes _ _ ia => exact ia h.1 start
  | no _ _ ib => exact ib h.2 start
  | stop => obtain ⟨rfl,_⟩ := h; exact start
  | step _ _ _ ia ib => exact ib h (ia h.2 start)

theorem Entry.exit_declared (f : Entry w g) (live : s.active = true) (run : Exec f.body s t) :
    t.store.control.declared g true := by
  apply run.declared f.exits
  cases hc : s.store.control <;> simp_all [State.active, Control.declared]

end Kuno.Lang

/-! ## Scalar dependencies and effects -/

namespace Kuno.Lang
variable {w : Nat} {g : Shape} {c : Stmt w g} {e : Expr w g} {s t : State w g}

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
