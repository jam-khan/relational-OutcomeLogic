import Std

/-!
# Kuno source programs

A shape fixes slot indices, buffer permissions and exit signatures. The checker
tracks initialization along paths that can reach the following command.
Arithmetic safety and the sufficiency of a checkpoint are semantic obligations.
-/

namespace Kuno.Lang

inductive Access where
  | ro | rw
  deriving DecidableEq, Repr

structure Shape where
  slots : Nat
  args : Nat
  buffers : List Access := []
  results : List (String × Nat)
  requests : List (String × Nat) := []

abbrev Slot (g : Shape) := Fin g.slots
abbrev Buffer (g : Shape) := Fin g.buffers.length
abbrev Word (w : Nat) := BitVec w

/-- Only total, side-effect-free operations occur inside expressions. -/
inductive Expr (w : Nat) (g : Shape) where
  | lit (v : Word w)
  | slot (x : Slot g)
  | len (a : Buffer g)
  | add (a b : Expr w g)
  | sub (a b : Expr w g)
  | mask (a b : Expr w g)
  | shr (a : Expr w g) (bits : Fin w)
  deriving DecidableEq

inductive Test (w : Nat) (g : Shape) where
  | eq (a b : Expr w g)
  | lt (a b : Expr w g)
  | neg (p : Test w g)
  | both (p q : Test w g)
  deriving DecidableEq

/-- Operations that never access the tape. -/
inductive Op (w : Nat) (g : Shape) where
  | skip
  | set (x : Slot g) (e : Expr w g)
  | mulWide (hi lo : Slot g) (a b : Expr w g)
  | divRem (q r : Slot g) (a b : Expr w g)
  | ctz (x : Slot g) (a : Expr w g)
  | load (x : Slot g) (a : Buffer g) (i : Expr w g)
  | store (a : Buffer g) (i e : Expr w g)
  | ret (tag : String) (fields : List (Expr w g))
  deriving DecidableEq

/-- The only operation that can ask for more input is `read`. -/
inductive Stmt (w : Nat) (g : Shape) where
  | op (a : Op w g)
  | read (x : Slot g) (tag : String) (fields : List (Expr w g))
  | seq (c d : Stmt w g)
  | branch (p : Test w g) (c d : Stmt w g)
  | loop (p : Test w g) (c : Stmt w g)

variable {w : Nat} {g : Shape}

/-- The slots read by an expression. Buffer lengths are fixed for a call. -/
def inputs : Expr w g → List (Slot g)
  | .lit _ | .len _ => []
  | .slot x => [x]
  | .shr e _ => inputs e
  | .add a b | .sub a b | .mask a b => inputs a ++ inputs b

/-- Slots available after a normal fall-through. `none` means all paths exit. -/
abbrev Flow (g : Shape) := Option (List (Slot g))

/-- All slots read by this expression must already be initialized. -/
def Expr.ready (xs : List (Slot g)) : Expr w g → Bool
  | .lit _ | .len _ => true
  | .slot x => xs.contains x
  | .add a b | .sub a b | .mask a b => a.ready xs && b.ready xs
  | .shr a _ => a.ready xs

/-- The initialization check covers exactly the scalar dependencies used
by the execution and scheduling proofs. -/
theorem Expr.ready_iff (xs : List (Slot g)) (e : Expr w g) :
    e.ready xs = true ↔ inputs e ⊆ xs := by
  induction e <;> simp [ready, inputs, List.append_subset, *]

private def Test.ready (xs : List (Slot g)) : Test w g → Bool
  | .eq a b | .lt a b => a.ready xs && b.ready xs
  | .neg p => p.ready xs
  | .both p q => p.ready xs && q.ready xs

private def Op.check (xs : List (Slot g)) : Op w g → Option (Flow g)
  | .skip => some (some xs)
  | .set x e | .ctz x e | .load x _ e =>
    if e.ready xs then some (some (x :: xs)) else none
  | .mulWide x y a b | .divRem x y a b =>
    if x != y && a.ready xs && b.ready xs then some (some (x :: y :: xs)) else none
  | .store a i e =>
    if g.buffers.get a == .rw && i.ready xs && e.ready xs then some (some xs) else none
  | .ret tag es =>
    if g.results.lookup tag == some es.length && es.all (Expr.ready xs) then some none else none

private def merge : Flow g → Flow g → Flow g
  | none, ys => ys
  | xs, none => xs
  | some xs, some ys => some (xs.filter ys.contains)

/-- Shared definite assignment analysis. The outer `none` rejects a program.
An accepted command returns the slots available to its continuation, if any. -/
abbrev Checker (g : Shape) := List (Slot g) → Option (Flow g)

namespace Checker

def op (a : Op w g) : Checker g := fun xs => a.check xs

/-- A request can only save values available before writing its destination. -/
def read (x : Slot g) (tag : String) (es : List (Expr w g)) : Checker g := fun xs =>
  if g.requests.lookup tag == some es.length && es.all (Expr.ready xs)
  then some (some (x :: xs)) else none

def seq (c d : Checker g) : Checker g := fun xs => do
  let some ys ← c xs | none
  d ys

def branch (p : Test w g) (c d : Checker g) : Checker g := fun xs => do
  guard (p.ready xs)
  return merge (← c xs) (← d xs)

def loop (p : Test w g) (c : Checker g) : Checker g := fun xs => do
  guard (p.ready xs)
  let _ ← c xs
  return some xs

/-- Entry arguments occupy the first slots. Every reachable end must be an exit. -/
def closed (check : Checker g) : Bool :=
  g.args ≤ g.slots &&
    (g.results.map Prod.fst).eraseDups.length == g.results.length &&
    (g.requests.map Prod.fst).eraseDups.length == g.requests.length &&
    check ((List.finRange g.slots).take g.args) == some none

end Checker

def Stmt.check : Stmt w g → Checker g
  | .op a => Checker.op a
  | .read x tag es => Checker.read x tag es
  | .seq c d => Checker.seq c.check d.check
  | .branch p c d => Checker.branch p c.check d.check
  | .loop p c => Checker.loop p c.check

/-- A word program must have positive width and pass the entry checks. -/
def Stmt.valid (c : Stmt w g) : Bool := w > 0 && Checker.closed c.check

structure Entry (w : Nat) (g : Shape) where
  body : Stmt w g
  checked : body.valid = true

/-- Project the part of the static check that an exit decoder needs.
A terminal command must produce a declared exit or a fault. -/
def Stmt.exits (terminal : Bool) : Stmt w g → Prop
  | .op (.ret k es) => g.results.lookup k = some es.length
  | .op _ => terminal = false
  | .read _ k es => terminal = false ∧ g.requests.lookup k = some es.length
  | .seq c d => c.exits false ∧ d.exits terminal
  | .branch _ c d => c.exits terminal ∧ d.exits terminal
  | .loop _ c => terminal = false ∧ c.exits false

private theorem check_exits {xs : List (Slot g)} {ys : Flow g} {c : Stmt w g} {t : Bool}
    (h : c.check xs = some ys) (ht : t = true → ys = none) : c.exits t := by
  induction c generalizing xs ys t with
  | op a =>
    cases a <;> simp only [Stmt.check, Checker.op, Op.check] at h <;> simp only [Stmt.exits]
    all_goals grind
  | read x k es =>
    simp only [Stmt.check, Checker.read] at h
    rw [Stmt.exits]
    split at h <;> simp_all <;> grind
  | seq a b ia ib =>
    simp only [Stmt.check, Checker.seq] at h
    cases he : a.check xs with
    | none => simp [he] at h
    | some opt =>
      cases opt with
      | none => simp [he] at h
      | some zs =>
        exact ⟨ia he (by simp), ib (xs := zs) (by simpa [he] using h) ht⟩
  | branch p a b ia ib =>
    simp only [Stmt.check, Checker.branch, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_,_,u,ha,v,hb,hv⟩ := h
    change some (merge u v) = some ys at hv
    have both (eq : t = true) : u = none ∧ v = none := by
      have hh := (Option.some.inj hv).trans (ht eq)
      cases u <;> cases v <;> simp [merge] at hh ⊢
    exact ⟨ia ha (fun h => (both h).1), ib hb (fun h => (both h).2)⟩
  | loop p a ia =>
    simp only [Stmt.check, Checker.loop, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_,_,_,ha,hv⟩ := h
    change some (some xs) = some ys at hv
    exact ⟨by cases t <;> simp_all, ia ha (by simp)⟩

theorem Entry.exits (e : Entry w g) : e.body.exits true := by
  have h := e.checked
  simp only [Stmt.valid, Checker.closed, Bool.and_eq_true, beq_iff_eq] at h
  exact check_exits h.2.2 (fun _ => rfl)

/-! ## Word program constructors

The bounded draw implementation is shared by sampler lowering and
the hand-written word entries. -/

namespace Programs
open Expr (slot)

/-- Sequence a nonempty list without adding a trailing operation. -/
def block (xs : List (Stmt w g)) : Stmt w g :=
  match xs with
  | [] => .op .skip
  | [x] => x
  | x :: y :: ys => .seq x (block (y :: ys))

/-- Finish the entire entry, including from inside a loop. -/
def done (tag : String) (fields : List (Expr w g)) : Stmt w g :=
  .op (.ret tag fields)

/-- Repeat the trial while its rejection test holds. -/
def again (body : Stmt w g) (reject : Test w g) : Stmt w g :=
  .seq body (.loop reject body)

/-- Compute the rejection threshold as unsigned `(-n) % n` before any read. -/
def threshold (n : Expr w g) (tmp t : Slot g) : Stmt w g :=
  .op (.divRem tmp t (.sub (.lit 0) n) n)

/-- Read and retry with a precomputed threshold. The destination doubles as
the input temporary. The low half is live until the rejection test. -/
def draw (n t : Expr w g) (x low : Slot g) (tag : String) (fields : List (Expr w g)) :
    Stmt w g :=
  again (.seq (.read x tag fields) (.op (.mulWide x low (slot x) n))) (.lt (slot low) t)

end Programs

namespace Slots

/-- A statically checked index into the entry's frame or buffer vector. -/
scoped macro:max "i%" n:num : term => `(⟨$n, by exact of_decide_eq_true rfl⟩)

/-- Read the numbered slot as a word expression. -/
scoped macro:max "v%" n:num : term => `(Expr.slot i%$n)

end Slots
end Kuno.Lang
