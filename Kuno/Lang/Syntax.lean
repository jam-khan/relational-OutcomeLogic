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

/-- The only operation that can ask for more input is `read`. -/
inductive Stmt (w : Nat) (g : Shape) where
  | op (a : Op w g)
  | read (x : Slot g) (tag : String) (fields : List (Expr w g))
  | seq (c d : Stmt w g)
  | branch (p : Test w g) (c d : Stmt w g)
  | loop (p : Test w g) (c : Stmt w g)

variable {w : Nat} {g : Shape}

/-- Slots available after a normal fall-through. `none` means all paths exit. -/
private abbrev Flow (g : Shape) := Option (List (Slot g))

private def Expr.ready (xs : List (Slot g)) : Expr w g → Bool
  | .lit _ | .len _ => true
  | .slot x => xs.contains x
  | .add a b | .sub a b | .mask a b => a.ready xs && b.ready xs
  | .shr a _ => a.ready xs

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

private def Stmt.check (xs : List (Slot g)) : Stmt w g → Option (Flow g)
  | .op a => a.check xs
  | .read x tag es =>
    if g.requests.lookup tag == some es.length && es.all (Expr.ready xs)
    then some (some (x :: xs)) else none
  | .seq c d => do
    let some ys ← c.check xs | none
    d.check ys
  | .branch p c d => do
    guard (p.ready xs)
    return merge (← c.check xs) (← d.check xs)
  | .loop p c => do
    guard (p.ready xs)
    let _ ← c.check xs
    return some xs

/-- Entry arguments occupy the first slots. Every reachable end must be an exit. -/
def Stmt.valid (c : Stmt w g) : Bool :=
  w > 0 && g.args ≤ g.slots &&
    (g.results.map Prod.fst).eraseDups.length == g.results.length &&
    (g.requests.map Prod.fst).eraseDups.length == g.requests.length &&
    c.check ((List.finRange g.slots).take g.args) == some none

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
    cases a <;> simp only [Stmt.check, Op.check] at h <;> simp only [Stmt.exits]
    all_goals grind
  | read x k es =>
    simp only [Stmt.check] at h
    rw [Stmt.exits]
    split at h <;> simp_all <;> grind
  | seq a b ia ib =>
    simp only [Stmt.check] at h
    cases he : a.check xs with
    | none => simp [he] at h
    | some opt =>
      cases opt with
      | none => simp [he] at h
      | some zs =>
        exact ⟨ia he (by simp), ib (xs := zs) (by simpa [he] using h) ht⟩
  | branch p a b ia ib =>
    simp only [Stmt.check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_,_,u,ha,v,hb,hv⟩ := h
    change some (merge u v) = some ys at hv
    have both (eq : t = true) : u = none ∧ v = none := by
      have hh := (Option.some.inj hv).trans (ht eq)
      cases u <;> cases v <;> simp [merge] at hh ⊢
    exact ⟨ia ha (fun h => (both h).1), ib hb (fun h => (both h).2)⟩
  | loop p a ia =>
    simp only [Stmt.check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_,_,_,ha,hv⟩ := h
    change some (some xs) = some ys at hv
    exact ⟨by cases t <;> simp_all, ia ha (by simp)⟩

theorem Entry.exits (e : Entry w g) : e.body.exits true := by
  have h := e.checked
  simp only [Stmt.valid, Bool.and_eq_true, beq_iff_eq] at h
  exact check_exits h.2 (fun _ => rfl)

namespace Slots

/-- A statically checked index into the entry's frame or buffer vector. -/
scoped macro:max "i%" n:num : term => `(⟨$n, by exact of_decide_eq_true rfl⟩)

/-- Read the numbered slot as a word expression. -/
scoped macro:max "v%" n:num : term => `(Expr.slot i%$n)

end Slots
end Kuno.Lang
