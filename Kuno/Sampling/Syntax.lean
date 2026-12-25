import Kuno.Word.Syntax

/-!
# Sampling programs

A bounded draw stays visible until an implementation is chosen. A program
can mix such draws with raw words, ordinary operations and control flow.
The exact word fragment embeds and projects without changing its syntax.
-/

namespace Kuno.Sampling
open Lang

/-- A draw can leave its refill policy open or name the checkpoint that a
finite implementation must expose. Fields refer to the store before the draw. -/
inductive OnEmpty (w : Nat) (g : Shape) where
  | unspecified
  | need (tag : String) (fields : List (Expr w g))
  deriving DecidableEq

/-- `uniform x n` draws below the current value of `n`. The bound must be
positive whenever reached. Use `word` for the whole range of a word. -/
inductive Cmd (w : Nat) (g : Shape) where
  | op (a : Op w g)
  | word (x : Slot g) (k : OnEmpty w g := .unspecified)
  | uniform (x : Slot g) (n : Expr w g) (k : OnEmpty w g := .unspecified)
  | seq (c d : Cmd w g)
  | branch (p : Test w g) (c d : Cmd w g)
  | loop (p : Test w g) (c : Cmd w g)
  deriving DecidableEq

variable {w : Nat} {g : Shape}

/-- Source identifiers for data-only recipes. Anonymous scratch cells
have indices but no declared names. -/
structure Names (g : Shape) where
  slots : List (String × Slot g) := []
  buffers : List (String × Buffer g) := []

/-- Construct a positive constant bound without truncating it to the word width. -/
def bound (n : Nat) (fits : 0 < n ∧ n < 2 ^ w := by decide) : Expr w g :=
  .lit (.ofFin ⟨n, fits.2⟩)

/-- A specified checkpoint has a declared signature and can be evaluated
using only slots available before the request. -/
def OnEmpty.Valid (xs : List (Slot g)) : OnEmpty w g → Prop
  | .unspecified => True
  | .need tag es => g.requests.lookup tag = some es.length ∧ ∀ e ∈ es, inputs e ⊆ xs

namespace Cmd

/-- Sequence commands without inserting a trailing skip after a return. -/
def block : List (Cmd w g) → Cmd w g
  | [] => .op .skip
  | [c] => c
  | c :: d :: rest => .seq c (block (d :: rest))

/-- Finish the entry. Application failures use the same declared exits as successes. -/
def done (tag : String) (fields : List (Expr w g)) : Cmd w g := .op (.ret tag fields)

private def checkWord (x : Slot g) : OnEmpty w g → Checker g
  | .unspecified => fun xs => some (some (x :: xs))
  | .need tag es => Checker.read x tag es

/-- Reject zero literals. A computed bound still needs a positivity proof
under the precondition and path to this draw. -/
private def boundReady (xs : List (Slot g)) : Expr w g → Bool
  | .lit n => n != 0
  | e => e.ready xs

/-- Both the bound and any checkpoint fields are checked in the incoming
frame. The destination becomes available only on the success path. -/
def check : Cmd w g → Checker g
  | .op a => Checker.op a
  | .word x k => checkWord x k
  | .uniform x n k => fun xs =>
    if boundReady xs n then checkWord x k xs else none
  | .seq c d => Checker.seq c.check d.check
  | .branch p c d => Checker.branch p c.check d.check
  | .loop p c => Checker.loop p c.check

/-- The same entry checks as the word language, extended to draw sites. -/
def valid (c : Cmd w g) : Bool := w > 0 && Checker.closed c.check

/-- A raw draw checks its checkpoint and initializes exactly one destination. -/
theorem check_word_iff {x : Slot g} {k : OnEmpty w g} {xs : List (Slot g)} {ys : Flow g} :
    (word x k).check xs = some ys ↔ k.Valid xs ∧ ys = some (x :: xs) := by
  cases k <;> simp [check, checkWord, Checker.read, OnEmpty.Valid, List.all_eq_true,
    Expr.ready_iff, eq_comm (a := ys)]

/-- In particular, even if the destination occurs in the bound or in a saved
field, that dependency must be available on entry. The zero test here is
syntactic, so the guard on a computed bound remains a semantic obligation. -/
theorem check_uniform_iff {x : Slot g} {n : Expr w g} {k : OnEmpty w g}
    {xs : List (Slot g)} {ys : Flow g} :
    (uniform x n k).check xs = some ys ↔
      n ≠ .lit 0 ∧ inputs n ⊆ xs ∧ k.Valid xs ∧ ys = some (x :: xs) := by
  have ready : boundReady xs n = true ↔ n ≠ .lit 0 ∧ inputs n ⊆ xs := by
    cases n <;> simp [boundReady, Expr.ready_iff, inputs]
  rw [← check_word_iff, ← and_assoc, ← ready]
  simp [check]

/-- Embed a word program literally. Even a recognizable retry loop stays a loop. -/
def ofStmt : Stmt w g → Cmd w g
  | .op a => .op a
  | .read x tag es => .word x (.need tag es)
  | .seq c d => .seq (ofStmt c) (ofStmt d)
  | .branch p c d => .branch p (ofStmt c) (ofStmt d)
  | .loop p c => .loop p (ofStmt c)

/-- Recover just the exact word fragment. Never invent a refill contract or
choose an algorithm for a bounded draw, even inside a branch or loop. -/
def toStmt? : Cmd w g → Option (Stmt w g)
  | .op a => some (.op a)
  | .word x (.need tag es) => some (.read x tag es)
  | .word _ .unspecified | .uniform .. => none
  | .seq c d => do return .seq (← c.toStmt?) (← d.toStmt?)
  | .branch p c d => do return .branch p (← c.toStmt?) (← d.toStmt?)
  | .loop p c => do return .loop p (← c.toStmt?)

/-- Embedding preserves the analysis in every surrounding frame, including
failures and the slots available after a fragment. -/
@[simp] theorem check_ofStmt (s : Stmt w g) : (ofStmt s).check = s.check := by
  induction s <;> simp [ofStmt, check, Stmt.check, checkWord, *]

/-- Embedding accepts exactly the same entries as the word checker. -/
@[simp] theorem valid_ofStmt (s : Stmt w g) : (ofStmt s).valid = s.valid := by
  simp [valid, Stmt.valid]

/-- Exact recovery includes control structure, checkpoint payloads and slot names. -/
@[simp] theorem toStmt?_ofStmt (s : Stmt w g) : (ofStmt s).toStmt? = some s := by
  induction s <;> simp [ofStmt, toStmt?, *]

/-- A successful projection certifies that every draw was already a
checkpointed raw word request. -/
theorem toStmt?_eq_some_iff {c : Cmd w g} {s : Stmt w g} :
    c.toStmt? = some s ↔ c = ofStmt s := by
  refine ⟨fun h => ?_, fun h => h ▸ toStmt?_ofStmt s⟩
  induction c generalizing s with
  | op a =>
    simp [toStmt?] at h
    subst s
    rfl
  | word x k =>
    cases k <;> simp [toStmt?] at h
    subst s
    rfl
  | uniform => simp [toStmt?] at h
  | seq c d ihc ihd | branch _ c d ihc ihd =>
    simp only [toStmt?, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    rw [ihc ha, ihd hb]
    rfl
  | loop _ c ih =>
    simp only [toStmt?, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨a, ha, rfl⟩ := h
    rw [ih ha]
    rfl

end Cmd

/-- A closed sampling program with a statically checked frame and interface. -/
structure Program (w : Nat) (g : Shape) where
  body : Cmd w g
  checked : body.valid = true

namespace Program

/-- Use an existing checked entry as a sampling program. -/
def ofEntry (e : Entry w g) : Program w g :=
  ⟨Cmd.ofStmt e.body, by simpa using e.checked⟩

/-- Pass an already concrete program to Kuno's existing execution and compiler APIs. -/
def toEntry? (p : Program w g) : Option (Entry w g) :=
  match h : p.body.toStmt? with
  | none => none
  | some s => some ⟨s, by
    rw [← Cmd.valid_ofStmt, ← Cmd.toStmt?_eq_some_iff.mp h]
    exact p.checked⟩

/-- Round-tripping any checked entry preserves the exact input to the compiler. -/
@[simp] theorem toEntry?_ofEntry (e : Entry w g) : (ofEntry e).toEntry? = some e := by
  unfold toEntry?
  split <;> rename_i h <;> simp [ofEntry] at h
  subst_vars
  rfl

/-- The compiler interface accepts exactly the embedded entries. -/
theorem toEntry?_eq_some_iff {p : Program w g} {e : Entry w g} :
    p.toEntry? = some e ↔ p = ofEntry e := by
  refine ⟨fun h => ?_, fun h => h ▸ toEntry?_ofEntry e⟩
  unfold toEntry? at h
  split at h
  · contradiction
  · rename_i s hs
    obtain rfl := Option.some.inj h
    cases p
    simp only [ofEntry, Program.mk.injEq]
    exact Cmd.toStmt?_eq_some_iff.mp hs

end Program
end Kuno.Sampling
