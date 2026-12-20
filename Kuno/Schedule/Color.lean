import Kuno.Schedule.Liveness

/-! Greedy coloring of private scalar cells. The graph and the order are
heuristics. The simulation checks each actual write against its continuation,
including the next iteration of a loop. -/

namespace Kuno.Schedule
open Lang
variable {g : Shape}

abbrev Homes (g : Shape) := Slot g → Slot g

def moveExpr (ρ : Homes g) : Expr 64 g → Expr 64 g
  | .slot x => .slot (ρ x)
  | .lit x => .lit x
  | .len a => .len a
  | .add a b => .add (moveExpr ρ a) (moveExpr ρ b)
  | .sub a b => .sub (moveExpr ρ a) (moveExpr ρ b)
  | .mask a b => .mask (moveExpr ρ a) (moveExpr ρ b)
  | .shr a n => .shr (moveExpr ρ a) n

def moveTest (ρ : Homes g) : Test 64 g → Test 64 g
  | .eq a b => .eq (moveExpr ρ a) (moveExpr ρ b)
  | .lt a b => .lt (moveExpr ρ a) (moveExpr ρ b)
  | .neg p => .neg (moveTest ρ p)
  | .both p q => .both (moveTest ρ p) (moveTest ρ q)

def moveOp (ρ : Homes g) : Op 64 g → Op 64 g
  | .skip => .skip
  | .set x a => .set (ρ x) (moveExpr ρ a)
  | .mulWide x y a b => .mulWide (ρ x) (ρ y) (moveExpr ρ a) (moveExpr ρ b)
  | .divRem x y a b => .divRem (ρ x) (ρ y) (moveExpr ρ a) (moveExpr ρ b)
  | .ctz x a => .ctz (ρ x) (moveExpr ρ a)
  | .load x b i => .load (ρ x) b (moveExpr ρ i)
  | .store b i a => .store b (moveExpr ρ i) (moveExpr ρ a)
  | .ret tag es => .ret tag (es.map (moveExpr ρ))

/-- A definition may overwrite a dying input, never a different live output. -/
def Separate (ρ : Homes g) (out : Live) (x : Slot g) :=
  ∀ i : Slot g, i.val ∈ out → x ≠ i → ρ x ≠ ρ i

instance (ρ : Homes g) (out : Live) (x : Slot g) : Decidable (Separate ρ out x) := by
  unfold Separate
  infer_instance

def safeOp (ρ : Homes g) (out : Live) : Op 64 g → Bool
  | .set x _ | .load x .. | .ctz x _ => decide (Separate ρ out x)
  | .mulWide x y .. | .divRem x y .. =>
    decide (Separate ρ out x) && decide (Separate ρ out y)
  | _ => true

structure Coloring where
  preferred : List Nat
  split : Bool := false
  deriving Repr

private structure Graph where
  edges : List (Nat × Nat) := []
  copies : List (Nat × Nat) := []

private def Graph.merge (a b : Graph) : Graph :=
  ⟨a.edges ++ b.edges, a.copies ++ b.copies⟩

/-- Include both destinations even if only one is live. They must be distinct
in a well-formed two-result instruction. -/
private def graph : Code g → Live → Graph
  | .seq a b, out => (graph a (backward true b out)).merge (graph b out)
  | .branch _ a b, out => (graph a out).merge (graph b out)
  | .loop p a, out => graph a (backward true (.loop p a) out)
  | c, out =>
    let ws := (effects c).writes
    let copies := match c with
      | .op (.set x (.slot y)) => [(x.val, y.val)]
      | _ => []
    ⟨ws.flatMap (fun x => (ws ++ out).map (x, ·)), copies⟩

private def neighbors (edges : List (Nat × Nat)) (x : Nat) : Live :=
  edges.filterMap fun (i,j) => if x == i then some j else if x == j then some i else none

/-- Color the hottest names first. A copy prefers its partner's cell if
available. At a split, keep every value crossing either boundary in place. -/
def color (cfg : Coloring) (c : Code g) (out : Live) (ρ : Homes g) : Homes g := Id.run do
  let frozen := union (backward true c out) out
  let net := graph c out
  let slots := List.finRange g.slots
  let order := (cfg.preferred ++ (effects c).writes).eraseDups
  let mut assigned := (slots.filter fun x => frozen.contains x.val).map (fun x => (x.val, ρ x))
  for x in order do
    if frozen.contains x then continue
    let occupied := (neighbors net.edges x).filterMap (fun y => assigned.lookup y)
    let affinity := (neighbors net.copies x).filterMap (fun y => assigned.lookup y)
    let choices := affinity ++ (cfg.preferred.filterMap fun i => slots[i]?) ++ slots
    if let some dst := choices.find? (fun y => !occupied.contains y) then
      assigned := (x, dst) :: assigned
  return fun x => (assigned.lookup x.val).getD (ρ x)

/-- This boundary check is independent of the allocator. -/
def localHomes (cfg : Option Coloring) (c : Code g) (out : Live) (ρ : Homes g) : Homes g :=
  match cfg with
  | none => ρ
  | some opt =>
    let chosen := color opt c out ρ
    let boundary := union (backward true c out) out
    fun x => if x.val ∈ boundary then ρ x else chosen x

def nested (cfg : Option Coloring) := cfg.filter Coloring.split

/-- Compute code and its write checks together. Only sequences introduce
local homes, so guards and loop back edges share a single assignment. -/
def place (cfg : Option Coloring) : Code g → Live → Homes g → Code g × Bool
  | .op op, out, ρ =>
    (.op (moveOp ρ (pruneOp out op)), safeOp ρ out op)
  | .read x k es, out, ρ =>
    (.read (ρ x) k (es.map (moveExpr ρ)), decide (Separate ρ out x))
  | .seq a b, out, ρ =>
    let σ := localHomes cfg (.seq a b) out ρ
    let l := place (nested cfg) a (backward true b out) σ
    let r := place (nested cfg) b out σ
    (.seq l.1 r.1, l.2 && r.2)
  | .branch p a b, out, ρ =>
    let l := place cfg a out ρ
    let r := place cfg b out ρ
    (.branch (moveTest ρ p) l.1 r.1, l.2 && r.2)
  | .loop p a, out, ρ =>
    let b := place cfg a (backward true (.loop p a) out) ρ
    (.loop (moveTest ρ p) b.1, b.2)

end Kuno.Schedule
