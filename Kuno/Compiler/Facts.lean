import Kuno.Lang.Effects

/-! Small forward analysis for array access. Loop facts survive only if
the body can reestablish them on every path reaching a back edge. -/

namespace Kuno.Compiler
open Lang
variable {g : Shape}

inductive Bound (g : Shape) where
  | index (x : Slot g) (a : Buffer g)
  | cap (x : Slot g) (a : Buffer g)
  | below (x y : Slot g)
  | covers (a b : Buffer g)
  deriving DecidableEq, Repr

abbrev Guard (g : Shape) := List (Bound g)

def Bound.deps : Bound g → List (Slot g)
  | .index x _ | .cap x _ => [x]
  | .below x y => [x, y]
  | .covers .. => []

def guardOf (enabled : Bool) : Test 64 g → Guard g
  | .lt (.slot x) (.len a) => if enabled then [.index x a] else []
  | .lt (.slot x) (.slot y) => if enabled then [.below x y] else []
  | .neg (.lt (.len b) (.len a)) => if enabled then [.covers a b] else []
  | _ => []

def testFacts (enabled propagate : Bool) : Test 64 g → Guard g
  | .both p q => if propagate then
      testFacts enabled propagate p ++ testFacts enabled propagate q else []
  | q => guardOf enabled q

def inherited (propagate : Bool) (facts : Guard g) :=
  if propagate then facts else []

def unchanged (facts : Guard g) (c : Stmt 64 g) : Guard g :=
  facts.filter fun f => f.deps.all fun x => !(writes c).contains x

def learned (x : Slot g) (a : Buffer g) (i : Slot g) : Guard g :=
  if i = x then [] else [.index i a]

/-- The original one-step policy, retained as a selectable baseline. -/
def after (enabled propagate : Bool) (facts : Guard g) : Stmt 64 g → Guard g
  | .op (.load x a (.slot i)) =>
    if enabled then learned x a i ++ unchanged facts (.op (.load x a (.slot i))) else []
  | .op (.store ..) => facts
  | c => if propagate then unchanged facts c else []

def copyCaps (facts : Guard g) (x y : Slot g) : Guard g :=
  facts.filterMap fun
    | .index z a | .cap z a => if y = z then some (.cap x a) else none
    | _ => none

def midBounds (facts : Guard g) (x hi : Slot g) : Guard g :=
  facts.filterMap fun
    | .cap z a => if hi = z then some (.index x a) else none
    | _ => none

def generated (facts : Guard g) : Stmt 64 g → Guard g
  | .op (.load x a (.slot i)) => learned x a i
  | .op (.set x (.len a)) => [.cap x a]
  | .op (.set x (.slot y)) => copyCaps facts x y
  | .op (.set x (.add (.slot l) (.shr (.sub (.slot h) (.slot l')) k))) =>
    if l = l' ∧ k.val = 1 ∧ Bound.below l h ∈ facts then midBounds facts x h else []
  | _ => []

/-- A join keeps the intersection. Nested loops conservatively kill all
facts about slots they might update. -/
def postFacts (facts : Guard g) : Stmt 64 g → Guard g
  | .seq a b => postFacts (postFacts facts a) b
  | .branch _ a b => (postFacts facts a).filter (postFacts facts b).contains
  | c => generated facts c ++ unchanged facts c

def nextFacts (ranges enabled propagate : Bool) (facts : Guard g) (c : Stmt 64 g) :=
  if ranges then postFacts facts c else after enabled propagate facts c

/-- Prove each proposed invariant independently, so dropping another
candidate cannot invalidate its proof. -/
def header (ranges : Bool) (p : Test 64 g) (c : Stmt 64 g) (facts : Guard g) : Guard g :=
  if ranges then facts.filter fun f => (postFacts (testFacts true true p ++ [f]) c).contains f
  else []

def paired (p : Test 64 g) (facts : Guard g) : Guard g :=
  match p with
  | .lt (.slot x) (.len a) => facts.filterMap fun
    | .covers u v => if a = u then some (.index x v) else none
    | _ => none
  | _ => []

def bodyFacts (ranges enabled propagate : Bool) (p : Test 64 g) (c : Stmt 64 g)
    (facts : Guard g) : Guard g :=
  let inv := header ranges p c facts
  testFacts enabled propagate p ++ paired p inv ++ inv

def guardedBy (fact : Guard g) (a : Buffer g) : Expr 64 g → Bool
  | .slot x => decide (Bound.index x a ∈ fact)
  | _ => false

end Kuno.Compiler
