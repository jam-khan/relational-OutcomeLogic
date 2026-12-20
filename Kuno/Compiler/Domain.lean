import Kuno.Lang.Effects

/-! Local range facts for array access and word arithmetic. -/

namespace Kuno.Compiler
open Lang
variable {g : Shape}

inductive Bound (g : Shape) where
  | index (x : Slot g) (a : Buffer g)
  | cap (x : Slot g) (a : Buffer g)
  | below (x y : Slot g)
  | covers (a b : Buffer g)
  | positive (x : Slot g)
  | narrow (x : Slot g)
  | zero (x : Slot g)
  | front (i : Slot g) (a : Buffer g)
  | gap (i : Slot g) (a : Buffer g) (parity : Nat)
  | span (x : Slot g) (a : Buffer g)
  | factor (product operand : Slot g)
  | scale (x i : Slot g)
  | rank (x i : Slot g)
  deriving DecidableEq, Repr

abbrev Guard (g : Shape) := List (Bound g)

def Bound.deps : Bound g → List (Slot g)
  | .index x _ | .cap x _ => [x]
  | .below x y => [x, y]
  | .covers .. => []
  | .positive x | .narrow x | .zero x | .front x _ | .gap x .. | .span x _ => [x]
  | .factor x i | .scale x i | .rank x i => [x,i]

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

/-- Additional forward facts are opt-in so the earlier plans remain replayable. -/
inductive Analysis where
  | plain | sample | paired
  deriving Repr, DecidableEq

/-- A true conjunct can establish a nonzero divisor even on the slow path
of a sampler whose entry accepts a zero bound. -/
def observation (mode : Analysis) : Test 64 g → Guard g
  | .lt _ (.slot y) => [.positive y]
  | .lt (.slot i) (.len a) => [.front i a]
  | .lt (.slot x) (.lit k) => if k.toNat ≤ 2^32 then [.narrow x] else []
  | .eq (.mask (.sub (.len a) (.slot i)) (.lit m)) (.lit k) =>
    if mode = .paired ∧ m = 1 ∧ k = 0 then [.gap i a 0] else []
  | _ => []

def observations (mode : Analysis) : Test 64 g → Guard g
  | .both p q => observations mode p ++ observations mode q
  | p => observation mode p

def branchFacts (mode : Analysis) (enabled propagate : Bool) (p : Test 64 g) :=
  testFacts enabled propagate p ++ if mode = .plain then [] else observations mode p

/-- Leaving a scalar prologue proves that any remaining work comes in pairs. -/
def exitFacts (mode : Analysis) : Test 64 g → Guard g
  | .both (.lt (.slot i) (.len a)) (.neg (.both _ (.eq
      (.mask (.sub (.len b) (.slot j)) (.lit m)) (.lit k)))) =>
    if mode = .paired ∧ a = b ∧ i = j ∧ m = 1 ∧ k = 0 then [.gap i a 0] else []
  | _ => []

def twoLeft (facts : Guard g) (i : Slot g) (a : Buffer g) :=
  facts.contains (.front i a) && facts.contains (.gap i a 0)

def buffersFor (g : Shape) := List.finRange g.buffers.length

def positive (facts : Guard g) : Expr 64 g → Bool
  | .slot x => facts.contains (.positive x) || facts.any fun
      | .factor p y => y == x && facts.contains (.positive p)
      | _ => false
  | .lit v => v != 0
  | .add (.slot i) (.lit k) => (buffersFor g).any fun a =>
    (k == 1 && facts.contains (.front i a)) || (k == 2 && twoLeft facts i a)
  | _ => false

def narrow (facts : Guard g) : Expr 64 g → Bool
  | .slot x => facts.contains (.narrow x)
  | .lit v => v.toNat < 2^32
  | _ => false

/-- The exclusive upper bound of an index is positive and fits in the buffer. -/
def fitsRange (facts : Guard g) (a : Buffer g) : Expr 64 g → Bool
  | .slot x => facts.contains (.span x a)
  | .add (.slot i) (.lit k) =>
    (k == 1 && facts.contains (.front i a)) || (k == 2 && twoLeft facts i a)
  | _ => false

def withBuffers (f : Buffer g → Guard g) := (buffersFor g).flatMap f

def stepFacts (facts : Guard g) (x i : Slot g) (a : Buffer g) : Guard g :=
  if x = i ∧ Bound.front i a ∈ facts then
    if Bound.gap i a 0 ∈ facts then [.gap x a 1, .front x a, .index x a]
    else if Bound.gap i a 1 ∈ facts then [.gap x a 0] else []
  else []

/-- Even if the multiplication wraps, a nonzero low half rules out a
zero operand. Both slots have to survive until the division. -/
def factorFact (hi lo : Slot g) : Expr 64 g → Guard g
  | .slot y => if y ≠ hi ∧ y ≠ lo then [.factor lo y] else []
  | _ => []

def productFacts (facts : Guard g) (hi lo : Slot g) (u v : Expr 64 g) : Guard g :=
  match u, v with
  | .add (.slot i) (.lit k), .add (.slot j) (.lit l) =>
    if i = j ∧ k = 1 ∧ l = 2 ∧ i ≠ hi ∧ i ≠ lo then [.scale lo i] else []
  | _, .slot x => facts.filterMap fun
    | .scale y i => if x = y ∧ i ≠ lo ∧ i ≠ hi then some (.rank hi i) else none
    | _ => none
  | _, _ => []

def quotientFacts (facts : Guard g) (q r : Slot g) (u v : Expr 64 g) (a : Buffer g) : Guard g :=
  match u, v with
  | .slot x, .add (.slot i) (.lit k) =>
    if k = 2 ∧ twoLeft facts i a = true ∧ Bound.rank x i ∈ facts then
      [.index q a, .index r a] else []
  | _, _ => []

def sampleFacts (facts : Guard g) : Stmt 64 g → Guard g
  | .op (.set x (.add (.slot i) (.lit k))) => withBuffers fun a =>
    (if fitsRange facts a (.add (.slot i) (.lit k)) then [.span x a, .positive x] else []) ++
    (if k = 1 then stepFacts facts x i a else [])
  | .op (.mulWide hi lo u v) =>
    if hi = lo then [] else
      (if narrow facts u && narrow facts v then [Bound.zero hi] else []) ++
      productFacts facts hi lo u v ++ factorFact hi lo v ++ withBuffers fun a =>
        if fitsRange facts a v then [.index hi a] else []
  | .op (.divRem q r u v) =>
    if q = r then [] else withBuffers fun a =>
      quotientFacts facts q r u v a ++
      (if fitsRange facts a v then [.index r a] else []) ++
      (match u with
      | .slot x => if Bound.index x a ∈ facts then [.index q a, .index r a] else []
      | _ => [])
  | _ => []

end Kuno.Compiler
