import Kuno.Compiler.Domain

/-! Propagate facts through joins and loop back edges. -/

namespace Kuno.Compiler
open Lang
variable {g : Shape}

/-- Keep a retry result only if the loop body reestablishes it using
inputs unchanged by every attempt. The zero-trip path needs it too. -/
def postFacts (mode : Analysis) (facts : Guard g) : Stmt 64 g → Guard g
  | .seq a b => postFacts mode (postFacts mode facts a) b
  | .branch _ a b => (postFacts mode facts a).filter (postFacts mode facts b).contains
  | .loop p a =>
    let fixed := unchanged facts a
    if mode = .plain then fixed else
      exitFacts mode p ++ facts.filter fun f => fixed.contains f || (postFacts mode fixed a).contains f
  | c => generated facts c ++ unchanged facts c ++
      if mode = .plain then [] else sampleFacts facts c

def nextFacts (mode : Analysis) (ranges enabled propagate : Bool) (facts : Guard g) (c : Stmt 64 g) :=
  if ranges then postFacts mode facts c else after enabled propagate facts c

/-- Prove each proposed invariant independently, so dropping another
candidate cannot invalidate its proof. -/
def header (mode : Analysis) (ranges : Bool) (p : Test 64 g) (c : Stmt 64 g) (facts : Guard g) : Guard g :=
  if ranges then facts.filter fun f => (postFacts mode (branchFacts mode true true p ++ [f]) c).contains f
  else []

def paired (p : Test 64 g) (facts : Guard g) : Guard g :=
  match p with
  | .lt (.slot x) (.len a) => facts.filterMap fun
    | .covers u v => if a = u then some (.index x v) else none
    | _ => none
  | _ => []

def bodyFacts (mode : Analysis) (ranges enabled propagate : Bool) (p : Test 64 g) (c : Stmt 64 g)
    (facts : Guard g) : Guard g :=
  let inv := header mode ranges p c facts
  branchFacts mode enabled propagate p ++ paired p inv ++ inv

def guardedBy (fact : Guard g) (a : Buffer g) : Expr 64 g → Bool
  | .slot x => decide (Bound.index x a ∈ fact)
  | _ => false

end Kuno.Compiler
