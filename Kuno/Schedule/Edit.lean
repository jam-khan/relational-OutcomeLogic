import Kuno.Schedule.Motion

/-! Addressing and checked local rewrites. A path is relative to the current
tree. Keep a named cursor across edits to follow the same occurrence. -/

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
