import Kuno.Lang.Run
import Kraken.X64.Syntax

/-!
# Kuno to Kraken x86-64

The caller supplies a writable word frame, a tape pointer and a word count.
R8 retains the count, R9 is the cursor. Expressions produce RAX. Binary
operations load simple right operands directly into RCX by default and
spill complex operands. RDX holds a high word or remainder. A plan may
cache two scalars in R11 and R10, updating their frame cells on every write.
-/

namespace Kuno.Compiler

open Lang
abbrev W := BitVec 64
abbrev ins (o : Operation .W64) : Directive := .instr (.regular .W64 .W64 o)
abbrev one (o : Operation .W64) : Program := [ins o]
abbrev reg (r : Reg64) : RegOrMem .W64 := .reg (.low r _)
abbrev arg (r : Reg64) : Operand .W64 := .regOrMem (reg r)
abbrev lit (x : W) : Operand .W64 := .imm (.int64 (.ofBitVec x))
abbrev num (n : Nat) := BitVec.ofNat 64 n

variable {g : Shape}

def lenPos (a : Buffer g) := g.slots + a.val
def ptrPos (a : Buffer g) := g.slots + g.buffers.length + a.val
def outPos (g : Shape) (i : Nat) := g.slots + 2 * g.buffers.length + 2 * i
def tmpPos (g : Shape) (i : Nat) := outPos g i + 1

def frame (i : Nat) : RegOrMem .W64 :=
  .mem ⟨some (.reg .rdi), none, .int64 (.ofBitVec (num (8*i)))⟩

def indexed (base idx : Reg64) : RegOrMem .W64 :=
  .mem ⟨some (.reg base), some ⟨idx, .W64⟩, .int64 0⟩

def get (r : Reg64) (i : Nat) := one (.mov (reg r) (.regOrMem (frame i)))
def put (i : Nat) (r : Reg64) := one (.mov (frame i) (arg r))
def imm (x : W) := one (.mov (reg .rax) (lit x))
def mark (l : String) : Program := [.label l]
def jump (l : String) :=
  one (.jmp (.rel (.sub (.label l) .after_current_instruction)))

def doneId (g : Shape) (k : String) := num (5 + (g.results.map Prod.fst).idxOf k)
def needId (g : Shape) (k : String) :=
  num (5 + g.results.length + (g.requests.map Prod.fst).idxOf k)

def faultId : Fault → W
  | .divideZero => 1
  | .zeroCtz => 2
  | .bounds => 3
  | .readOnly => 4

def status (g : Shape) : Control 64 → W
  | .running => 0
  | .done k _ => doneId g k
  | .need k _ => needId g k
  | .fault f => faultId f

def payload : Control 64 → List W
  | .done _ vs | .need _ vs => vs
  | _ => []

def leave (code : W) : Program :=
  imm code ++ one (.mov (reg .rdx) (arg .r9)) ++ one .ret

/-- Each extra level on the left needs one more live temporary. -/
def depth : Expr 64 g → Nat
  | .lit _ | .slot _ | .len _ => 0
  | .shr e _ => depth e
  | .add a b | .sub a b | .mask a b => max (depth a + 1) (depth b)

def pairDepth (a b : Expr 64 g) := max (depth a + 1) (depth b)
def fieldsDepth : List (Expr 64 g) → Nat
  | [] => 0
  | e :: es => max (depth e) (fieldsDepth es)

def testDepth : Test 64 g → Nat
  | .eq a b | .lt a b => pairDepth a b
  | .neg t => testDepth t
  | .both p q => max (testDepth p) (testDepth q)

def opDepth : Op 64 g → Nat
  | .skip => 0
  | .set _ e | .ctz _ e | .load _ _ e => depth e
  | .mulWide _ _ a b | .divRem _ _ a b | .store _ a b => pairDepth a b
  | .ret _ es => max es.length (fieldsDepth es)

def budget : Stmt 64 g → Nat
  | .op a => opDepth a
  | .read _ _ es => max es.length (fieldsDepth es)
  | .seq a b => max (budget a) (budget b)
  | .branch p a b => max (testDepth p) (max (budget a) (budget b))
  | .loop p a => max (testDepth p) (budget a)

def frameWords (e : Entry 64 g) := outPos g (budget e.body)

def pairCode (g : Shape) (d : Nat) (l r : Program) :=
  r ++ put (tmpPos g d) .rax ++ l ++ get .rcx (tmpPos g d)

/-- Independently selectable lowering passes for a region of an entry. -/
structure Passes where
  direct : Bool := true
  fallthrough : Bool := true
  reorder : Bool := false
  deriving Repr, DecidableEq

/-- An offline choice of lowering strategy. A slot hint outside the shape
simply disables caching. Changing a plan never changes the frame ABI. -/
structure Plan where
  outer : Passes := {}
  loops : Passes := {}
  cache : Option Nat := none
  second : Option Nat := none
  regions : List (String × Passes) := []
  allocations : List (String × List Nat) := []
  guarded : Bool := false
  select : Bool := false
  deriving Repr, DecidableEq

def Plan.baseline : Plan := { outer := ⟨false, false, false⟩, loops := ⟨false, false, false⟩ }
def Plan.fast : Plan := {}

private def slotHint (g : Shape) (index : Option Nat) : Option (Slot g) := do
  let i ← index
  if h : i < g.slots then some ⟨i, h⟩ else none

def Plan.pinned (plan : Plan) (g : Shape) := slotHint g plan.cache

/-- Caller-save allocation. RDX is free during checked buffer accesses. -/
structure Pins (g : Shape) where
  first : Option (Slot g)
  second : Option (Slot g)
  deriving DecidableEq

def Plan.allocate (plan : Plan) (g : Shape) : Pins g :=
  ⟨plan.pinned g, slotHint g plan.second⟩

def Pins.base (pin : Pins g) : Reg64 :=
  if pin.second.isSome then .rdx else .r10

def shift (n : Fin 64) :=
  one (.shr (reg .rax) (.imm8 (.int64 (.ofNat n.val))))

def slotRead (pin : Pins g) (r : Reg64) (x : Slot g) :=
  if pin.first = some x then one (.mov (reg r) (arg .r11))
  else if pin.second = some x then one (.mov (reg r) (arg .r10))
  else get r x.val

/-- Write through so the original final memory invariant holds on every exit. -/
def assign (pin : Pins g) (x : Slot g) (r : Reg64) :=
  put x.val r ++ (if pin.first = some x then one (.mov (reg .r11) (arg r)) else []) ++
    (if pin.second = some x then one (.mov (reg .r10) (arg r)) else [])

/-- A leaf on the right can load RCX after the whole left operand. All
other pairs retain the recursive spill discipline. -/
def right (pin : Pins g) : Expr 64 g → Option Program
  | .lit v => some (one (.mov (reg .rcx) (lit v)))
  | .slot x => some (slotRead pin .rcx x)
  | .len a => some (get .rcx (lenPos a))
  | _ => none

def operands (pin : Pins g) (opt : Passes) (d : Nat)
    (b : Expr 64 g) (l r : Program) : Program :=
  match (if opt.direct then right pin b else none) with
  | some load => l ++ load
  | none => pairCode g d l r

/-- Small nonnegative immediates have an exact signed byte encoding. -/
def immediate (opt : Passes) : Expr 64 g → Option W
  | .lit v => if opt.direct && v.toNat < 128 then some v else none
  | _ => none

/-- When both registers are in use, consume a resident operand in place.
The legacy single-cache plans retain their original instruction sequences. -/
def resident (pin : Pins g) (opt : Passes) : Expr 64 g → Option Reg64
  | .slot x =>
    if opt.direct && pin.second.isSome then
      if pin.first = some x then some .r11
      else if pin.second = some x then some .r10 else none
    else none
  | _ => none

def binary (pin : Pins g) (opt : Passes) (d : Nat)
    (b : Expr 64 g) (l r : Program) (alu : Operand .W64 → Operation .W64) : Program :=
  match immediate opt b with
  | some v => l ++ one (alu (lit v))
  | none =>
    match resident pin opt b with
    | some reg => l ++ one (alu (arg reg))
    | none => operands pin opt d b l r ++ one (alu (arg .rcx))

/-- A commutative add can consume a resident left input after evaluating
a complex right input. No intermediate word is written to the spill area. -/
def addCode (pin : Pins g) (opt : Passes) (d : Nat)
    (a b : Expr 64 g) (l r : Program) :=
  match (if opt.reorder then resident pin opt a else none) with
  | some src => r ++ one (.add (reg .rax) (arg src))
  | none => binary pin opt d b l r (.add (reg .rax))

def expr (pin : Pins g) (opt : Passes) (d : Nat) : Expr 64 g → Program
  | .lit v => imm v
  | .slot x => slotRead pin .rax x
  | .len a => get .rax (lenPos a)
  | .add a b => addCode pin opt d a b (expr pin opt (d+1) a) (expr pin opt d b)
  | .sub a b => binary pin opt d b (expr pin opt (d+1) a) (expr pin opt d b)
      (.sub (reg .rax))
  | .mask a b => binary pin opt d b (expr pin opt (d+1) a) (expr pin opt d b)
      (.and (reg .rax))
  | .shr a n => expr pin opt d a ++ shift n

def pair (pin : Pins g) (opt : Passes) (a b : Expr 64 g) :=
  operands pin opt 0 b (expr pin opt 1 a) (expr pin opt 0 b)

def fields (pin : Pins g) (opt : Passes) (i : Nat) : List (Expr 64 g) → Program
  | [] => []
  | e :: es => expr pin opt 0 e ++ put (outPos g i) .rax ++ fields pin opt (i+1) es

def chooseBranch (lt fall : Bool) (y n : String) : Program :=
  if fall then one (.jcc (if lt then .nc else .nz) n)
  else one (.jcc (if lt then .c else .z) y) ++ jump n

def compareTo (pin : Pins g) (opt : Passes) (a b : Expr 64 g)
    (lt fall : Bool) (y n : String) :=
  binary pin opt 0 b (expr pin opt 1 a) (expr pin opt 0 b) (.cmp (reg .rax)) ++
    chooseBranch lt fall y n

def test (pin : Pins g) (opt : Passes) (fall : Bool) (l y n : String) :
    Test 64 g → Program
  | .eq a b => compareTo pin opt a b false fall y n
  | .lt a b => compareTo pin opt a b true fall y n
  | .neg t => test pin opt false l n y t
  | .both p q => test pin opt opt.fallthrough (l ++ "p") (l ++ "q") n p ++
      mark (l ++ "q") ++ test pin opt fall (l ++ "q") y n q

def check (l : String) (r : Reg64) (b : Operand .W64) (cc : CondCode) (fail : Program) :=
  one (.cmp (reg r) b) ++ one (.jcc cc l) ++ fail ++ mark l

def bounds (pin : Pins g) (l : String) (a : Buffer g) :=
  get pin.base (lenPos a) ++ check l .rax (arg pin.base) .c (leave (faultId .bounds)) ++
    get pin.base (ptrPos a)

abbrev Guard (g : Shape) := List (Slot g × Buffer g)

def guardOf (enabled : Bool) : Test 64 g → Guard g
  | .lt (.slot x) (.len a) => if enabled then [(x, a)] else []
  | _ => []

/-- A successful load establishes a bound, except when it overwrites the
index. Stores preserve all lengths. Forget facts across other statements. -/
def after (enabled : Bool) (facts : Guard g) : Stmt 64 g → Guard g
  | .op (.load dst a (.slot i)) =>
    if enabled then ((i, a) :: facts).filter (fun t => t.1 != dst) else []
  | .op (.store ..) => facts
  | _ => []

def guardedBy (fact : Guard g) (a : Buffer g) : Expr 64 g → Bool
  | .slot x => decide ((x, a) ∈ fact)
  | _ => false

def checkedBase (pin : Pins g) (l : String) (a : Buffer g) (skipCheck : Bool) :=
  if skipCheck then get pin.base (ptrPos a) else bounds pin l a

def loadAt (pin : Pins g) (fact : Guard g) (l : String) (x : Slot g)
    (a : Buffer g) (idx : Expr 64 g) :=
  checkedBase pin l a (guardedBy fact a idx) ++
    one (.mov (reg .rax) (.regOrMem (indexed pin.base .rax))) ++ assign pin x .rax

/-- A grouped index computation and load need no intervening frame reload.
Retain the index write, which is observable even if the load faults. -/
def indexedLoad (pin : Pins g) (opt : Passes) (l : String) :
    Stmt 64 g → Stmt 64 g → Option Program
  | .op (.set x value), .op (.load y a (.slot i)) =>
    if opt.reorder && x == i then
      some (expr pin opt 0 value ++ assign pin x .rax ++ loadAt pin [] l y a (.slot i))
    else none
  | _, _ => none

def op (pin : Pins g) (opt : Passes) (fact : Guard g) (l : String) : Op 64 g → Program
  | .skip => []
  | .set x e => expr pin opt 0 e ++ assign pin x .rax
  | .mulWide hi lo a b =>
    pair pin opt a b ++ one (.mul (reg .rcx)) ++ assign pin hi .rdx ++ assign pin lo .rax
  | .divRem q r a b =>
    pair pin opt a b ++ check l .rcx (lit 0) .nz (leave (faultId .divideZero)) ++
      one (.mov (reg .rdx) (lit 0)) ++ one (.div (reg .rcx)) ++ assign pin q .rax ++ assign pin r .rdx
  | .ctz x a =>
    expr pin opt 0 a ++ check l .rax (lit 0) .nz (leave (faultId .zeroCtz)) ++
      one (.tzcnt .rax (reg .rax)) ++ assign pin x .rax
  | .load x a i =>
    expr pin opt 0 i ++ loadAt pin fact l x a i
  | .store a i e =>
    if g.buffers.get a == .ro then leave (faultId .readOnly)
    else pair pin opt i e ++ checkedBase pin l a (guardedBy fact a i) ++
      one (.mov (indexed pin.base .rax) (arg .rcx))
  | .ret k es => fields pin opt 0 es ++ leave (doneId g k)

def read (pin : Pins g) (opt : Passes) (l : String) (x : Slot g) (k : String)
    (es : List (Expr 64 g)) :=
  check l .r9 (arg .r8) .c (fields pin opt 0 es ++ leave (needId g k)) ++
    one (.mov (reg .rax) (.regOrMem (indexed .rsi .r9))) ++
    one (.inc (reg .r9)) ++ assign pin x .rax

/-- An arm ending in a return cannot reach its join. -/
def terminal : Stmt 64 g → Bool
  | .op (.ret ..) => true
  | .seq _ b => terminal b
  | .branch _ a b => terminal a && terminal b
  | _ => false

def joinJump (opt : Passes) (a : Stmt 64 g) (dest : String) : Program :=
  if opt.fallthrough && terminal a then [] else jump dest

def preloadOne (r : Reg64) : Option (Slot g) → Program
  | none => []
  | some x => get r x.val

def preload (pin : Pins g) := preloadOne .r11 pin.first ++ preloadOne .r10 pin.second

/-- Only spill-free caller-save mirrors change at region boundaries. -/
def repin (src dst : Pins g) : Program := if src = dst then [] else preload dst

def region (outer inner : Pins g) (code : Program) :=
  repin outer inner ++ code ++ repin inner outer

structure Policy (g : Shape) where
  loops : String → Passes
  place : String → Pins g → Pins g
  guarded : Bool
  select : Bool

def Plan.policy (plan : Plan) (g : Shape) (root : String) : Policy g where
  loops label := (plan.regions.lookup (label.drop root.length).toString).getD plan.loops
  place label pin :=
    match plan.allocations.lookup (label.drop root.length).toString with
    | none => pin
    | some xs => ⟨slotHint g xs[0]?, slotHint g xs[1]?⟩
  guarded := plan.guarded
  select := plan.select

/-- Convert two scalar updates to conditional moves. Compute the addition
before the comparison and keep its result in RDX across the first update. -/
def selectUpdates (pin : Pins g) (a b x u y v : Slot g) (k : W) : Program :=
  slotRead pin .rax v ++ one (.add (reg .rax) (lit k)) ++
    one (.mov (reg .rdx) (arg .rax)) ++
    slotRead pin .rax a ++ slotRead pin .rcx b ++ one (.cmp (reg .rax) (arg .rcx)) ++
    slotRead pin .rax x ++ slotRead pin .rcx u ++ one (.cmovcc .c (.low .rax _) (reg .rcx)) ++
    assign pin x .rax ++ slotRead pin .rax y ++ one (.cmovcc .nc (.low .rax _) (reg .rdx)) ++
    assign pin y .rax

def selectCode (enabled : Bool) (pin : Pins g) :
    Test 64 g → Stmt 64 g → Stmt 64 g → Option Program
  | .lt (.slot a) (.slot b), .op (.set x (.slot u)), .op (.set y (.add (.slot v) (.lit k))) =>
    if enabled && k.toNat < 128 then some (selectUpdates pin a b x u y v k) else none
  | _, _, _ => none

/-- Labels use the path through the syntax tree. A branch has one join
and a loop has a single back edge, irrespective of how often it runs. -/
def stmt (pin : Pins g) (opt : Passes) (policy : Policy g) (fact : Guard g) (l : String) :
    Stmt 64 g → Program
  | .op a => op pin opt fact (l ++ "ok") a
  | .read x k es => read pin opt (l ++ "ok") x k es
  | .seq a b =>
    let pa := policy.place (l ++ "a") pin
    let pb := policy.place (l ++ "b") pin
    (indexedLoad pin opt (l ++ "ok") a b).getD (
      region pin pa (stmt pa opt policy fact (l ++ "a") a) ++
        region pin pb (stmt pb opt policy (after policy.guarded fact a) (l ++ "b") b))
  | .branch p a b =>
    let pa := policy.place (l ++ "a") pin
    let pb := policy.place (l ++ "b") pin
    (selectCode policy.select pin p a b).getD (
      test pin opt opt.fallthrough (l ++ "t") (l ++ "yes") (l ++ "no") p ++ mark (l ++ "yes") ++
      region pin pa (stmt pa opt policy (guardOf policy.guarded p) (l ++ "a") a) ++
      joinJump opt a (l ++ "end") ++ mark (l ++ "no") ++
      region pin pb (stmt pb opt policy [] (l ++ "b") b) ++ mark (l ++ "end"))
  | .loop p a =>
    let localOpt := policy.loops l
    let pa := policy.place (l ++ "a") pin
    mark (l ++ "head") ++
      test pin localOpt localOpt.fallthrough (l ++ "t") (l ++ "yes") (l ++ "end") p ++
      mark (l ++ "yes") ++
      region pin pa (stmt pa localOpt policy (guardOf policy.guarded p) (l ++ "a") a) ++
      jump (l ++ "head") ++ mark (l ++ "end")

def enter (pin : Pins g) :=
  one (.mov (reg .r8) (arg .rdx)) ++ one (.mov (reg .r9) (lit 0)) ++ preload pin

/-- Checked entries cannot fall off the end. Only the original control-flow
lowering keeps a defensive status-zero exit. -/
def compileWith (plan : Plan) (name : String) (e : Entry 64 g) : Program :=
  let pin := plan.allocate g
  let root := ".L" ++ name ++ "_"
  mark name ++ enter pin ++
    stmt pin plan.outer (plan.policy g root) [] root e.body ++
    (if plan.outer.fallthrough then [] else leave 0)

/-- The standard lowering. Use `Plan.baseline` to reproduce the spill-every-pair emitter. -/
abbrev compile (name : String) (e : Entry 64 g) := compileWith .fast name e

end Kuno.Compiler
