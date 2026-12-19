import Kuno.Lang.Effects
import Kraken.X64.Syntax

/-!
# Kuno to Kraken x86-64

The caller supplies a writable word frame, a tape pointer and a word count.
R8 retains the count, R9 is the cursor. Expressions produce RAX. Binary
operations load simple right operands directly into RCX by default.
An optional pass also keeps complex operands there across accumulator-only
expressions. RDX holds a high word or remainder. A plan may
pin scalar slots or a buffer descriptor in R11 and R10. Optional write-back
keeps pinned scalars in registers until a change of allocation or an exit.
With two such scalars their frame cells can save R12 and R13 for a buffer.
Four more scalars can occupy R14, R15, RBX and RBP, with the original
registers saved in the corresponding frame cells.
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

def returnCode (code : W) : Program :=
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
  temps : Bool := false
  foldInputs : Bool := false
  deriving Repr, DecidableEq

/-- An offline choice of lowering strategy. A slot hint outside the shape
simply disables caching. Changing a plan never changes the frame ABI. -/
structure Plan where
  outer : Passes := {}
  loops : Passes := {}
  cache : Option Nat := none
  second : Option Nat := none
  extra : List Nat := []
  regions : List (String × Passes) := []
  allocations : List (String × List Nat) := []
  guarded : Bool := false
  select : Bool := false
  writeBack : Bool := false
  buffer : Option Nat := none
  propagate : Bool := false
  deriving Repr, DecidableEq

def Plan.baseline : Plan :=
  let slow : Passes := { direct := false, fallthrough := false }
  { outer := slow, loops := slow }
def Plan.fast : Plan := {}

private def slotHint (g : Shape) (index : Option Nat) : Option (Slot g) := do
  let i ← index
  if h : i < g.slots then some ⟨i, h⟩ else none

def Plan.pinned (plan : Plan) (g : Shape) := slotHint g plan.cache

/-- Callee-saved registers independent of the two descriptor registers. -/
inductive Home where
  | h14 | h15 | bx | bp
  deriving DecidableEq, Repr

def Home.reg : Home → Reg64
  | .h14 => .r14
  | .h15 => .r15
  | .bx => .rbx
  | .bp => .rbp

abbrev Bank (g : Shape) := List (Slot g × Home)

/-- Scalar and buffer allocation. RDX is free during checked buffer accesses. -/
structure Pins (g : Shape) where
  first : Option (Slot g)
  second : Option (Slot g)
  writeBack : Bool := false
  buffer : Option (Buffer g) := none
  extra : List Nat := []
  scratch : Bool := false
  deriving DecidableEq

def Plan.allocate (plan : Plan) (g : Shape) : Pins g :=
  let buf := plan.buffer.bind fun i =>
    if h : i < g.buffers.length then some (⟨i, h⟩ : Buffer g) else none
  ⟨plan.pinned g, slotHint g plan.second, plan.writeBack, buf, plan.extra, false⟩

def Compatible (pin : Pins g) (b : Bank g) : Prop :=
  (b.map Prod.fst).Nodup ∧ (b.map Prod.snd).Nodup ∧
  ∀ x ∈ b.map Prod.fst, pin.first ≠ some x ∧ pin.second ≠ some x

instance (pin : Pins g) (b : Bank g) : Decidable (Compatible pin b) := by
  unfold Compatible
  infer_instance

/-- Raw plans are untrusted. A conflicting allocation falls back to the
two ordinary pins. A successful allocation spans the entire region. -/
def Pins.bank (pin : Pins g) : Bank g :=
  let b := (pin.extra.filterMap fun i => slotHint g (some i)).zip
    [Home.h14, .h15, .bx, .bp]
  if Compatible pin b then b else []

/-- Only the designated register copies may be newer than their frame cells. -/
def Pins.pending (pin : Pins g) (x : Slot g) : Prop :=
  pin.writeBack = true ∧ (pin.first = some x ∨ pin.second = some x)

/-- With two distinct register-resident scalars we can temporarily save
R12 and R13 in their unused frame cells. No stack or new ABI space is needed. -/
structure Loan (g : Shape) where
  buf : Buffer g
  x : Slot g
  y : Slot g

def Pins.loan (pin : Pins g) : Option (Loan g) :=
  match pin.buffer, pin.first, pin.second with
  | some a, some x, some y =>
    if pin.writeBack && x != y then some ⟨a, x, y⟩ else none
  | _, _, _ => none

def borrow : Option (Loan g) → Program
  | none => []
  | some l => put l.x.val .r12 ++ put l.y.val .r13 ++
      get .r12 (ptrPos l.buf) ++ get .r13 (lenPos l.buf)

def restore : Option (Loan g) → Program
  | none => []
  | some l => get .r12 l.x.val ++ get .r13 l.y.val

/-- Exchange the frame cell and its register through RAX. Use ordinary
loads and stores to avoid a locked memory exchange. -/
def trade (x : Slot g) (r : Home) : Program :=
  get .rax x.val ++ put x.val r.reg ++ one (.mov (reg r.reg) (arg .rax))

def acquire : Bank g → Program
  | [] => []
  | (x,r) :: b => acquire b ++ trade x r

def release (scratch : Bool) : Bank g → Program
  | [] => []
  | (x,r) :: b => (if scratch then get r.reg x.val else trade x r) ++ release scratch b

def flushOne (r : Reg64) : Option (Slot g) → Program
  | none => []
  | some x => put x.val r

def flushBase (pin : Pins g) : Program :=
  restore pin.loan ++ (if pin.writeBack then flushOne .r11 pin.first ++ flushOne .r10 pin.second else [])

def flush (pin : Pins g) := release false pin.bank ++ flushBase pin

def finish (pin : Pins g) :=
  if pin.scratch then release true pin.bank ++ restore pin.loan else flush pin

def leave (pin : Pins g) (code : W) := finish pin ++ returnCode code

/-- A buffer can use vacant caller-saved registers or the borrowed pair. -/
def Pins.hasLength (pin : Pins g) (a : Buffer g) : Bool :=
  (pin.first.isNone || pin.loan.isSome) && pin.buffer == some a

def Pins.hasPointer (pin : Pins g) (a : Buffer g) : Bool :=
  (pin.second.isNone || pin.loan.isSome) && pin.buffer == some a

def Pins.base (pin : Pins g) : Reg64 :=
  if pin.second.isSome || pin.buffer.isSome then .rdx else .r10

def Pins.ptrReg (pin : Pins g) : Reg64 := if pin.loan.isSome then .r12 else .r10
def Pins.lenReg (pin : Pins g) : Reg64 := if pin.loan.isSome then .r13 else .r11

def Pins.address (pin : Pins g) (a : Buffer g) : Reg64 :=
  if pin.hasPointer a then pin.ptrReg else pin.base

def Pins.limit (pin : Pins g) (a : Buffer g) : Reg64 :=
  if pin.hasLength a then pin.lenReg else pin.base

def lengthRead (pin : Pins g) (r : Reg64) (a : Buffer g) :=
  if pin.hasLength a then one (.mov (reg r) (arg pin.lenReg)) else get r (lenPos a)

def shift (n : Fin 64) :=
  one (.shr (reg .rax) (.imm8 (.int64 (.ofNat n.val))))

def slotRead (pin : Pins g) (r : Reg64) (x : Slot g) :=
  if pin.first = some x then one (.mov (reg r) (arg .r11))
  else if pin.second = some x then one (.mov (reg r) (arg .r10))
  else match pin.bank.lookup x with
       | some h => one (.mov (reg r) (arg h.reg))
       | none => get r x.val

def commit (pin : Pins g) (x : Slot g) (r : Reg64) :=
  if pin.writeBack && (pin.first == some x || pin.second == some x) then [] else put x.val r

/-- Update both copies when a raw plan names the same slot twice. -/
def assignBase (pin : Pins g) (x : Slot g) (r : Reg64) :=
  commit pin x r ++ (if pin.first = some x then one (.mov (reg .r11) (arg r)) else []) ++
    (if pin.second = some x then one (.mov (reg .r10) (arg r)) else [])

def assign (pin : Pins g) (x : Slot g) (r : Reg64) :=
  match pin.bank.lookup x with
  | some h => one (.mov (reg h.reg) (arg r))
  | none => assignBase pin x r

/-- A leaf on the right can load RCX after the whole left operand. -/
def right (pin : Pins g) : Expr 64 g → Option Program
  | .lit v => some (one (.mov (reg .rcx) (lit v)))
  | .slot x => some (slotRead pin .rcx x)
  | .len a => some (lengthRead pin .rcx a)
  | _ => none

/-- Check the actual left fragment, including any nested operand choices.
Only accumulator instructions can run while RCX holds a live right value. -/
def freeRCX (code : Program) : Bool := code.all fun
  | .instr (.regular .W64 .W64 (.mov (.reg .rax) _))
  | .instr (.regular .W64 .W64 (.add (.reg .rax) _))
  | .instr (.regular .W64 .W64 (.sub (.reg .rax) _))
  | .instr (.regular .W64 .W64 (.and (.reg .rax) _))
  | .instr (.regular .W64 .W64 (.shr (.reg .rax) _)) => true
  | _ => false

def operands (pin : Pins g) (opt : Passes) (d : Nat)
    (b : Expr 64 g) (l r : Program) : Program :=
  match (if opt.direct then right pin b else none) with
  | some load => l ++ load
  | none => if opt.temps && freeRCX l then r ++ one (.mov (reg .rcx) (arg .rax)) ++ l
            else pairCode g d l r

/-- Small nonnegative immediates have an exact signed byte encoding. -/
def immediate (opt : Passes) : Expr 64 g → Option W
  | .lit v => if opt.direct && v.toNat < 128 then some v else none
  | _ => none

/-- Consume a resident operand in place. Legacy single-scalar plans
retain their original instruction sequences. -/
def resident (pin : Pins g) (opt : Passes) : Expr 64 g → Option Reg64
  | .slot x =>
    if opt.direct && (pin.second.isSome || pin.writeBack || opt.foldInputs || !pin.bank.isEmpty) then
      if pin.first = some x then some .r11
      else if pin.second = some x then some .r10 else (pin.bank.lookup x).map Home.reg
    else none
  | .len a => if opt.direct && pin.hasLength a then some pin.lenReg else none
  | _ => none

/-- A borrowed scalar cell can contain a caller's saved register, so use
the frame only for unpinned scalars and immutable lengths. -/
def frameInput (pin : Pins g) : Expr 64 g → Option Nat
  | .slot x => if pin.first = some x ∨ pin.second = some x ∨ (pin.bank.lookup x).isSome then none else some x.val
  | .len a => some (lenPos a)
  | _ => none

def directSource (pin : Pins g) (opt : Passes) (b : Expr 64 g) : Option (Operand .W64) :=
  match immediate opt b with
  | some v => some (lit v)
  | none =>
    match resident pin opt b with
    | some r => some (arg r)
    | none => if opt.foldInputs then (frameInput pin b).map (fun n => .regOrMem (frame n))
              else none

def binary (pin : Pins g) (opt : Passes) (d : Nat)
    (b : Expr 64 g) (l r : Program) (alu : Operand .W64 → Operation .W64) : Program :=
  match directSource pin opt b with
  | some src => l ++ one (alu src)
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
  | .len a => lengthRead pin .rax a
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

/-- Compare a pinned value in place. Evaluating a complex right input
leaves the pin intact even when the expression uses both temporaries. -/
def comparison (pin : Pins g) (opt : Passes) (a b : Expr 64 g) : Program :=
  match (if opt.foldInputs then resident pin opt a else none) with
  | some r =>
    match directSource pin opt b with
    | some src => one (.cmp (reg r) src)
    | none => expr pin opt 0 b ++ one (.cmp (reg r) (arg .rax))
  | none => binary pin opt 0 b (expr pin opt 1 a) (expr pin opt 0 b) (.cmp (reg .rax))

def compareTo (pin : Pins g) (opt : Passes) (a b : Expr 64 g)
    (lt fall : Bool) (y n : String) :=
  comparison pin opt a b ++ chooseBranch lt fall y n

def test (pin : Pins g) (opt : Passes) (fall : Bool) (l y n : String) :
    Test 64 g → Program
  | .eq a b => compareTo pin opt a b false fall y n
  | .lt a b => compareTo pin opt a b true fall y n
  | .neg t => test pin opt false l n y t
  | .both p q => test pin opt opt.fallthrough (l ++ "p") (l ++ "q") n p ++
      mark (l ++ "q") ++ test pin opt fall (l ++ "q") y n q

def check (l : String) (r : Reg64) (b : Operand .W64) (cc : CondCode) (fail : Program) :=
  one (.cmp (reg r) b) ++ one (.jcc cc l) ++ fail ++ mark l

def loadPointer (pin : Pins g) (a : Buffer g) :=
  if pin.hasPointer a then [] else get pin.base (ptrPos a)

def loadLimit (pin : Pins g) (a : Buffer g) :=
  if pin.hasLength a then [] else get pin.base (lenPos a)

def bounds (pin : Pins g) (l : String) (a : Buffer g) :=
  loadLimit pin a ++ check l .rax (arg (pin.limit a)) .c (leave pin (faultId .bounds)) ++
    loadPointer pin a

abbrev Guard (g : Shape) := List (Slot g × Buffer g)

def guardOf (enabled : Bool) : Test 64 g → Guard g
  | .lt (.slot x) (.len a) => if enabled then [(x, a)] else []
  | _ => []

/-- Both conjuncts have succeeded when control reaches the body. -/
def testFacts (enabled propagate : Bool) : Test 64 g → Guard g
  | .both p q => if propagate then
      testFacts enabled propagate p ++ testFacts enabled propagate q else []
  | q => guardOf enabled q

def inherited (propagate : Bool) (facts : Guard g) :=
  if propagate then facts else []

/-- A successful load establishes a bound unless it overwrites its index.
Across other statements keep only facts whose index cannot change. -/
def after (enabled propagate : Bool) (facts : Guard g) : Stmt 64 g → Guard g
  | .op (.load dst a (.slot i)) =>
    if enabled then ((i, a) :: facts).filter (fun t => t.1 != dst) else []
  | .op (.store ..) => facts
  | c => if propagate then facts.filter (fun t => !((writes c).contains t.1)) else []

def guardedBy (fact : Guard g) (a : Buffer g) : Expr 64 g → Bool
  | .slot x => decide ((x, a) ∈ fact)
  | _ => false

def checkedBase (pin : Pins g) (l : String) (a : Buffer g) (skipCheck : Bool) :=
  if skipCheck then loadPointer pin a else bounds pin l a

def loadAt (pin : Pins g) (fact : Guard g) (l : String) (x : Slot g)
    (a : Buffer g) (idx : Expr 64 g) :=
  checkedBase pin l a (guardedBy fact a idx) ++
    one (.mov (reg .rax) (.regOrMem (indexed (pin.address a) .rax))) ++ assign pin x .rax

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
    pair pin opt a b ++ check l .rcx (lit 0) .nz (leave pin (faultId .divideZero)) ++
      one (.mov (reg .rdx) (lit 0)) ++ one (.div (reg .rcx)) ++ assign pin q .rax ++ assign pin r .rdx
  | .ctz x a =>
    expr pin opt 0 a ++ check l .rax (lit 0) .nz (leave pin (faultId .zeroCtz)) ++
      one (.tzcnt .rax (reg .rax)) ++ assign pin x .rax
  | .load x a i =>
    expr pin opt 0 i ++ loadAt pin fact l x a i
  | .store a i e =>
    if g.buffers.get a == .ro then leave pin (faultId .readOnly)
    else pair pin opt i e ++ checkedBase pin l a (guardedBy fact a i) ++
      one (.mov (indexed (pin.address a) .rax) (arg .rcx))
  | .ret k es => fields pin opt 0 es ++ leave pin (doneId g k)

def read (pin : Pins g) (opt : Passes) (l : String) (x : Slot g) (k : String)
    (es : List (Expr 64 g)) :=
  check l .r9 (arg .r8) .c (fields pin opt 0 es ++ leave pin (needId g k)) ++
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

def preloadOne (r : Reg64) (buf : Option (Buffer g)) (pos : Buffer g → Nat) :
    Option (Slot g) → Program
  | some x => get r x.val
  | none => match buf with
    | some a => get r (pos a)
    | none => []

def preloadBase (pin : Pins g) :=
  preloadOne .r11 pin.buffer lenPos pin.first ++ preloadOne .r10 pin.buffer ptrPos pin.second ++
    borrow pin.loan

def preload (pin : Pins g) := preloadBase pin ++ acquire pin.bank

/-- Nothing crosses a back edge when the allocation stays the same. -/
def repin (src dst : Pins g) : Program := if src = dst then [] else flush src ++ preload dst

def region (outer inner : Pins g) (code : Program) :=
  repin outer inner ++ code ++ repin inner outer

structure Policy (g : Shape) where
  loops : String → Passes
  alloc : String → Pins g → Pins g
  guarded : Bool
  propagate : Bool
  select : Bool

/-- A region may change registers but cannot change the exit contract. -/
def Policy.place (policy : Policy g) (label : String) (pin : Pins g) :=
  { policy.alloc label pin with scratch := pin.scratch }

def Plan.policy (plan : Plan) (g : Shape) (root : String) : Policy g where
  loops label := (plan.regions.lookup (label.drop root.length).toString).getD plan.loops
  alloc label pin :=
    match plan.allocations.lookup (label.drop root.length).toString with
    | none => pin
    | some xs => { pin with first := slotHint g xs[0]?, second := slotHint g xs[1]?, extra := xs.drop 2 }
  guarded := plan.guarded || plan.propagate
  propagate := plan.propagate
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
        region pin pb (stmt pb opt policy (after policy.guarded policy.propagate fact a) (l ++ "b") b))
  | .branch p a b =>
    let pa := policy.place (l ++ "a") pin
    let pb := policy.place (l ++ "b") pin
    (selectCode policy.select pin p a b).getD (
      test pin opt opt.fallthrough (l ++ "t") (l ++ "yes") (l ++ "no") p ++ mark (l ++ "yes") ++
      region pin pa (stmt pa opt policy
        (testFacts policy.guarded policy.propagate p ++ inherited policy.propagate fact) (l ++ "a") a) ++
      joinJump opt a (l ++ "end") ++ mark (l ++ "no") ++
      region pin pb (stmt pb opt policy (inherited policy.propagate fact) (l ++ "b") b) ++ mark (l ++ "end"))
  | .loop p a =>
    let localOpt := policy.loops l
    let pa := policy.place (l ++ "a") pin
    mark (l ++ "head") ++
      test pin localOpt localOpt.fallthrough (l ++ "t") (l ++ "yes") (l ++ "end") p ++
      mark (l ++ "yes") ++
      region pin pa (stmt pa localOpt policy (testFacts policy.guarded policy.propagate p) (l ++ "a") a) ++
      jump (l ++ "head") ++ mark (l ++ "end")

def enter (pin : Pins g) :=
  one (.mov (reg .r8) (arg .rdx)) ++ one (.mov (reg .r9) (lit 0)) ++ preload pin

/-- Checked entries cannot fall off the end. Only the original control-flow
lowering keeps a defensive status-zero exit. -/
def compileWith (plan : Plan) (name : String) (e : Entry 64 g) (scratch : Bool := false) : Program :=
  let pin := { plan.allocate g with scratch }
  let root := ".L" ++ name ++ "_"
  mark name ++ enter pin ++
    stmt pin plan.outer (plan.policy g root) [] root e.body ++
    (if plan.outer.fallthrough then [] else leave pin 0)

/-- The standard lowering. Use `Plan.baseline` to reproduce the spill-every-pair emitter. -/
abbrev compile (name : String) (e : Entry 64 g) := compileWith .fast name e

end Kuno.Compiler
