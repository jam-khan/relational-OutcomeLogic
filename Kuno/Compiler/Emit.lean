import Kuno.Compiler.Bounds
import Kraken.X64.Syntax

/-! # Generating Kraken x86-64 programs -/

/-!
## Frame layout and register choices

The caller supplies a writable word frame, a tape pointer and a word count.
R8 retains the count, R9 is the cursor. Expressions produce RAX. Binary
operations load simple right operands directly into RCX by default.
An optional pass also keeps complex operands there across accumulator-only
expressions. RDX holds a high word or remainder. A plan may
pin scalar slots or a buffer descriptor in R11 and R10. Optional write-back
keeps pinned scalars in registers until a change of allocation or an exit.
With two such scalars their frame cells can save R12 and R13 for a buffer
base and length or two bases. These registers can be allocated on entry to
a nested region and restored before rejoining the enclosing control flow.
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
  stride : Bool := false
  dest : Bool := false
  inplace : Bool := false
  flow : Bool := false
  reuse : Bool := false
  pressure : Bool := false
  pipeline : Bool := false
  safe : Bool := false
  draw : Bool := false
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
  peer : Option Nat := none
  limit : Option Nat := none
  delayed : Option String := none
  analysis : Analysis := .plain
  ranges : Bool := false
  propagate : Bool := false
  deriving Repr, DecidableEq

def Plan.baseline : Plan :=
  let slow : Passes := { direct := false, fallthrough := false }
  { outer := slow, loops := slow }
def Plan.fast : Plan := {}

/-- Ignore a schedule hint when the named slot lies outside this frame. -/
def slotHint (g : Shape) (index : Option Nat) : Option (Slot g) := do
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
  peer : Option (Buffer g) := none
  bound : Option (Buffer g) := none
  extra : List Nat := []
  scratch : Bool := false
  deriving DecidableEq

def Plan.allocate (plan : Plan) (g : Shape) : Pins g :=
  let buf := fun (n : Option Nat) => n.bind fun i =>
    if h : i < g.buffers.length then some (⟨i, h⟩ : Buffer g) else none
  ⟨plan.pinned g, slotHint g plan.second, plan.writeBack, buf plan.buffer, buf plan.peer,
    buf plan.limit, plan.extra, false⟩

/-- Temporarily return RDX to the instruction selector. -/
def Pins.loose (pin : Pins g) : Pins g := { pin with bound := none }

def reload (pin : Pins g) : Program :=
  match pin.bound with
  | none => []
  | some a => get .rdx (lenPos a)

/-- Delay the entire allocation until the selected region is reached. -/
def Plan.entryPins (plan : Plan) (g : Shape) : Pins g :=
  if plan.delayed.isSome then Plan.fast.allocate g else plan.allocate g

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
  peer : Option (Buffer g)

/-- R13 can hold a second base address instead of the primary length. -/
def Loan.pos (l : Loan g) := match l.peer with
  | none => lenPos l.buf
  | some a => ptrPos a

def Pins.loan (pin : Pins g) : Option (Loan g) :=
  match pin.buffer, pin.first, pin.second with
  | some a, some x, some y =>
    if pin.writeBack && x != y then some ⟨a, x, y, pin.peer⟩ else none
  | _, _, _ => none

def borrow : Option (Loan g) → Program
  | none => []
  | some l => put l.x.val .r12 ++ put l.y.val .r13 ++
      get .r12 (ptrPos l.buf) ++ get .r13 l.pos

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
  match pin.loan with
  | some l => l.peer.isNone && l.buf == a
  | none => pin.first.isNone && pin.buffer == some a

def Pins.hasPointer (pin : Pins g) (a : Buffer g) : Bool :=
  match pin.loan with
  | some l => l.buf == a || l.peer == some a
  | none => pin.second.isNone && pin.buffer == some a

def Pins.base (pin : Pins g) : Reg64 :=
  if pin.second.isSome || pin.buffer.isSome then .rdx else .r10

def Pins.ptrReg (pin : Pins g) (a : Buffer g) : Reg64 :=
  match pin.loan with
  | some l => if l.buf = a then .r12 else .r13
  | none => .r10

def Pins.lenReg (pin : Pins g) : Reg64 := if pin.loan.isSome then .r13 else .r11

def Pins.address (pin : Pins g) (a : Buffer g) : Reg64 :=
  if pin.hasPointer a then pin.ptrReg a else pin.base

def Pins.limit (pin : Pins g) (a : Buffer g) : Reg64 :=
  if pin.hasLength a then pin.lenReg else pin.base

/-! ## Expressions and tests -/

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
  | .len a => if opt.direct && pin.bound == some a then some .rdx
              else if opt.direct && pin.hasLength a then some pin.lenReg else none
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

/-- Prefer a single-source instruction on either side of a commutative
operation. Otherwise compute the RCX-using subtree first if the other
subtree can run with RCX occupied. -/
def leftSource (pin : Pins g) (opt : Passes) (legacy : Bool) (a b : Expr 64 g) :=
  if opt.pressure then
    if (directSource pin opt b).isNone then directSource pin opt a else none
  else if legacy then (resident pin opt a).map arg else none

def commutative (pin : Pins g) (opt : Passes) (d : Nat) (legacy : Bool)
    (a b : Expr 64 g) (l r : Program) (alu : Operand .W64 → Operation .W64) :=
  match leftSource pin opt legacy a b with
  | some src => r ++ one (alu src)
  | none =>
    if opt.pressure && (directSource pin opt b).isNone && !freeRCX l && freeRCX r then
      l ++ one (.mov (reg .rcx) (arg .rax)) ++ r ++ one (alu (arg .rcx))
    else binary pin opt d b l r alu

def expr (pin : Pins g) (opt : Passes) (d : Nat) : Expr 64 g → Program
  | .lit v => imm v
  | .slot x => slotRead pin .rax x
  | .len a => lengthRead pin .rax a
  | .add a b => commutative pin opt d opt.reorder a b (expr pin opt (d+1) a)
      (expr pin opt d b) (.add (reg .rax))
  | .sub a b => binary pin opt d b (expr pin opt (d+1) a) (expr pin opt d b)
      (.sub (reg .rax))
  | .mask a b => commutative pin opt d false a b (expr pin opt (d+1) a) (expr pin opt d b)
      (.and (reg .rax))
  | .shr a n => expr pin opt d a ++ shift n

/-- Issue both independent reads before the two adds. Neither offset
depends on the other result, and no value needs to move from RAX to RCX. -/
def parallelPair (pin : Pins g) : Expr 64 g → Expr 64 g → Option Program
  | .add (.slot x) (.lit u), .add (.slot y) (.lit v) =>
    if u.toNat < 128 && v.toNat < 128 then
      some (slotRead pin .rax x ++ slotRead pin .rcx y ++
        one (.add (reg .rax) (lit u)) ++ one (.add (reg .rcx) (lit v)))
    else none
  | _, _ => none

def pair (pin : Pins g) (opt : Passes) (a b : Expr 64 g) :=
  (if opt.pipeline then parallelPair pin a b else none).getD
    (operands pin opt 0 b (expr pin opt 1 a) (expr pin opt 0 b))

/-- MUL reads a resident operand directly. Either factor can occupy RAX. -/
def product (pin : Pins g) (opt : Passes) (a b : Expr 64 g) :=
  match (if opt.pressure then resident pin opt b else none) with
  | some r => expr pin opt 1 a ++ one (.mul (reg r))
  | none =>
    match (if opt.pressure then resident pin opt a else none) with
    | some r => expr pin opt 0 b ++ one (.mul (reg r))
    | none => pair pin opt a b ++ one (.mul (reg .rcx))

/-- Consume the low half already in RAX. The next factor must be
available without using the accumulator. -/
def multiplier (pin : Pins g) (opt : Passes) (b : Expr 64 g) : Option Program :=
  match resident pin opt b with
  | some r => some (one (.mul (reg r)))
  | none =>
    match b with
    | .add (.slot y) (.lit v) =>
      if v.toNat < 128 then some (slotRead pin .rcx y ++
        one (.add (reg .rcx) (lit v)) ++ one (.mul (reg .rcx))) else none
    | _ => (right pin b).map fun load => load ++ one (.mul (reg .rcx))

def output (pin : Pins g) (opt : Passes) (i : Nat) (a : Expr 64 g) : Program :=
  match (if opt.dest then resident pin opt a else none) with
  | some r => put (outPos g i) r
  | none => expr pin opt 0 a ++ put (outPos g i) .rax

def fields (pin : Pins g) (opt : Passes) (i : Nat) : List (Expr 64 g) → Program
  | [] => []
  | e :: es => output pin opt i e ++ fields pin opt (i+1) es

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

/-!
## Memory operations, draws and retries

Checked memory operations, state updates, word reads and fused retry kernels.
-/

def check (l : String) (r : Reg64) (b : Operand .W64) (cc : CondCode) (fail : Program) :=
  one (.cmp (reg r) b) ++ one (.jcc cc l) ++ fail ++ mark l

def loadPointer (pin : Pins g) (a : Buffer g) :=
  if pin.hasPointer a then [] else get pin.base (ptrPos a)

def loadLimit (pin : Pins g) (a : Buffer g) :=
  if pin.hasLength a then [] else get pin.base (lenPos a)

def bounds (pin : Pins g) (l : String) (a : Buffer g) :=
  loadLimit pin a ++ check l .rax (arg (pin.limit a)) .c (leave pin (faultId .bounds)) ++
    loadPointer pin a

def checkedBase (pin : Pins g) (l : String) (a : Buffer g) (skipCheck : Bool) :=
  if skipCheck then loadPointer pin a else bounds pin l a

/-- An in-place update must reach every live copy of the slot. -/
def counterReg (pin : Pins g) (x : Slot g) : Option Reg64 :=
  if pin.first = some x then
    if pin.writeBack && pin.second != some x then some .r11 else none
  else if pin.second = some x then
    if pin.writeBack then some .r10 else none
  else (pin.bank.lookup x).map Home.reg

/-- Use a single writable destination. A checked load must complete before
overwriting the old slot, even when that slot is also the index. -/
def destination (pin : Pins g) (opt : Passes) (x : Slot g) : Option Reg64 :=
  if opt.dest then counterReg pin x else none

def fetchTo (pin : Pins g) (opt : Passes) (x : Slot g) (base idx : Reg64) : Program :=
  match destination pin opt x with
  | some dst => one (.mov (reg dst) (.regOrMem (indexed base idx)))
  | none => one (.mov (reg .rax) (.regOrMem (indexed base idx))) ++ assign pin x .rax

def loadAt (pin : Pins g) (opt : Passes) (fact : Guard g) (l : String) (x : Slot g)
    (a : Buffer g) (idx : Expr 64 g) :=
  checkedBase pin l a (guardedBy fact a idx) ++
    fetchTo pin opt x (pin.address a) .rax

/-- A grouped index computation and load need no intervening frame reload.
Retain the index write, which is observable even if the load faults. -/
def indexedLoad (pin : Pins g) (opt : Passes) (fact : Guard g) (l : String) :
    Stmt 64 g → Stmt 64 g → Option Program
  | .op (.set x value), .op (.load y a (.slot i)) =>
    if opt.reorder && pin.bound.isNone && x == i then
      some (expr pin opt 0 value ++ assign pin x .rax ++ loadAt pin opt fact l y a (.slot i))
    else none
  | _, _ => none

def advance (pin : Pins g) (opt : Passes) (x : Slot g) : Expr 64 g → Option Program
  | .add (.slot y) (.lit k) =>
    if opt.stride && x == y && k.toNat < 128 then
      (counterReg pin x).map fun r => one (.add (reg r) (lit k))
    else none
  | _ => none

/-- Address the array directly with a proved in-bounds induction variable.
The index and optional store value must survive the base-pointer load. -/
def directIndex (pin : Pins g) (opt : Passes) (fact : Guard g) (a : Buffer g)
    (idx : Expr 64 g) : Option Reg64 :=
  if opt.stride && guardedBy fact a idx then resident pin opt idx else none

/-- A destructive instruction reads its right input before updating its
destination. A complex right expression may use RAX while the left stays live. -/
def destructive (pin : Pins g) (opt : Passes) (x y : Slot g) (b : Expr 64 g)
    (alu : RegOrMem .W64 → Operand .W64 → Operation .W64) : Option Program :=
  if opt.inplace && x == y then
    (counterReg pin x).map fun r =>
      match directSource pin opt b with
      | some src => one (alu (reg r) src)
      | none => expr pin opt 0 b ++ one (alu (reg r) (arg .rax))
  else none

def update (pin : Pins g) (opt : Passes) (x : Slot g) : Expr 64 g → Option Program
  | .add (.slot y) b => destructive pin opt x y b .add
  | .sub (.slot y) b => destructive pin opt x y b .sub
  | .mask (.slot y) b => destructive pin opt x y b .and
  | _ => none

def setCode (pin : Pins g) (opt : Passes) (x : Slot g) (a : Expr 64 g) : Program :=
  if a = .slot x then [] else
  match destination pin opt x, directSource pin opt a with
  | some dst, some src => one (.mov (reg dst) src)
  | _, _ => (update pin opt x a).getD
      ((advance pin opt x a).getD (expr pin opt 0 a ++ assign pin x .rax))

/-- Forward the first low half straight into the next product. The old
low slot is overwritten before any other observation of that slot. -/
def productChain (pin : Pins g) (opt : Passes) : Stmt 64 g → Stmt 64 g → Option Program
  | .op (.mulWide hi lo a b), .op (.mulWide y z (.slot x) c) =>
    if opt.pipeline = true ∧ pin.bound = none ∧ x = lo ∧ z = lo ∧ lo ∉ inputs c then
      (multiplier pin opt c).map fun second => product pin opt a b ++
        assign pin hi .rdx ++ second ++ assign pin y .rdx ++ assign pin lo .rax
    else none
  | _, _ => none

def divisionCheck (pin : Pins g) (opt : Passes) (fact : Guard g) (l : String)
    (b : Expr 64 g) :=
  if opt.safe && positive fact b then []
  else check l .rcx (lit 0) .nz (leave pin (faultId .divideZero))

def coreOp (pin : Pins g) (opt : Passes) (fact : Guard g) (l : String) : Op 64 g → Program
  | .skip => []
  | .set x e => setCode pin opt x e
  | .mulWide hi lo a b =>
    product pin opt a b ++ assign pin hi .rdx ++ assign pin lo .rax
  | .divRem q r a b =>
    pair pin opt a b ++ divisionCheck pin opt fact l b ++
      one (.mov (reg .rdx) (lit 0)) ++ one (.div (reg .rcx)) ++ assign pin q .rax ++ assign pin r .rdx
  | .ctz x a =>
    expr pin opt 0 a ++ check l .rax (lit 0) .nz (leave pin (faultId .zeroCtz)) ++
      one (.tzcnt .rax (reg .rax)) ++ assign pin x .rax
  | .load x a i =>
    match directIndex pin opt fact a i with
    | some r => loadPointer pin a ++
        fetchTo pin opt x (pin.address a) r
    | none => expr pin opt 0 i ++ loadAt pin opt fact l x a i
  | .store a i e =>
    if g.buffers.get a == .ro then leave pin (faultId .readOnly)
    else match directIndex pin opt fact a i, resident pin opt e with
      | some r, some v => loadPointer pin a ++ one (.mov (indexed (pin.address a) r) (arg v))
      | _, _ => pair pin opt i e ++ checkedBase pin l a (guardedBy fact a i) ++
          one (.mov (indexed (pin.address a) .rax) (arg .rcx))
  | .ret k es => fields pin opt 0 es ++ leave pin (doneId g k)

/-- Wide arithmetic and the generic checked memory paths use RDX.
Only a proven direct access with its base already pinned can keep the limit. -/
def keepsLimit (pin : Pins g) (opt : Passes) (fact : Guard g) : Op 64 g → Bool
  | .mulWide .. | .divRem .. => false
  | .load _ a i => pin.hasPointer a && (directIndex pin opt fact a i).isSome
  | .store a i v => pin.hasPointer a && (directIndex pin opt fact a i).isSome &&
      (resident pin opt v).isSome
  | _ => true

def op (pin : Pins g) (opt : Passes) (fact : Guard g) (l : String) (a : Op 64 g) : Program :=
  if pin.bound.isSome && !keepsLimit pin opt fact a then
    coreOp pin.loose opt fact l a ++ reload pin
  else coreOp pin opt fact l a

def read (pin : Pins g) (opt : Passes) (l : String) (x : Slot g) (k : String)
    (es : List (Expr 64 g)) :=
  check l .r9 (arg .r8) .c (fields pin opt 0 es ++ leave pin (needId g k)) ++
    (if opt.dest then fetchTo pin opt x .rsi .r9 ++ one (.inc (reg .r9))
     else one (.mov (reg .rax) (.regOrMem (indexed .rsi .r9))) ++
       one (.inc (reg .r9)) ++ assign pin x .rax)

/-- A tape word whose only use before being overwritten is the wide product. -/
structure Attempt (g : Shape) where
  x : Slot g
  lo : Slot g
  tag : String
  payloads : List (Expr 64 g)
  factor : Expr 64 g
  deriving DecidableEq

def Attempt.body (d : Attempt g) : Stmt 64 g :=
  .seq (.read d.x d.tag d.payloads) (.op (.mulWide d.x d.lo (.slot d.x) d.factor))

def attempt? : Stmt 64 g → Option (Attempt g)
  | .seq (.read x tag es) (.op (.mulWide hi lo (.slot y) b)) =>
    if hi = x ∧ y = x then some ⟨x, lo, tag, es, b⟩ else none
  | _ => none

def Attempt.emit (d : Attempt g) (pin : Pins g) (opt : Passes) (l : String) : Option Program :=
  if opt.draw = true ∧ pin.bound = none ∧ d.x ∉ inputs d.factor then
    (multiplier pin opt d.factor).map fun mul =>
      check (l ++ "ok") .r9 (arg .r8) .c (fields pin opt 0 d.payloads ++ leave pin (needId g d.tag)) ++
        (one (.mov (reg .rax) (.regOrMem (indexed .rsi .r9))) ++ one (.inc (reg .r9)) ++
          mul ++ assign pin d.x .rdx ++ assign pin d.lo .rax)
  else none

def drawCode (pin : Pins g) (opt : Passes) (l : String) (a b : Stmt 64 g) : Option Program :=
  (attempt? (.seq a b)).bind fun d => d.emit pin opt l

/-- Share the first and subsequent draws, keeping the low product in RAX
for the rejection test. The checkpoint and both operands must match. -/
def retryCode (pin : Pins g) (opt : Passes) (l : String) : Stmt 64 g → Stmt 64 g → Option Program
  | a, .loop (.lt (.slot low) t) b => do
    let d ← attempt? a
    if attempt? b = some d ∧ low = d.lo then
      let src ← directSource pin {opt with direct := true, foldInputs := true} t
      let pull ← d.emit pin opt l
      some (mark (l ++ "retry") ++ pull ++ one (.cmp (reg .rax) src) ++ one (.jcc .c (l ++ "retry")))
    else none
  | _, _ => none

/-! ## Control flow and entry points -/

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

def preload (pin : Pins g) := preloadBase pin.loose ++ acquire pin.bank ++ reload pin

/-- Nothing crosses a back edge when the allocation stays the same. -/
def repin (src dst : Pins g) : Program := if src = dst then [] else flush src ++ preload dst

def region (outer inner : Pins g) (code : Program) :=
  repin outer inner ++ code ++ repin inner outer

structure Policy (g : Shape) where
  loops : String → Passes
  alloc : String → Pins g → Pins g
  analysis : Analysis
  ranges : Bool
  guarded : Bool
  propagate : Bool
  select : Bool

/-- A region may change registers but cannot change the exit contract. -/
def Policy.place (policy : Policy g) (label : String) (pin : Pins g) :=
  { policy.alloc label pin with scratch := pin.scratch }

def Plan.policy (plan : Plan) (g : Shape) (root : String) : Policy g where
  loops label := (plan.regions.lookup (label.drop root.length).toString).getD plan.loops
  alloc label pin :=
    let path := (label.drop root.length).toString
    let pin := if plan.delayed == some path then plan.allocate g else pin
    match plan.allocations.lookup path with
    | none => pin
    | some xs => { pin with first := slotHint g xs[0]?, second := slotHint g xs[1]?, extra := xs.drop 2 }
  analysis := plan.analysis
  ranges := plan.ranges || plan.analysis != .plain
  guarded := plan.guarded || plan.propagate || plan.ranges || plan.analysis != .plain
  propagate := plan.propagate || plan.ranges || plan.analysis != .plain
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

/-- A register-only pair of conditional updates. The addition must precede
the comparison so both moves consume the same flags. -/
def directUpdates (pin : Pins g) (opt : Passes) (a b x u y v : Slot g) (k : W) : Option Program :=
  if opt.dest then
    match resident pin opt (.slot a), resident pin opt (.slot b), counterReg pin x,
        resident pin opt (.slot u), counterReg pin y with
    | some ra, some rb, some rx, some ru, some ry =>
      some (slotRead pin .rax v ++ one (.add (reg .rax) (lit k)) ++
        one (.cmp (reg ra) (arg rb)) ++ one (.cmovcc .c (.low rx _) (reg ru)) ++
        one (.cmovcc .nc (.low ry _) (reg .rax)))
    | _, _, _, _, _ => none
  else none

def selectCode (opt : Passes) (enabled : Bool) (pin : Pins g) :
    Test 64 g → Stmt 64 g → Stmt 64 g → Option Program
  | .lt (.slot a) (.slot b), .op (.set x (.slot u)), .op (.set y (.add (.slot v) (.lit k))) =>
    if enabled && pin.bound.isNone && k.toNat < 128 then
      some ((directUpdates pin opt a b x u y v k).getD (selectUpdates pin a b x u y v k))
    else none
  | _, _, _ => none

/-- Compute two adjacent, identical right-hand sides once. The first
assignment must leave all inputs of the second calculation unchanged. -/
def commonCode (pin : Pins g) (opt : Passes) : Stmt 64 g → Stmt 64 g → Option Program
  | .op (.set x a), .op (.set y b) =>
    if opt.reuse = true ∧ a = b ∧ x ∉ inputs a then
      some (expr pin opt 0 a ++ assign pin x .rax ++ assign pin y .rax)
    else none
  | _, _ => none

/-- Reuse a pure threshold along the fall-through from the comparison
to the subtraction. No statement can write one of its inputs in between. -/
def reuseCode (pin : Pins g) (opt : Passes) (l : String) :
    Test 64 g → Stmt 64 g → Stmt 64 g → Option Program
  | .lt (.slot x) b, .op (.ret tag es), .op (.set y (.sub (.slot z) c)) =>
    if opt.reuse = true ∧ x = y ∧ x = z ∧ b = c then
      (counterReg pin x).map fun r =>
        expr pin opt 0 b ++ one (.cmp (reg r) (arg .rax)) ++ one (.jcc .nc (l ++ "no")) ++
        op pin opt [] (l ++ "ok") (.ret tag es) ++ mark (l ++ "no") ++ one (.sub (reg r) (arg .rax))
    else none
  | _, _, _ => none

/-- Lower a simple condition with the true arm adjacent, including negated
tests. A repeated guard can disappear when its proof is still available. -/
def known (facts : Guard g) : Test 64 g → Bool
  | .lt (.slot x) (.slot y) => decide (.below x y ∈ facts)
  | .lt (.slot x) (.len a) => decide (.index x a ∈ facts)
  | .neg (.lt (.len b) (.len a)) => decide (.covers a b ∈ facts)
  | _ => false

def fallTest (pin : Pins g) (opt : Passes) (n : String) : Test 64 g → Option Program
  | .lt a b => some (comparison pin opt a b ++ one (.jcc .nc n))
  | .eq a b => some (comparison pin opt a b ++ one (.jcc .nz n))
  | .neg (.lt a b) => some (comparison pin opt a b ++ one (.jcc .c n))
  | .neg (.eq a b) => some (comparison pin opt a b ++ one (.jcc .z n))
  | _ => none

def noOverflow (fact : Guard g) : Test 64 g → Bool
  | .eq (.slot hi) (.lit k) => k == 0 && fact.contains (.zero hi)
  | _ => false

def decision (pin : Pins g) (opt : Passes) (fact : Guard g) (l n : String) (q : Test 64 g) :=
  let normal := test pin opt opt.fallthrough (l ++ "t") (l ++ "yes") n q ++ mark (l ++ "yes")
  if opt.safe && noOverflow fact q then [] else
  if opt.flow then
    if known fact q then [] else (fallTest pin opt n q).getD normal
  else normal

def branchTail (opt : Passes) (a : Stmt 64 g) (l : String) (other : Program) :=
  if opt.flow && other.isEmpty then mark (l ++ "no")
  else joinJump opt a (l ++ "end") ++ mark (l ++ "no") ++ other ++ mark (l ++ "end")

/-- Labels use the path through the syntax tree. A branch has one join
and a loop has a single back edge, irrespective of how often it runs. -/
def stmt (pin : Pins g) (opt : Passes) (policy : Policy g) (fact : Guard g) (l : String) :
    Stmt 64 g → Program
  | .op a => op pin opt fact (l ++ "ok") a
  | .read x k es => read pin opt (l ++ "ok") x k es
  | .seq a b =>
    let pa := policy.place (l ++ "a") pin
    let pb := policy.place (l ++ "b") pin
    let afterA := nextFacts policy.analysis policy.ranges policy.guarded policy.propagate fact a
    (retryCode pin opt l a b).getD ((drawCode pin opt l a b).getD (
    (productChain pin opt a b).getD ((commonCode pin opt a b).getD ((indexedLoad pin opt afterA (l ++ "ok") a b).getD (
      region pin pa (stmt pa opt policy fact (l ++ "a") a) ++
        region pin pb (stmt pb opt policy afterA (l ++ "b") b))))))
  | .branch p a b =>
    let pa := policy.place (l ++ "a") pin
    let pb := policy.place (l ++ "b") pin
    (reuseCode pin opt l p a b).getD ((selectCode opt policy.select pin p a b).getD (
      decision pin opt fact l (l ++ "no") p ++
      region pin pa (stmt pa opt policy
        (branchFacts policy.analysis policy.guarded policy.propagate p ++ inherited policy.propagate fact) (l ++ "a") a) ++
      branchTail opt a l (region pin pb
        (stmt pb opt policy (inherited policy.propagate fact) (l ++ "b") b))))
  | .loop p a =>
    let localOpt := policy.loops l
    let pa := policy.place (l ++ "a") pin
    mark (l ++ "head") ++
      decision pin localOpt [] l (l ++ "end") p ++
      region pin pa (stmt pa localOpt policy (bodyFacts policy.analysis policy.ranges policy.guarded policy.propagate p a fact) (l ++ "a") a) ++
      jump (l ++ "head") ++ mark (l ++ "end")

def enter (pin : Pins g) :=
  one (.mov (reg .r8) (arg .rdx)) ++ one (.mov (reg .r9) (lit 0)) ++ preload pin

/-- Checked entries cannot fall off the end. Only the original control-flow
lowering keeps a defensive status-zero exit. -/
def compileWith (plan : Plan) (name : String) (e : Entry 64 g) (scratch : Bool := false) : Program :=
  let pin := { plan.entryPins g with scratch }
  let root := ".L" ++ name ++ "_"
  mark name ++ enter pin ++
    stmt pin plan.outer (plan.policy g root) [] root e.body ++
    (if plan.outer.fallthrough then [] else leave pin 0)

/-- The standard lowering. Use `Plan.baseline` to reproduce the spill-every-pair emitter. -/
abbrev compile (name : String) (e : Entry 64 g) := compileWith .fast name e

end Kuno.Compiler
