import Kuno.Lang.Run
import Kraken.X64.Syntax

/-!
# Kuno to Kraken x86-64

The caller supplies a writable word frame, a tape pointer and a word count.
R8 retains the count, R9 is the cursor. Expressions produce RAX. Binary
operations keep the right operand in a spill cell until the left is ready,
then reload it into RCX. RDX is available for the high word or remainder.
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

def shift (n : Fin 64) :=
  one (.shr (reg .rax) (.imm8 (.int64 (.ofNat n.val))))

def expr (d : Nat) : Expr 64 g → Program
  | .lit v => imm v
  | .slot x => get .rax x.val
  | .len a => get .rax (lenPos a)
  | .add a b => pairCode g d (expr (d+1) a) (expr d b) ++ one (.add (reg .rax) (arg .rcx))
  | .sub a b => pairCode g d (expr (d+1) a) (expr d b) ++ one (.sub (reg .rax) (arg .rcx))
  | .mask a b => pairCode g d (expr (d+1) a) (expr d b) ++ one (.and (reg .rax) (arg .rcx))
  | .shr a n => expr d a ++ shift n

def pair (a b : Expr 64 g) := pairCode g 0 (expr 1 a) (expr 0 b)

def fields (i : Nat) : List (Expr 64 g) → Program
  | [] => []
  | e :: es => expr 0 e ++ put (outPos g i) .rax ++ fields (i+1) es

def compareTo (a b : Expr 64 g) (cc : CondCode) (y n : String) :=
  pair a b ++ one (.cmp (reg .rax) (arg .rcx)) ++ one (.jcc cc y) ++ jump n

def test (l y n : String) : Test 64 g → Program
  | .eq a b => compareTo a b .z y n
  | .lt a b => compareTo a b .c y n
  | .neg t => test l n y t
  | .both p q => test (l ++ "p") (l ++ "q") n p ++ mark (l ++ "q") ++ test (l ++ "q") y n q

def check (l : String) (r : Reg64) (b : Operand .W64) (cc : CondCode) (fail : Program) :=
  one (.cmp (reg r) b) ++ one (.jcc cc l) ++ fail ++ mark l

def bounds (l : String) (a : Buffer g) :=
  get .r10 (lenPos a) ++ check l .rax (arg .r10) .c (leave (faultId .bounds)) ++
    get .r10 (ptrPos a)

def op (l : String) : Op 64 g → Program
  | .skip => []
  | .set x e => expr 0 e ++ put x.val .rax
  | .mulWide hi lo a b =>
    pair a b ++ one (.mul (reg .rcx)) ++ put hi.val .rdx ++ put lo.val .rax
  | .divRem q r a b =>
    pair a b ++ check l .rcx (lit 0) .nz (leave (faultId .divideZero)) ++
      one (.mov (reg .rdx) (lit 0)) ++ one (.div (reg .rcx)) ++ put q.val .rax ++ put r.val .rdx
  | .ctz x a =>
    expr 0 a ++ check l .rax (lit 0) .nz (leave (faultId .zeroCtz)) ++
      one (.tzcnt .rax (reg .rax)) ++ put x.val .rax
  | .load x a i =>
    expr 0 i ++ bounds l a ++ one (.mov (reg .rax) (.regOrMem (indexed .r10 .rax))) ++
      put x.val .rax
  | .store a i e =>
    if g.buffers.get a == .ro then leave (faultId .readOnly)
    else pair i e ++ bounds l a ++ one (.mov (indexed .r10 .rax) (arg .rcx))
  | .ret k es => fields 0 es ++ leave (doneId g k)

def read (l : String) (x : Slot g) (k : String) (es : List (Expr 64 g)) :=
  check l .r9 (arg .r8) .c (fields 0 es ++ leave (needId g k)) ++
    one (.mov (reg .rax) (.regOrMem (indexed .rsi .r9))) ++
    one (.inc (reg .r9)) ++ put x.val .rax

/-- Labels use the path through the syntax tree. A branch has one join
and a loop has a single back edge, irrespective of how often it runs. -/
def stmt (l : String) : Stmt 64 g → Program
  | .op a => op (l ++ "ok") a
  | .read x k es => read (l ++ "ok") x k es
  | .seq a b => stmt (l ++ "a") a ++ stmt (l ++ "b") b
  | .branch p a b =>
    test (l ++ "t") (l ++ "yes") (l ++ "no") p ++ mark (l ++ "yes") ++
      stmt (l ++ "a") a ++ jump (l ++ "end") ++ mark (l ++ "no") ++
      stmt (l ++ "b") b ++ mark (l ++ "end")
  | .loop p a =>
    mark (l ++ "head") ++ test (l ++ "t") (l ++ "yes") (l ++ "end") p ++
      mark (l ++ "yes") ++ stmt (l ++ "a") a ++ jump (l ++ "head") ++ mark (l ++ "end")

def enter := one (.mov (reg .r8) (arg .rdx)) ++ one (.mov (reg .r9) (lit 0))

/-- The extra status-zero exit makes fall-through explicit, even for an
unchecked statement passed directly to `stmt`. -/
def compile (name : String) (e : Entry 64 g) : Program :=
  mark name ++ enter ++ stmt (".L" ++ name ++ "_") e.body ++ leave 0

end Kuno.Compiler
