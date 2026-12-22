import Kuno.Sampling.Notation
import Kuno.Samplers.Programs

/-! Sampling syntax, frame checks and exact interoperability with word programs. -/

open Kuno.Lang Kuno.Sampling
open scoped Kuno.Lang.Slots

private def pairSig : Shape := { slots := 2, args := 0, results := [("Pair", 2)] }

-- This program needs no scratch slots. At four bits both bounds fit separately
-- even though their product does not.
private def pair : Program 4 pairSig where
  body := .block [
    .uniform i%0 (bound 6),
    .uniform i%1 (bound 10),
    .done "Pair" [v%0, v%1]]
  checked := rfl

#guard pair.toEntry?.isNone

-- A finite interface can record a previously accepted value on exhaustion.
private def separateSig : Shape := { Programs.separateSig with slots := 4 }

private def separate (w : Nat) [NeZero w] : Program w separateSig where
  body := .block [
    .uniform i%2 v%0 (.need "First" []),
    .uniform i%3 v%1 (.need "Second" [v%2]),
    .done "Pair" [v%2, v%3]]
  checked := by
    have hw : w > 0 := Nat.pos_of_ne_zero (NeZero.ne _)
    simp only [Cmd.valid, hw, decide_true]
    rfl

example (w : Nat) [NeZero w] : (separate w).toEntry? = none := rfl

private def sig : Shape :=
  { slots := 3, args := 1, buffers := [.ro], results := [("Sample", 1), ("Invalid", 0)]
    requests := [("Save", 1)] }

-- A branch can leave early. Only the continuing branch initializes slot 2.
private def guarded : Program 4 sig where
  body := .block [
    .word i%1 (.need "Save" [v%0]),
    .branch (.lt v%1 v%0)
      (.uniform i%2 (.sub v%0 v%1) (.need "Save" [v%1]))
      (.done "Invalid" []),
    .done "Sample" [v%2]]
  checked := rfl

#guard guarded.toEntry?.isNone

-- A changing bound and a committed prefix use ordinary mutable buffer operations.
private def prefixSig : Shape := { Programs.shuffleSig with slots := 4 }

private def shuffle : Program 64 prefixSig where
  body := .seq (.loop (.lt (.lit 1) v%0) (.block [
    .uniform i%1 v%0 (.need "Prefix" [v%0]),
    .op (.set i%0 (.sub v%0 (.lit 1))),
    .op (.load i%2 i%0 v%0),
    .op (.load i%3 i%0 v%1),
    .op (.store i%0 v%0 v%3),
    .op (.store i%0 v%1 v%2)]))
    (.done "Complete" [v%0])
  checked := rfl

#guard shuffle.toEntry?.isNone

-- Check the old value of the destination before a draw. The same field and
-- bound are ill-scoped when the destination has never been initialized.
private def accepts (c : Cmd 4 sig) : Bool := (c.seq (.done "Invalid" [])).valid

#guard accepts (.uniform i%0 v%0 (.need "Save" [v%0]))
#guard !accepts (.uniform i%1 v%1)
#guard !accepts (.uniform i%1 (.add v%0 v%2))
#guard !accepts (.uniform i%1 (bound 3) (.need "Save" [v%1]))
#guard !accepts (.word i%1 (.need "Save" [v%1]))
#guard !accepts (.uniform i%1 v%0 (.need "Wrong" [v%0]))
#guard !accepts (.uniform i%1 v%0 (.need "Save" []))
#guard !accepts (.uniform i%1 (.lit 0))
#guard accepts (.uniform i%1 (bound 1)) && accepts (.uniform i%1 (bound 15))
-- Lengths can be zero. Their positivity belongs to the caller or a branch guard.
#guard accepts (.uniform i%1 (.len i%0))
#guard accepts (.word i%1)
#guard !accepts (.op (.store i%0 (.lit 0) v%0))
#guard !accepts (.op (.divRem i%1 i%1 v%0 (.lit 1)))
#guard !accepts (.done "Invalid" [])

-- Constant bounds are checked before conversion to a word.
example : True := by
  fail_if_success have _ : Expr 4 sig := bound 0
  fail_if_success have _ : Expr 4 sig := bound 16
  fail_if_success have _ : Expr 4 sig := bound 17
  trivial

private def enabled : Test 4 sig := .lt (.lit 0) v%0

#guard !accepts (.seq (.branch enabled (.word i%1) (.op .skip)) (.uniform i%2 v%1))
#guard !accepts (.seq (.loop enabled (.word i%1)) (.uniform i%2 v%1))
#guard accepts (.seq (.branch enabled (.word i%1) (.uniform i%1 v%0)) (.uniform i%2 v%1))
#guard !(Cmd.word (g := sig) (w := 4) i%1).valid
#guard !(Cmd.done (g := sig) (w := 4) "Sample" []).valid
#guard !(Cmd.done (g := sig) (w := 0) "Invalid" []).valid
#guard !(Cmd.done (g := { sig with args := 4 }) (w := 4) "Invalid" []).valid
#guard !(Cmd.done (g := { sig with results := [("Invalid", 0), ("Invalid", 1)] })
  (w := 4) "Invalid" []).valid
#guard !(Cmd.done (g := { sig with requests := [("Save", 0), ("Save", 1)] })
  (w := 4) "Invalid" []).valid

-- Projection never supplies a checkpoint implicitly or skips an untaken arm.
#guard (Cmd.word (g := sig) (w := 4) i%1).toStmt?.isNone
#guard (Cmd.branch (g := sig) (w := 4) (.eq (.lit 0) (.lit 0)) (.done "Invalid" [])
  (.uniform i%0 (bound 1) (.need "Save" [v%0]))).toStmt?.isNone

private def raw : Program 4 sig where
  body := .seq (.word i%0 (.need "Save" [v%0])) (.done "Sample" [v%0])
  checked := rfl

#guard raw.toEntry?.bind (·.run 8 [3] [] #[#[]]) == some ⟨.need "Save" [3], #[#[]], 0⟩
#guard raw.toEntry?.bind (·.run 8 [3] [5] #[#[]]) == some ⟨.done "Sample" [5], #[#[]], 1⟩

-- Retry loops survive a round trip literally, including the cursor on exhaustion.
example (w : Nat) [NeZero w] :
    (Program.ofEntry (Programs.shuffle w)).toEntry? = some (Programs.shuffle w) := by simp

#guard (Program.ofEntry (Programs.separate 4)).toEntry?.bind (·.run 64 [3,3] [0,1,0]) ==
  some ⟨.need "Second" [0], #[], 3⟩

/-! The frontend must elaborate to the hand-written programs above. These
equalities include slot numbering, test structure, and checkpoint fields. -/

namespace Named

kuno sampler dice given 4
  returns Pair(Word, Word)
where
  var x y
  x ← uniform(6)
  y ← uniform(10)
  return Pair(x, y)

example : dice = pair := rfl

/-- Two checkpointed draws with separate bounds. -/
kuno sampler draws (a b : Word) given 64
  returns Pair(Word, Word)
  requests First(), Second(Word)
where
  var x y
  x ← uniform(a) or need First()
  y ← uniform(b) or need Second(x)
  return Pair(x, y)

example : draws = separate 64 := rfl
example : draws.slots.x.val = 2 := rfl

kuno sampler mixed (n : Word) (xs : ROBuffer) given 4
  returns Sample(Word), Invalid()
  requests Save(Word)
where
  var i x
  i ← word or need Save(n)
  if i < n then
    x ← uniform(n - i) or need Save(i)
  else
    return Invalid()
  return Sample(x)

example : mixed = guarded := rfl

kuno sampler shufflePrefix (n : Word) (xs : RWBuffer) given 64
  returns Complete(Word)
  requests Prefix(Word)
where
  var j x y
  while 1 < n do
    j ← uniform(n) or need Prefix(n)
    n := n - 1
    x ← xs[n]
    y ← xs[j]
    xs[n] := y
    xs[j] := x
  return Complete(n)

example : shufflePrefix = shuffle := rfl
example : shufflePrefix.buffers.xs.val = 0 := rfl

-- The raw-word fragment connects directly to an existing executable kernel.
kuno sampler zeros given 64
  returns Sample(Word)
  requests Zeros(Word)
where
  var total x
  total := 0
  x := 0
  while x = 0 do
    x ← word or need Zeros(total)
    if x = 0 then total := total + 64
  x := ctz(x)
  return Sample(total + x)

example : zeros.toEntry? = some Programs.geo := rfl
#guard zeros.toEntry?.bind (·.run 32 [] [0,8]) == some ⟨.done "Sample" [67], #[], 2⟩
#guard zeros.toEntry?.bind (·.run 32 [] [0,0]) == some ⟨.need "Zeros" [128], #[], 2⟩

-- Buffer numbering is independent of scalar arguments. Both arms initialize x.
kuno sampler arithmetic (src : ROBuffer) (n : Word) (dst : RWBuffer) given 8
  returns Pair(Word, Word), Invalid()
where
  var hi lo
  var x
  if len(src) = 0 then return Invalid()
  if n > 0 && len(dst) ≥ 1 then
    x ← src[0]
  else
    x := 0
  if n = 0 then return Invalid()
  -- The opening parenthesis starts a new command after a bare variable.
  lo := x
  (hi, lo) := mulWide(lo, n)
  (x, lo) := divRem(lo, n)
  if !(n = 1) && n ≤ 50 && len(dst) != 0 then
    dst[0] := (x + 1) >>> 1 &&& 7
  return Pair(hi, lo)

example : arithmetic.slots.n.val = 0 := rfl
example : arithmetic.buffers.dst.val = 1 := rfl
#guard arithmetic.toEntry?.bind (·.run 40 [3] [] #[#[103], #[0]]) ==
  some ⟨.done "Pair" [1,2], #[#[103], #[1]], 0⟩
#guard arithmetic.toEntry?.bind (·.run 40 [0] [] #[#[103], #[0]]) ==
  some ⟨.done "Invalid" [], #[#[103], #[0]], 0⟩

-- Draw inputs refer to the old destination, including when a refill is needed.
kuno sampler overwrite (x : Word) given 8
  returns Value(Word)
  requests Save(Word)
where
  x ← uniform(x) or need Save(x)
  return Value(x)

example : overwrite.body = Cmd.seq (.uniform i%0 v%0 (.need "Save" [v%0]))
    (.done "Value" [v%0]) := rfl

-- Opening the notation keeps these ordinary Lean identifiers available.
example (uniform word len sampler : Nat) : uniform + word + len + sampler =
    uniform + word + len + sampler := rfl

end Named

/-! Check the user-facing diagnostics, including failures under control flow. -/

/-- error: 'x' may be uninitialized here -/
#guard_msgs in
kuno sampler badBranch (n : Word) given 8 returns Value(Word) where
  var x
  if 0 < n then x ← word
  return Value(x)

/-- error: 'x' may be uninitialized here -/
#guard_msgs in
kuno sampler badLoop (n : Word) given 8 returns Value(Word) where
  var x
  while n > 0 do
    x ← uniform(n)
    n := n - 1
  return Value(x)

/-- error: 'x' may be uninitialized here -/
#guard_msgs in
kuno sampler badSave given 8 returns Value(Word) requests Save(Word) where
  var x
  x ← uniform(5) or need Save(x)
  return Value(x)

/-- error: cannot write to read-only buffer 'xs' -/
#guard_msgs in
kuno sampler badWrite (xs : ROBuffer) given 8 returns Done() where
  xs[0] := 2
  return Done()

/-- error: uniform bound 17 does not fit in 4 bits -/
#guard_msgs in
kuno sampler tooLarge (n : Word) given 4 returns Done() where
  n ← uniform((17))
  return Done()

/-- error: use 'word' to draw from the full 4-bit range -/
#guard_msgs in
kuno sampler fullRange (n : Word) given 4 returns Done() where
  n ← uniform(16)
  return Done()

/-- error: uniform bound must be positive -/
#guard_msgs in
kuno sampler zeroBound (n : Word) given 8 returns Done() where
  n ← uniform(0)
  return Done()

/-- error: literal 256 does not fit in 8 bits -/
#guard_msgs in
kuno sampler truncated given 8 returns Value(Word) where
  return Value(256)

/-- error: undeclared result 'Unexpected' -/
#guard_msgs in
kuno sampler badExit given 8 returns Done() where
  return Unexpected()

/-- error: checkpoint 'Saved' expects 1 field, got 0 -/
#guard_msgs in
kuno sampler badArity (n : Word) given 8 returns Done() requests Saved(Word) where
  n ← word or need Saved()
  return Done()

/-- error: sampler can reach the end without returning a result -/
#guard_msgs in
kuno sampler fallThrough (n : Word) given 8 returns Done() where
  if n > 0 then return Done()

/-- error: duplicate sampler variable 'n' -/
#guard_msgs in
kuno sampler duplicate (n : Word) given 8 returns Done() where
  var n
  return Done()

/-- error: shift must be below 8 -/
#guard_msgs in
kuno sampler badShift (n : Word) given 8 returns Value(Word) where
  return Value(n >>> 8)

/-- error: the two destinations must be distinct -/
#guard_msgs in
kuno sampler alias (n : Word) given 8 returns Done() where
  (n, n) := mulWide(n, n)
  return Done()

/-- error: unknown word variable 'missing' -/
#guard_msgs in
kuno sampler unknown given 8 returns Value(Word) where
  return Value(missing)

/-- error: unreachable command after return -/
#guard_msgs in
kuno sampler unreachable given 8 returns Done() where
  return Done()
  return Done()
