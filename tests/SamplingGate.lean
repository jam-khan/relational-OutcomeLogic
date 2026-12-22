import Kuno.Sampling.Examples

/-! Named programs, fresh laws and exact interoperability with word programs. -/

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

open Kuno.Sampling.Examples (draws shufflePrefix zeros)

kuno sampler dice given 4
  returns Pair(Word, Word)
where
  var x y
  x ← uniform(6)
  y ← uniform(10)
  return Pair(x, y)

example : dice = pair := rfl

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

example : shufflePrefix = shuffle := rfl
example : shufflePrefix.buffers.xs.val = 0 := rfl

-- The raw-word fragment connects directly to an existing executable kernel.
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
kuno sampler overwrite (x : Word) given 4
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

/-! Fresh-input laws retain faults, missing mass and draw counts separately. -/

namespace Fresh
open RelOL
open Kuno.Sampling.Examples (initial draws arguments die)

-- A bad first bound costs no draws. A bad second bound preserves the
-- first draw's count. The return statement cannot overwrite either fault.
example : draws.law (arguments 0 3) = Weight.pure ⟨.fault .divideZero, #[], 0⟩ := by
  simp only [Program.law, draws, Cmd.block, Cmd.done, Cmd.after_seq]
  rw [Cmd.after_invalid _ (by rfl) (by rfl), Cmd.after_stopped _ _ (by rfl),
    Cmd.after_stopped _ _ (by rfl)]
  rfl

example : draws.law (arguments 3 0) = Weight.pure ⟨.fault .divideZero, #[], 1⟩ := by
  simp only [Program.law, draws, Cmd.block, Cmd.done, Cmd.after_seq]
  rw [Cmd.after_uniform _ (n := 3) (by rfl) (by rfl) (by decide),
    ← Weight.bind_const_of_isProbability _ (Kuno.uniform_prob (by decide : 0 < 3))
      (Weight.pure _)]
  apply congrArg (Weight.bind (Kuno.uniform 3))
  funext i
  rw [Cmd.after_invalid _ (by rfl) (by rfl), Cmd.after_stopped _ _ (by rfl)]
  rfl

-- Even a computation with a syntactically present return can diverge.
kuno sampler spin (x : Word) given 4 returns Done() where
  while x = 0 do x := 0
  return Done()

example : spin.law initial = 0 := by
  simp only [Program.law, spin, Cmd.block, Cmd.after_seq]
  rw [Cmd.after, Cmd.run_loop_stuck (by rfl) (by rfl), Weight.zero_bind]

-- Compare the same program with and without explicit exhaustion annotations.
-- Both branches, the loop invariant, and the final reply use local rules.
private def repeated (annotate : Bool) : Program 4 sig where
  body :=
    let k := if annotate then OnEmpty.need "Save" [v%0] else .unspecified
    .seq (.loop (.lt v%0 (.lit 3))
      (.seq (.branch (.eq v%0 (.lit 0)) (.uniform i%1 (.lit 3) k) (.word i%1 k))
        (.op (.set i%0 (.add v%0 (.lit 1))))))
      (.done "Sample" [v%0])
  checked := by cases annotate <;> rfl

example : (Kuno.Sampling.Contract.counting (fun _ => True)).Equivalent
    (repeated true) (repeated false) := by
  refine Kuno.Sampling.Contract.Equivalent.ofRelates (R := Eq) (S := Eq)
    (fun _ _ => rfl) ?_ (by rintro _ _ rfl; rfl)
  unfold repeated
  refine Relates.seq (S := Eq) ?_ (Relates.same _)
  refine Relates.loop Eq (fun _ _ h => h) (by rintro _ _ rfl; rfl) ?_ (fun _ _ h _ => h)
  refine Relates.seq (S := Eq) ?_ (Relates.op (by rintro _ _ rfl; rfl))
  refine Relates.branch (by rintro _ _ ⟨rfl, _⟩; rfl) ?_ ?_
  · apply Relates.uniform
    · rintro _ _ ⟨⟨rfl, _⟩, _⟩
      rfl
    · rintro _ _ ⟨⟨rfl, _⟩, _⟩ _
      exact ⟨by change 0 < (3 : Nat); decide, rfl⟩
    · rintro _ _ ⟨⟨rfl, _⟩, _⟩ _ _ _
      rfl
    · exact fun _ _ h _ => h.1.1
  · apply Relates.word
    · rintro _ _ ⟨⟨rfl, _⟩, _⟩
      rfl
    · rintro _ _ ⟨⟨rfl, _⟩, _⟩ _ _
      rfl
    · exact fun _ _ h _ => h.1.1

-- A different frame can add scratch space while exposing the same result.
kuno sampler withScratch given 4 returns Face(Word) where
  var x tmp
  tmp ← uniform(6)
  x := tmp
  return Face(x)

example : die.law initial = withScratch.law initial := by
  let left : State 4 die.shape := { store := initial }
  let right : State 4 withScratch.shape := { store := initial }
  let agree := fun (s : State 4 die.shape) (t : State 4 withScratch.shape) =>
    ∃ i, s = accept left die.slots.x i ∧ t = accept right withScratch.slots.tmp i
  have proof : Relates (fun s t => s = left ∧ t = right) die.body withScratch.body
      (fun s t => s.result = t.result) := by
    simp only [die, withScratch, Cmd.block, Cmd.done]
    refine Relates.seq (S := agree) ?_ ?_
    · apply Relates.uniform
      · rintro _ _ ⟨rfl, rfl⟩
        rfl
      · rintro _ _ ⟨rfl, rfl⟩ _
        exact ⟨by decide, rfl⟩
      · rintro _ _ ⟨rfl, rfl⟩ _ i _
        exact ⟨i, rfl, rfl⟩
      · rintro _ _ ⟨rfl, rfl⟩ h
        contradiction
    · rintro _ _ ⟨i, rfl, rfl⟩
      simp only [Cmd.run, Cmd.interpret, Prob.sem_seq, Prob.sem_assign, Weight.pure_bind]
      exact Prob.Coupled.pure rfl
  have law := proof.observe (p := die) (q := withScratch) (s := initial) (t := initial)
    ⟨rfl, rfl⟩ id (fun _ _ h => h)
  simpa only [Prob.pushforward, id_eq, Weight.bind_pure] using law

end Fresh

/-! Lowering chooses a finite execution policy explicitly. These checks use
physical tape positions, including failed attempts. -/

namespace Lowered
open Kuno.Sampling.Examples (die draws conditional eager dependent shufflePrefix zeros)

-- An open site requires a caller-supplied exit. A duplicate tag is invalid.
#guard die.lower?.isNone
#guard (draws.lower? (some "First")).isNone
#guard (die.lower (some "Empty")).run 64 [] [0,0] == some ⟨.need "Empty" [], #[], 2⟩
#guard (die.lower (some "Empty")).run 64 [] [0,0,15] == some ⟨.done "Face" [5], #[], 3⟩
#guard (dependent.lower (some "Empty")).run 64 [] [15,0,15] ==
  some ⟨.done "Pair" [2,2], #[], 3⟩

-- The two fresh-equivalent samplers can disagree on a short tape.
#guard (eager.lower (some "Empty")).run 64 [] [0] == some ⟨.need "Empty" [], #[], 1⟩
#guard (conditional.lower (some "Empty")).run 64 [] [0] == some ⟨.done "Skip" [], #[], 1⟩

-- The destination is also the bound and a checkpoint field.
#guard Named.overwrite.lower.run 64 [6] [0,0] == some ⟨.need "Save" [6], #[], 2⟩
#guard Named.overwrite.lower.run 64 [6] [0,15] == some ⟨.done "Value" [5], #[], 2⟩
#guard Named.overwrite.lower.run 64 [0] [] == some ⟨.fault .divideZero, #[], 0⟩
#guard draws.lower.run 64 [3,0] [0,1] == some ⟨.fault .divideZero, #[], 2⟩
#guard draws.lower.run 64 [3,3] [0,2^63,0] == some ⟨.need "Second" [1], #[], 3⟩

-- All 16 bounds on all 273 tapes of length at most two, including zero.
private def overwriteSpec (x : Word 4) (xs : Tape 4) : Result 4 :=
  if x = 0 then ⟨.fault .divideZero, #[], 0⟩
  else
    let r := Kuno.scan x.toNat 0 xs
    match r.1 with
    | none => ⟨.need "Save" [x], #[], r.2⟩
    | some i => ⟨.done "Value" [.ofNat 4 i], #[], r.2⟩

#guard
  let ws := List.finRange 16
  let tapes : List (Tape 4) :=
    [[]] ++ ws.map (fun x => [x]) ++ ws.flatMap (fun x => ws.map fun y => [x,y])
  ws.all fun word =>
    let n : Word 4 := .ofFin word
    tapes.all fun xs => Named.overwrite.lower.run 64 [n] xs == some (overwriteSpec n xs)

-- A retry and an accepted swap precede this incomplete shuffle.
#guard shufflePrefix.lower.run 64 [3] [0,1] #[#[0,1,2]] ==
  some ⟨.need "Prefix" [2], #[#[2,1,0]], 2⟩
#guard shufflePrefix.lower.run 64 [3] [0,1,2] #[#[0,1,2]] ==
  some ⟨.done "Complete" [1], #[#[1,2,0]], 3⟩

-- The lifted law applies inside loops, with mutable memory and on raw words.
open RelOL.Prob

example (t : State 4 (Lowering.frame conditional.shape (some "Empty"))) :
    ∃ r, Exec (conditional.lower (some "Empty")).body t r :=
  Program.lower_total (conditional.lower_ok (some "Empty"))
    (by simp [conditional, Cmd.LoopFree, Cmd.block, Cmd.done]) t

example : pushforward Result.closed (freshLaw shufflePrefix.lower.body
    (Lowering.extend Kuno.Sampling.Examples.three)) =
    pushforward (Result.closed ∘ Kuno.Sampling.Examples.shuffled) (Kuno.Logic.flat _) := by
  rw [Program.lower_closed shufflePrefix.lower_ok, Lowering.trim_extend,
    Kuno.Sampling.Examples.shuffle_law, pushforward_pushforward]
  rfl

example (t : Store 64 (Lowering.frame zeros.shape none)) :
    freshLaw zeros.lower.body t = freshLaw Programs.geo.body (Lowering.trim t) := by
  rw [Program.lower_counting zeros.lower_ok (by simp [zeros, Cmd.OneWord, Cmd.block, Cmd.done]),
    Kuno.Sampling.Examples.zeros_law]
  rfl

end Lowered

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
kuno sampler aliasedOutputs (n : Word) given 8 returns Done() where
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
