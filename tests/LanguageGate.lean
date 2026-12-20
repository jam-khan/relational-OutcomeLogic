import Kuno.Samplers.Programs
import Kuno.Samplers.Primitives

/-! Small exhaustive calls and failures that a sampler must keep distinct. -/

open Kuno.Lang
open Kuno.Lang.Programs

private def badInput : Stmt 4 separateSig :=
  .seq (.read ⟨2, by decide⟩ "Second" [.slot ⟨3, by decide⟩])
    (.op (.ret "Pair" [.lit 0, .lit 0]))

private def badTag : Stmt 4 separateSig :=
  .seq (.read ⟨2, by decide⟩ "Second" []) (.op (.ret "Pair" [.lit 0, .lit 0]))

private def badWrite : Stmt 64 tableSig :=
  .seq (.op (.store ⟨0, by decide⟩ (.lit 0) (.lit 0))) (.op (.ret "Miss" [.lit 0]))

private def branchLocal : Stmt 4 drawSig :=
  .seq (.branch (.eq (.lit 0) (.lit 1)) (.op (.set ⟨2, by decide⟩ (.lit 0))) (.op .skip))
    (.op (.ret "Sample" [.slot ⟨2, by decide⟩]))

#guard !badInput.valid && !badTag.valid && !badWrite.valid && !branchLocal.valid
#guard ((below 4).run 16 [0]).map (·.control) == some (.fault .divideZero)
#guard ((below 4).run 16 [3]).map (·.control) == some (.need "Restart" [])
#guard ((below 4).run 1 [3]).isNone
#guard ((rank 4).run 32 [4,4] [0]).map (·.control) == some (.fault .divideZero)
#guard ((separate 4).run 32 [3,3] [1]).map (·.control) == some (.need "Second" [0])
#guard ((shuffle 4).run 32 [2] [0] #[#[1]]).map (·.control) == some (.fault .bounds)
#guard (shuffle 4).run 32 [3] [1] #[#[1,2,3]] == some ⟨.need "Prefix" [2], #[#[3,2,1]], 1⟩
#guard (shuffle 4).run 32 [2] [0] #[#[3,2,1]] == some ⟨.done "Complete" [1], #[#[2,3,1]], 1⟩
#guard (mod 64).run 32 [10,6] [0,5,17] == some ⟨.done "Sample" [7], #[], 3⟩
#guard geo.run 32 [] [0,8] == some ⟨.done "Sample" [67], #[], 2⟩
#guard geo.run 32 [] [0,0] == some ⟨.need "Zeros" [128], #[], 2⟩
#guard aliasTable.run 32 [1,0] [] #[#[0,1,0x100000000,0]] ==
  some ⟨.done "Choice" [1,0], #[#[0,1,0x100000000,0]], 0⟩
#guard dice.run 128 [7,1] == some ⟨.done "Sample" [0,0], #[], 0⟩
#guard dice.run 128 [1,3] == some ⟨.done "Sample" [2,2], #[], 0⟩
#guard dice.run 128 [0xffffffffffffffff,3] == some ⟨.done "Spent" [64], #[], 0⟩

private def checkTables : IO Unit := do
  for i in [:8] do
    let ticket := BitVec.ofNat 64 i
    let linear := cdf.run 100 [ticket] [] #[#[2,0,3,1]]
    let binary := search.run 100 [ticket] [] #[#[2,2,5,6]]
    let expected := if i < 2 then Control.done "Bucket" [0,ticket]
      else if i < 5 then .done "Bucket" [2,ticket - 2]
      else if i < 6 then .done "Bucket" [3,0]
      else .done "Miss" [ticket - 6]
    for r in [linear, binary] do
      unless r.map (·.control) == some expected && r.map (·.cursor) == some 0 do
        throw (IO.userError s!"wrong weighted interval at {i}")
  unless search.run 32 [7] [] #[#[]] == some ⟨.done "Miss" [7], #[#[]], 0⟩ do
    throw (IO.userError "empty CDF")

private def checkSeparate (xs : Tape 4) (whole : Result 4) : IO Unit := do
  let (x,i) := Kuno.scan 3 0 xs
  let tag := match x with
    | none => Control.need "Restart" []
    | some v => .done "Sample" [BitVec.ofNat 4 v]
  unless (below 4).run 64 [3] xs == some ⟨tag, #[], i⟩ do
    throw (IO.userError s!"single draw mismatch on {xs}")
  let expected := match x with
    | none => Result.mk (.need "First" []) #[] i
    | some v =>
      let a := BitVec.ofNat 4 v
      let (y,j) := Kuno.scan 3 i (xs.drop i)
      match y with
      | none => ⟨.need "Second" [a], #[], j⟩
      | some z => ⟨.done "Pair" [a, BitVec.ofNat 4 z], #[], j⟩
  unless expected == whole do throw (IO.userError s!"separate draw mismatch on {xs}")
  for cut in [:xs.length + 1] do
    let some r := (separate 4).run 64 [3,3] (xs.take cut) | throw (IO.userError "timeout")
    let rest := xs.drop cut
    let resumed := match r.control with
      | .need "First" [] => (separate 4).run 64 [3,3] rest
      | .need "Second" [v] => (second 4).run 64 [v,3] rest
      | _ => none
    let combined := if r.control.needs then
        resumed.map (fun t => { t with cursor := r.cursor + t.cursor })
      else some r
    unless combined == some whole do
      throw (IO.userError s!"pair restart mismatch at {cut} on {xs}")

private def checkSplit (xs : Tape 4) : IO Unit := do
  let run := fun args tape mem => (shuffle 4).run 100 args tape mem
  let input := #[#[1,2,3]]
  let some all := run [3] xs input | throw (IO.userError "shuffle timeout")
  for i in [:xs.length + 1] do
    let some r := run [3] (xs.take i) input | throw (IO.userError "split timeout")
    match r.control with
    | .need "Prefix" [n] =>
      let some t := run [n] (xs.drop i) r.memory | throw (IO.userError "resume timeout")
      unless r.cursor == i && { t with cursor := r.cursor + t.cursor } == all do
        throw (IO.userError s!"shuffle restart failed at {i} on {xs}")
    | .done "Complete" [_] =>
      unless r == all do throw (IO.userError "completed shuffle changed")
    | _ => throw (IO.userError "invalid shuffle checkpoint")

-- Replay can tell the implementations apart even though the full laws agree.
#guard (mod 4).run 32 [3,1] [1] == some ⟨.done "Sample" [1], #[], 1⟩
#guard (mul 4).run 32 [3,1] [1] == some ⟨.done "Sample" [0], #[], 1⟩

private def counts (entry : Entry 4 drawSig) (n cut : Nat) (ts : List (Tape 4)) :
    IO (Array Nat) := do
  -- Sixteen value bins and one Restart bin for each cursor from 0 to 2.
  let mut bins := Array.replicate (3 * 17) 0
  for xs in ts do
    let some r := entry.run 32 [BitVec.ofNat 4 n, BitVec.ofNat 4 cut] xs
      | throw (IO.userError "bounded draw timed out")
    let label ← match r.control with
      | .done "Sample" [x] => pure x.toNat
      | .need "Restart" [] => pure 16
      | _ => throw (IO.userError "unexpected bounded draw exit")
    unless r.memory.isEmpty && r.cursor ≤ xs.length &&
        (if label == 16 then r.cursor == xs.length else label < n) do
      throw (IO.userError "invalid bounded draw result")
    let i := 17 * r.cursor + label
    bins := bins.set! i (bins[i]! + 1)
  return bins

private def checkTapes : IO Unit := do
  let words := List.finRange 16
  let groups := [[[]], words.map (fun x => [x]), words.flatMap (fun x => words.map (fun y => [x,y]))]
  for ts in groups, target in [(1,1), (16,7), (31,49)] do
    for n in [1:16] do
      unless (← counts (mod 4) n (16 % n) ts) == (← counts (mul 4) n (16 % n) ts) do
        throw (IO.userError s!"different joint exit laws for bound {n} on {ts.length} tapes")
    if ts.length == 16 then
      -- A zero threshold for six choices would invalidate the rewrite.
      if (← counts (mod 4) 6 0 ts) == (← counts (mul 4) 6 0 ts) then
        throw (IO.userError "missed incorrect rejection threshold")
    let mut a := 0
    let mut b := 0
    for xs in ts do
      let some r := (rank 4).run 64 [3,3] xs | throw (IO.userError "rank timeout")
      let some t := (separate 4).run 64 [3,3] xs | throw (IO.userError "separate timeout")
      let (z,i) := Kuno.scan 9 0 xs
      let tag := match z with
        | some n => Control.done "Pair" [BitVec.ofNat 4 (n / 3), BitVec.ofNat 4 (n % 3)]
        | none => .need "PairStart" []
      unless r == ⟨tag, #[], i⟩ && (fused 4).run 64 [3,3] xs == some r do
        throw (IO.userError s!"rank, fused or scan mismatch on {xs}")
      if t.control.needs then a := a + 1
      if r.control.needs then b := b + 1
      checkSeparate xs t
      checkSplit xs
    unless (a,b) == target do throw (IO.userError s!"wrong exhaustion counts {a}, {b}")

private def checkRecycle : IO Unit := do
  for m in [1:16] do
    for n in [1:16] do
      for u in [:m] do
        let (tag,v) := Kuno.recycle m n u
        let size := BitVec.ofNat 4 (Kuno.residualSize m n tag)
        let expected := match tag with
          | some x => Control.done "Hit" [BitVec.ofNat 4 x, BitVec.ofNat 4 v, size]
          | none => .done "Tail" [BitVec.ofNat 4 v, size]
        let got := (recycle 4).run 64 ([u,m,n].map (BitVec.ofNat 4))
        unless got == some ⟨expected, #[], 0⟩ do
          throw (IO.userError s!"wrong residual for {u} of {m} with bound {n}")

  -- The second bound is 3 after a hit and 2 after a tail. Each of the
  -- fourteen valid pairs must occur once, including the two tail histories.
  let mut pairs : List (Option Nat × Nat) := []
  for u in [:14] do
    let some r := (recycle 4).run 64 [BitVec.ofNat 4 u,14,4] | throw (IO.userError "timeout")
    let (first, v, size) ← match r.control with
      | .done "Hit" [x,v,m] => pure (some x.toNat,v,m)
      | .done "Tail" [v,m] => pure (none,v,m)
      | _ => throw (IO.userError "missing first decision")
    let n : Word 4 := if first.isSome then 3 else 2
    let some ⟨.done "Hit" [x,0,1],_,_⟩ := (recycle 4).run 64 [v,size,n]
      | throw (IO.userError "bad second decision")
    pairs := (first,x.toNat) :: pairs
  unless pairs.eraseDups.length == 14 do throw (IO.userError "correlated reservoir decisions")

def main : IO Unit := do
  checkTables
  checkTapes
  checkRecycle
  IO.println "Kuno source checked 45 mod/mul laws over 273 tapes, 801 splits each for pairs and shuffles, 1800 reservoirs and 14 joint outcomes"
