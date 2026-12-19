import Kuno.Schedule.Pack
import Kuno.Schedule.Recipe
import Kuno.Lang.Tuned

/-! Regression tests for cursor identity, legality failures and public observations. -/

open Kuno Kuno.Lang Kuno.Lang.Programs Kuno.Schedule

private def bad {α : Type} (r : Except String α) (reason : String) : IO Unit := do
  match r with
  | .error msg =>
    unless msg.contains reason do throw (IO.userError s!"wrong failure {msg}, expected {reason}")
  | .ok _ => throw (IO.userError s!"accepted invalid step, expected {reason}")

private def trialShape : Shape :=
  { slots := 3, args := 1, buffers := [.ro], results := [("OK", 1)] }
private def i : Slot trialShape := ⟨0, by decide⟩
private def x : Slot trialShape := ⟨1, by decide⟩
private def y : Slot trialShape := ⟨2, by decide⟩
private def a : Buffer trialShape := ⟨0, by decide⟩

private def repeatLoad : Entry 64 trialShape where
  body := block [.op (.load x a (.slot i)), .op (.load y a (.slot i)), done "OK" [.slot y]]
  checked := by rfl

private def independentSets : Entry 64 trialShape where
  body := block [.op (.set x (.lit 8)), .op (.set y (.slot i)), done "OK" [.slot x]]
  checked := by rfl

private def checkCursors : IO Unit := do
  let s : Session independentSets := {}
  let s ← IO.ofExcept (s.find "x" (matchesKind "set"))
  let s ← IO.ofExcept (s.find "y" (matchesKind "set") 1)
  let s ← IO.ofExcept (s.find "root" (matchesKind "seq"))
  let s ← IO.ofExcept (s.edit "root" .group)
  let s ← IO.ofExcept (s.find "two" (matchesKind "seq") 1)
  let s ← IO.ofExcept (s.edit "two" .swap)
  unless (← IO.ofExcept (s.path "x")) == [.left, .right] &&
      (← IO.ofExcept (s.path "y")) == [.left, .left] do
    throw (IO.userError "the cursors did not follow their respective assignments")
  let s ← IO.ofExcept (s.promote "x" "dst")
  let c ← IO.ofExcept s.finish
  unless c.plan.cache == some 1 do throw (IO.userError "promoted the wrong assignment")
  let u : Session weighted := {}
  let u ← IO.ofExcept (u.find "search" (matchesKind "search"))
  let u ← IO.ofExcept (u.find "load" (matchesKind "load"))
  let u ← IO.ofExcept (u.lower "search" Compiler.Plan.baseline.outer)
  let p ← IO.ofExcept (u.path "search")
  let q ← IO.ofExcept (u.path "load")
  let u ← IO.ofExcept (u.edit "search" .peel)
  let u ← IO.ofExcept (u.edit "search" .unroll)
  let dest := p ++ [.left, .right]
  let cell := dest ++ [.body, .left] ++ q.drop (p.length + 1)
  unless (← IO.ofExcept (u.path "load")) == cell &&
      (← IO.ofExcept (u.path "search")) == dest do
    throw (IO.userError "peel/unroll cursor mismatch")
  let c ← IO.ofExcept u.finish
  unless c.plan.regions == [(pathString dest, Compiler.Plan.baseline.outer)] do
    throw (IO.userError "lowering policy did not follow the residual loop")
  for n in [0, 1, 3, 5, 9] do
    for tape in [[], [0], [1,2], [0xffffffffffffffff]] do
      let buf := #[(Array.range n).map fun j => BitVec.ofNat 64 (j+1)]
      unless c.entry.run 128 [10,6] tape buf == weighted.run 128 [10,6] tape buf do
        throw (IO.userError "scheduled search changed a result")

private def checkLegality : IO Unit := do
  let s ← IO.ofExcept (Kuno.Schedule.run repeatLoad [
    .find "all" "seq" 0, .edit "all" .group,
    .find "loads" "seq" 1, .edit "loads" .forward, .pin 1, .pin 2])
  unless ((walk [] s.entry.body).filter fun (_, c) => kind c == "load").length == 1 do
    throw (IO.userError "redundant load remained")
  for j in [0, 1, 2] do
    let before := repeatLoad.run 20 [j] [] #[#[7,9]]
    unless before.isSome && s.entry.run 20 [j] [] #[#[7,9]] == before do
      throw (IO.userError "load forwarding changed a result or fault")
  bad (Action.forward.run (.seq (.op (.load i a (.slot i))) (.op (.load y a (.slot i))))) "index"
  bad (Action.forward.run (.seq (.op (.load x a (.slot i))) (.op (.load y a (.lit 1))))) "indices"
  bad (Action.swap.run (.seq (.op (.set x (.lit 1))) (.op (.set y (.slot x))))) "reads"
  bad (Action.swap.run (.seq (.op (.set x (.lit 1))) (.op (.set x (.lit 2))))) "write"
  bad (Kuno.Schedule.run repeatLoad [.find "read" "load" 0, .edit "read" .unroll]) "loop"
  bad (Kuno.Schedule.run repeatLoad [.pin 3]) "outside"
  bad (Kuno.Schedule.run repeatLoad [.pin 0, .pin 1, .pin 2]) "already allocated"
  bad (Kuno.Schedule.run repeatLoad [.pin 0, .pin 0]) "already has"
  bad (Kuno.Schedule.run repeatLoad [.find "loop" "search" 0]) "found 0"
  bad (Kuno.Schedule.run repeatLoad [.edit "missing" .peel]) "unbound"
  bad (Kuno.Schedule.run repeatLoad [
    .find "tail" "seq" 1, .find "root" "seq" 0, .edit "root" .group]) "destroy"
  bad (parseCommand ["remove_check", "mem"]) "unknown command"
  bad (parseCommand ["find","x","load","-1"]) "unsigned"

private def checkLaw : IO Unit := do
  bad (Pack.select 2 true []) "public cursor"
  bad (Pack.select 1 false []) "two words"
  let choice ← IO.ofExcept (Pack.select 2 false [.pin 0])
  unless (Pack.original.run 8 [] [0]).map Result.control == some (.need "Restart" []) &&
      (choice.artifact.entry.run 8 [] [0]).map Result.control == some (.done "Pair" [0,0]) do
    throw (IO.userError "one-word counterexample lost")
  for u in [0,1,7,0xffffffff] do
    for v in [0,2,11,0xffffffff] do
      let p : Pack.U × Pack.U := (u,v)
      let q := Pack.transpose p
      let some old := Pack.original.run 8 [] [p.1, p.2] | throw (IO.userError "original")
      let some new := choice.artifact.entry.run 8 [] [q.1,q.2] | throw (IO.userError "packed")
      unless old.control == new.control && old.cursor == 2 && new.cursor == 1 do
        throw (IO.userError "packing coupling failed")

def main : IO Unit := do
  checkCursors
  checkLegality
  checkLaw
  IO.println "Schedules checked: cursor forwarding, dependency rejection, load faults and packing"
