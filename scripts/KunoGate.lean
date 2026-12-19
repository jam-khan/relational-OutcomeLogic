import Kuno.X64.Program
import Kuno.Tape
import Kuno.Lang.Programs
import Kraken.X64.PrintATT
import Kraken.X64.Semantics

/-! Run concrete boundary cases through Kraken's executor. The general theorems
live under Kuno/X64 and use arbitrary well-formed layouts. -/

open Kuno Kuno.X64 Kraken.X64

open Lean Meta Kraken.X64.Parser Kraken.Parser in
run_meta do
  let parsed ← Meta.parse (toATT kernels)
  unless parsed == kernels do throwError "AT&T printer round trip changed the program"

-- Conditional reuse counterexample. Of four equally likely tickets, 0 and 1
-- stop at A. Reusing the first test on 2 and 3 makes B unreachable.
private def tickets (second : Nat → Bool) :=
  (List.range 4).map fun u => if u < 2 then 'A' else if second u then 'B' else 'C'

#guard tickets (· < 2) == ['A', 'A', 'C', 'C']
#guard tickets (fun u => u - 2 < 1) == ['A', 'A', 'B', 'C']

private def top : UInt64 := 0xffffffffffffffff
private def buf : UInt64 := 0x2000

/-- Check the source and Kraken against the same independent mathematical answer.
Only the ABI packs the two lanes or uses an all-ones sentinel. -/
private def checkSource (name : String) (data : List UInt64) (a b c : UInt64)
    (answer : Answer) : Except String Unit := do
  let xs := data.map (fun x => x.toBitVec.toFin)
  let result ← match name with
    | "kuno_mul" => pure ((Lang.Programs.mul 64).run 256 [a.toBitVec, b.toBitVec] xs)
    | "kuno_batch" =>
      pure ((Lang.Programs.batch 64).run 256 [a.toBitVec, b.toBitVec, c.toBitVec] xs)
    | "kuno_recycle" =>
      pure ((Lang.Programs.recycle 64).run 256 [a.toBitVec, b.toBitVec, c.toBitVec])
    | _ => throw s!"unknown routine {name}"
  let some r := result | throw s!"{name} source did not return"
  let out : Answer ← match name, r.control with
    | "kuno_mul", .done "Sample" [x] => pure (some x.toNat, r.cursor)
    | "kuno_mul", .need "Restart" [] => pure (none, r.cursor)
    | "kuno_batch", .done "Pair" [x,y] => pure (some (x.toNat + 2^32*y.toNat), r.cursor)
    | "kuno_batch", .need "PairStart" [] => pure (none, r.cursor)
    | "kuno_recycle", .done "Hit" [x,v,m] =>
      unless m.toNat == b.toNat / c.toNat do throw "bad hit width"
      pure (some x.toNat, v.toNat)
    | "kuno_recycle", .done "Tail" [v,m] =>
      unless m.toNat == b.toNat % c.toNat do throw "bad tail width"
      pure (none, v.toNat)
    | _, _ => throw s!"unexpected {name} source result {repr r}"
  unless out == answer do throw s!"{name} source returned {out}, expected {answer}"

private def checkCall (name : String) (data : List UInt64) (a b c d e : UInt64)
    (answer : Answer) : Except String Unit := do
  if name == "kuno_recycle" then checkSource name data a b c answer
  else checkSource name data c d e answer
  let exe := kernels.fakeLayout
  let some pc := exe.labels.label? name | throw s!"missing entry {name}"
  let sp : UInt64 := 0x8008
  let ra : UInt64 := 0x1234
  let mem := Mem.storeBytes ∅ buf.toBitVec (data.flatMap UInt64.toBytes)
  let t : MachineData := {
    dmem := Mem.storeBytes mem sp.toBitVec ra.toBytes
    regs := {rsp := sp, rdi := a, rsi := b, rdx := c, rcx := d, r8 := e}
  }
  let mut st : MachineState := ⟨t, pc⟩
  for i in [:1024] do
    if st.pc == ra.toInt64 then
      let s := st.data
      let got := (s.regs.rax, s.regs.rdx)
      let want := ((answer.1.getD top.toNat).toUInt64, answer.2.toUInt64)
      unless got == want && s.regs.rsp == sp + 8 && s.dmem == t.dmem do
        throw s!"{name} {[a,b,c,d,e]} tape {data}, expected {want}, got {got} or bad frame"
      return
    st ← (exe.step st .done).run i.toUInt64
  throw s!"{name} exceeded the test step budget"

private def checkTapes : IO Nat := do
  let mut count := 0
  let m := 2^64
  for data in [[], [0], [1], [top], [0,top], [2,2], [0,0,0], [1,2,3], [top/2],
      [top/2 + 1], (List.replicate 31 0 ++ [top])] do
    let xs : List (Fin (2^64)) := data.map (fun x => x.toBitVec.toFin)
    for n in [1, 2, 3, 10, 2^32 - 1, 2^63, 2^63 + 1, m - 1] do
      IO.ofExcept (checkCall "kuno_mul" data buf data.length.toUInt64 n.toUInt64
        (m % n).toUInt64 0 (scan n 0 xs))
      count := count + 1
    for (a,b) in [(1,1), (2,3), (3,3), (1000,999), (2^31+1, 2^32-1), (2^32-1,2^32-1)] do
      let r := scan (a*b) 0 xs
      let pair := r.1.map (fun z => z / b + 2^32 * (z % b))
      IO.ofExcept (checkCall "kuno_batch" data buf data.length.toUInt64 a.toUInt64
        b.toUInt64 (m % (a*b)).toUInt64 (pair, r.2))
      count := count + 1
  return count

private def checkReservoirs : IO Nat := do
  let mut count := 0
  for m in [1:17] do
    for n in [1:18] do
      for u in [:m] do
        IO.ofExcept (checkCall "kuno_recycle" [] u.toUInt64 m.toUInt64 n.toUInt64 0 0
          (recycle m n u))
        count := count + 1
  for (m,n,u) in [(top, top, top-1), (top, top-1, top-1), (top, 1, top-1), (1, top, 0)] do
    IO.ofExcept (checkCall "kuno_recycle" [] u m n 0 0 (recycle m.toNat n.toNat u.toNat))
    count := count + 1
  return count

def main : IO Unit := do
  let tapes ← checkTapes
  let reservoirs ← checkReservoirs
  let hdr := ".text\n.globl kuno_mul\n.globl kuno_batch\n.globl kuno_recycle\n"
  IO.FS.writeFile ".lake/build/kuno-x64.S" (hdr ++ toATT kernels ++ "\n")
  IO.println s!"Source and Kraken x86-64 checked {tapes} tape calls and {reservoirs} reservoir calls"
