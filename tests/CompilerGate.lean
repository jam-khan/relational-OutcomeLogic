import CompilerTests
import Kuno.Sampling.Examples

open CompilerTests
open Kuno.Lang Kuno.Lang.Programs Kuno.Compiler
open Kraken.X64 Kraken.X64.Parser

set_option maxHeartbeats 8000000
set_option maxRecDepth 4000

namespace Lowered
open scoped Kuno.Sampling
open Kuno.Sampling.Examples (shufflePrefix zeros)

-- A rejected word must not overwrite the bound of its own retry.
kuno sampler inPlace (n : Word) given 64 returns Sample(Word) where
  n ← uniform(n)
  return Sample(n)

private def compareEntry {g h : Shape} (name : String) (actual : Entry 64 g)
    (expected : Entry 64 h) (cases : List Trial) : IO Nat := do
  let k := kernel ("lowered_" ++ name) actual cases
  for c in cases do
    let r ← IO.ofExcept ((checkCompiled k c).mapError fun s => s!"{name} {repr c}: {s}")
    let ref := expected.run 512 (c.args.map UInt64.toBitVec)
      (c.tape.map (fun x => x.toBitVec.toFin))
      (c.buffers.map fun xs => (xs.map UInt64.toBitVec).toArray).toArray
    unless ref == some r do
      throw (IO.userError s!"{name} {repr c}: got {repr r}, expected {repr ref}")
  return cases.length

-- A finite oracle for the optimized schedule. The first accepted ticket
-- determines whether another word is required and where the second scan starts.
private def scheduledReply (k : Nat) (xs : Tape 64) : Result 64 :=
  let empty := fun n => (⟨.need "Empty" [], #[], n⟩ : Result 64)
  let (rank, cursor) := Kuno.scan (3 * k) 0 xs
  match rank with
  | none => empty cursor
  | some t =>
    let x := t / k
    let m := x + 1
    let r := t % k
    let (answer, used) := if r < k - k % m then (some (r % m), cursor)
      else Kuno.scan m cursor (xs.drop cursor)
    match answer with
    | none => empty used
    | some y => ⟨.done "Pair" [.ofNat 64 x, .ofNat 64 y], #[], used⟩

private def checkScheduled {g : Shape} (k : Nat) (entry : Entry 64 g) : IO Nat := do
  let code := kernel s!"scheduled_pair_{k}" entry []
  -- Hit every decoded rank, both sides of each cutoff, and empty/rejected tapes.
  let ranks := (List.range (3*k)).map fun i => ((2*i+1) * 2^63 / (3*k)).toUInt64
  let cases := tapes ++ ranks.flatMap fun x => [[x], [0,x], [x,0,top], [x,top]]
  for xs in cases do
    let actual ← IO.ofExcept (checkCompiled code {args := [], tape := xs})
    let expected := scheduledReply k (xs.map (·.toBitVec.toFin))
    unless actual == expected do
      throw (IO.userError s!"factor {k} tape {xs}: got {repr actual}, expected {repr expected}")
  return cases.length

-- Compare the compiled DSL programs with independently written word entries.
def check : IO Unit := do
  let a ← compareEntry "bound" (inPlace.lower (some "Restart")) (below 64)
    (draws [[0], [1], [6], [2^63+1], [top]])
  let b ← compareEntry "pair" Kuno.Sampling.Examples.draws.lower (separate 64)
    (draws [[0, 3], [3, 0], [6, 10], [3, 3], [top, top]])
  let c ← compareEntry "shuffle" shufflePrefix.lower (shuffle 64)
    ([0, 1, 3, 4, 5].flatMap fun n => tapes.map fun xs =>
      {args := [n], tape := xs, buffers := [[0,1,2,3]]})
  let d ← compareEntry "zeros" zeros.lower geo (draws [[]])
  IO.println s!"Checked {a+b+c+d} lowered sampler calls in Kraken against four word entries"
  let f ← checkScheduled 5 (Kuno.Sampling.Examples.five.target.lower (some "Empty"))
  let g ← checkScheduled 6 (Kuno.Sampling.Examples.six.target.lower (some "Empty"))
  IO.println s!"Checked {f+g} generated fusion calls in Kraken against a finite-tape oracle"

end Lowered

def main (args : List String) : IO Unit := do
  if args == ["--choices"] then return ← samplerCatalog "choices" choices
  if args == ["--rewrites"] then
    return ← samplerCatalog "rewrites" ((production ++ tuned).filter (fun k =>
      ["weighted", "inverse", "speculative", "spec_cdf"].contains k.name) ++ [rankedKernel])
  if args == ["--subsets"] then return ← samplerCatalog "subsets" subsets
  if args == ["--select"] then
    for line in (← (← IO.getStdin).readToEnd).splitOn "\n" do
      if line.isEmpty then continue
      let [some n, some k, some extra] := (line.splitOn " ").map String.toNat? |
        throw (IO.userError s!"expected n k extra, got {line}")
      let a := Kuno.Subset.select n k extra
      let name := match a with
        | .reservoir => "Reservoir"
        | .scan => "Scan"
        | .bitmap => "Bitmap"
        | .partialShuffle => "Partial"
      IO.println s!"{name} {a.scratch n k}"
    return
  if args == ["--epochs"] then
    return ← samplerCatalog "epochs" ((production ++ tuned).filter (fun k =>
      ["gcc_shuffle", "mul_shuffle"].contains k.name) ++ [singleKernel])
  if args == ["--transfer"] then return ← transferCatalog
  if let ["--inspect", name] := args then
    if name == "all" || name == "transfer" then
      let info := (if name == "transfer" then transfer else production ++ tuned).map fun k =>
        (k.name, Kuno.Schedule.inspectTree k.entry.body)
      return ← IO.println (Lean.Json.compress (Lean.Json.mkObj info))
    let k ← findKernel name
    return ← IO.println (Lean.Json.compress (Kuno.Schedule.inspectTree k.entry.body))
  if let ["--schedules", file] := args then
    return ← schedules file
  unless args == [] || args == ["--all-plans"] do
    throw (IO.userError "expected --inspect ENTRY, --schedules FILE, --all-plans, --transfer, --choices, --rewrites, --epochs, --subsets, --select or no arguments")
  let packing ← checkPack
  let names := (suite ++ scheduled).map Kernel.name ++ packing
  unless names.eraseDups.length == names.length do throw (IO.userError "duplicate sampler name")
  IO.FS.writeFile ".lake/build/kuno-samplers.txt" (String.intercalate "\n" names ++ "\n")
  checkOptimizations
  Lowered.check
  checkVector
  catalog (args == ["--all-plans"])
  let mut lines := #[]
  for k in suite do
    for c in k.trials do
      let r ← IO.ofExcept ((checkCompiled k c).mapError fun s => s!"{k.name} {repr c}: {s}")
      let actual ← IO.ofExcept (reference k.name c r)
      let want ← IO.ofExcept (project r)
      unless actual == want do
        throw (IO.userError s!"hand {k.name} {repr c}: got {actual}, expected {want}")
      lines := lines.push (vector k c r)
  let compared := lines.size
  for k in production ++ probes ++ faults do
    for c in k.trials do
      let r ← IO.ofExcept ((checkCompiled k c).mapError fun s => s!"{k.name} {repr c}: {s}")
      -- Compare the lazy division paths with the existing eager Kuno algorithms.
      let args := c.args.map UInt64.toBitVec
      let tape := c.tape.map (fun x => x.toBitVec.toFin)
      if k.name == "gcc_bound" && (below 64).run 512 args tape != some r then
        throw (IO.userError s!"threshold mismatch {repr c}")
      if k.name == "gcc_pair" && (fused 64).run 512 args tape != some r then
        throw (IO.userError s!"pair mismatch {repr c}")
      lines := lines.push (vector k c r)
  let beforeTuned := lines.size
  let mut splits := 0
  for pair in tuning do
    let k := pair.tuned
    for c in k.trials, original in pair.original.trials do
      let r ← IO.ofExcept ((checkCompiled k c).mapError fun s => s!"{k.name} {repr c}: {s}")
      let some expected := pair.original.entry.run 512 (original.args.map UInt64.toBitVec)
        (original.tape.map (fun x => x.toBitVec.toFin))
        (original.buffers.map fun xs => (xs.map UInt64.toBitVec).toArray).toArray
        | throw (IO.userError "reference timed out")
      -- Prepared arrays are a different representation. Compare all public exits
      -- and check the actual buffers against their own pre-state on read-only paths.
      let memory := if k.name == "mul_shuffle" then expected.memory else
        (c.buffers.map fun xs => (xs.map UInt64.toBitVec).toArray).toArray
      unless r == {expected with memory} do
        throw (IO.userError s!"tuning mismatch {k.name} {repr c}: {repr r} vs {repr expected}")
      if k.name == "mul_shuffle" then splits := splits + (← IO.ofExcept (checkSplits c r))
      lines := lines.push (vector k c r)
  IO.println s!"Checked {lines.size - beforeTuned} tuned calls, {tuned.length} entries, {splits} splits"
  let all := suite ++ production ++ tuned ++ probes
  let prog := all.flatMap kernelCode
  let _ ← IO.ofExcept (checkedLayout prog)
  let render := fun (ks : List Kernel) =>
    String.join (ks.map fun k => s!".globl {symbol k}\n") ++ toATT (ks.flatMap kernelCode) ++ "\n"
  let assembly := ".text\n" ++ render (suite ++ production) ++
    "#ifdef KUNO_TUNED\n" ++ render tuned ++ "#endif\n" ++
    "#ifdef KUNO_TEST\n" ++ render probes ++ "#endif\n"
  IO.FS.writeFile ".lake/build/kuno-compiled-x64.S" assembly
  IO.FS.writeFile ".lake/build/kuno-ports.h" (cHeader ++ String.join ((production ++ tuned).map declarations))
  IO.FS.writeFile ".lake/build/kuno-compiled.jsonl" ("\n".intercalate lines.toList ++ "\n")
  IO.println (s!"Checked {compared} source, compiled and hand calls across {suite.length} entries, " ++
    s!"plus {(production.map (·.trials.length)).sum} port calls and " ++
    s!"{beforeTuned - compared - (production.map (·.trials.length)).sum} compiler edge cases")
