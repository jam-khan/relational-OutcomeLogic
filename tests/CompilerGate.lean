import CompilerTests
import Kuno.Examples.Compilation

open CompilerTests
open Kuno.Lang Kuno.Lang.Programs Kuno.Compiler
open Kraken.X64 Kraken.X64.Parser

set_option maxHeartbeats 8000000
set_option maxRecDepth 4000

namespace Lowered
open scoped Kuno.Sampling
open Kuno.Sampling.Examples (shufflePrefix zeros bitRun twoBits fourBits pairKernel bitKernel)
open Kuno.Sampling (Artifact Recipe Names)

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

private def replay {g : Shape} {p : Kuno.Sampling.Program 64 g} {fallback : Option String}
    {scratch : Bool} (name : String) (a : Artifact p fallback scratch) (c : Trial) :=
  checkCompiled (kernel name a.lowered []) c a.selected.1 a.selected.2 scratch

private def checkScheduled (k : Nat) (run : Trial → Except String (Result 64)) : IO Nat := do
  -- Hit every decoded rank, both sides of each cutoff, and empty/rejected tapes.
  let ranks := (List.range (3*k)).map fun i => ((2*i+1) * 2^63 / (3*k)).toUInt64
  let cases := tapes ++ ranks.flatMap fun x => [[x], [0,x], [x,0,top], [x,top]]
  for xs in cases do
    let actual ← IO.ofExcept (run {args := [], tape := xs})
    let expected := scheduledReply k (xs.map (·.toBitVec.toFin))
    unless actual == expected do
      throw (IO.userError s!"factor {k} tape {xs}: got {repr actual}, expected {repr expected}")
  return cases.length

-- The power-of-two tickets read the leading bits in order. This oracle
-- never constructs a product ticket or runs a Kuno command.
private def bitReply (width : Nat) (xs buf : List UInt64) : Result 64 := Id.run do
  let mut mem := (buf.map UInt64.toBitVec).toArray
  let mut used := 0
  for i in [:buf.length] do
    let some word := xs[i / width]? | return ⟨.need "Empty" [], #[mem], used⟩
    let bit := word.toNat / 2^(63 - i % width) % 2
    used := i / width + 1
    mem := mem.set! i (.ofNat 64 bit)
    if bit == 0 then return ⟨.done "Count" [.ofNat 64 (i+1)], #[mem], used⟩
  return ⟨.done "Count" [.ofNat 64 buf.length], #[mem], used⟩

private def checkBits (width : Nat) (run : Trial → Except String (Result 64)) : IO Nat := do
  let ranks := (List.range (2^width)).map fun i => (i * 2^(64-width)).toUInt64
  let cases := [[]] ++ ranks.flatMap fun x => [[x], [top, x]]
  let sizes := [0, 1, width - 1, width, width + 1, 2 * width, 2 * width + 1] |>.eraseDups
  for n in sizes do
    let buf := (List.range n).map fun i => (9 + i).toUInt64
    for xs in cases do
      let actual ← IO.ofExcept (run {args := [], tape := xs, buffers := [buf]})
      let expected := bitReply width xs buf
      unless actual == expected do
        throw (IO.userError s!"{width} bits, size {n}, tape {xs}: {repr actual} vs {repr expected}")
  return sizes.length * cases.length

-- Enumerate the 16 equally likely bit strings for a four-cell buffer.
-- Put the same bits at the head of each schedule's words. Each program
-- gets its own tape, and all three must produce the same public reply.
private def checkFour : IO Unit := do
  let codes := [(1, kernel "bits_one" (bitRun.lower (some "Empty")) []),
    (2, kernel "bits_two" (twoBits.target.lower (some "Empty")) []),
    (4, kernel "bits_four" (fourBits.target.lower (some "Empty")) [])]
  let buf := [9, 10, 11, 12]
  let mut totals := #[]
  for (width, code) in codes do
    let mut words := 0
    for rank in [:16] do
      let tape := (List.range (4 / width)).map fun i =>
        ((rank / 2^(4 - (i+1)*width) % 2^width) * 2^(64-width)).toUInt64
      let actual ← IO.ofExcept (checkCompiled code {args := [], tape, buffers := [buf]})
      let expected := bitReply 4 [(rank * 2^60).toUInt64] buf
      unless actual.closed == expected.closed do
        throw (IO.userError s!"{width} bits, rank {rank}: {repr actual} vs {repr expected}")
      words := words + actual.cursor
    totals := totals.push words
  unless totals == #[30,20,16] do throw (IO.userError s!"unexpected word totals {totals}")
  IO.println s!"Four cells, 16 bit strings in Kraken, source/pair/four word totals {totals}"

-- A 64-bit version of the adaptive pair loop. The next guard consumes
-- the previous y before the decoder can reuse any private slots.
kuno sampler collect64 (xs : RWBuffer) given 64
  returns Count(Word)
  scratch 2
where
  var i x y
  i := 0
  y := 1
  while i < len(xs) && y != 0 do
    x ← uniform(3)
    y ← uniform(x + 1)
    xs[i] := x + x + x + y
    i := i + 1
  return Count(i)

private def recycled := collect64.optimize [.find "l" .loop, .recycle "l" 5]

-- Two visits, with arbitrary private rejections between them.
private def recycleReply (xs : Tape 64) : Result 64 := Id.run do
  let mut buf : Array (Word 64) := #[9,8]
  let empty := fun m n => (⟨.need "Empty" [], #[m], n⟩ : Result 64)
  let (rank, n) := Kuno.scan 15 0 xs
  let some i := rank | return empty buf n
  let x := i / 5
  let (y, m) := Kuno.scan (x+1) n (xs.drop n)
  let some j := y | return empty buf m
  buf := buf.set! 0 (.ofNat 64 (x*3+j))
  if j == 0 then return ⟨.done "Count" [1], #[buf], m⟩
  let (second, l) := if i%5 < 3 then (some (i%5), m) else Kuno.scan 3 m (xs.drop m)
  let some u := second | return empty buf l
  let (last, q) := Kuno.scan (u+1) l (xs.drop l)
  let some v := last | return empty buf q
  return ⟨.done "Count" [2], #[buf.set! 1 (.ofNat 64 (u*3+v))], q⟩

private def checkRecycling : IO Unit := do
  let code := kernel "recycle" (recycled.target.lower (some "Empty")) []
  let ranks := (List.range 15).map fun i => ((2*i+1) * 2^63 / 15).toUInt64
  let cases := tapes ++ ranks.flatMap fun i =>
    [[i],[i,1],[i,top],[i,top,0],[i,top,1],[i,top,top,1],[i,top,0,top,1],[0,i,top,1,top]]
  for xs in cases do
    let actual ← IO.ofExcept (checkCompiled code {args := [], tape := xs, buffers := [[9,8]]})
    let expected := recycleReply (xs.map (·.toBitVec.toFin))
    unless actual == expected do
      throw (IO.userError s!"recycle {xs}: got {repr actual} vs {repr expected}")
  IO.println s!"Checked {cases.length} generated recycling calls against a two-visit oracle"

-- A data-only entry point for recipe experiments. The host picks the source
-- and test inputs. The proposal cannot replace the reference or supply proofs.
open Lean (Json toJson) in
private def exportRecipe {g : Shape} (name : String) (p : Kuno.Sampling.Program 64 g)
    (names : Names g) (buffers : List (List UInt64)) (json : Json) : IO Unit := do
  let recipe ← IO.ofExcept (Recipe.ofJson names json)
  let a ← IO.ofExcept (recipe.run p)
  let k := kernel name a.lowered []
  let prog := a.code (symbol k)
  let _ ← IO.ofExcept (checkedLayout prog)
  for xs in tapes do
    let _ ← IO.ofExcept (replay name a {args := [], tape := xs, buffers})
  IO.println (Json.compress (Json.mkObj [
    ("entry", toJson name), ("symbol", toJson (symbol k)), ("scratch", toJson recipe.scratch),
    ("responsive", toJson (Kuno.Sampling.Lowering.responsive a.lowered.body)),
    ("slots", toJson k.shape.slots), ("budget", toJson (budget k.entry.body)),
    ("cases", toJson tapes.length), ("assembly", toJson (toATT prog))]))

def runRecipe (name : String) : IO Unit := do
  let json ← IO.ofExcept (Lean.Json.parse (← (← IO.getStdin).readToEnd))
  match name with
  | "bits" => exportRecipe name bitRun bitRun.names [[9,8,7,6,5]] json
  | "collect" => exportRecipe name collect64 collect64.names [[9,8]] json
  | "pair" =>
    exportRecipe name Kuno.Sampling.Examples.pair64 Kuno.Sampling.Examples.dependent.names [] json
  | _ => throw (IO.userError "expected bits, collect or pair")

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
  let plain := fun {g : Shape} (name : String) (entry : Entry 64 g) (c : Trial) =>
    checkCompiled (kernel name entry []) c
  let f ← checkScheduled 5 (plain "pair_5" (Kuno.Sampling.Examples.five.target.lower (some "Empty")))
  let g ← checkScheduled 6 (plain "pair_6" (Kuno.Sampling.Examples.six.target.lower (some "Empty")))
  IO.println s!"Checked {f+g} generated fusion calls in Kraken against a finite-tape oracle"
  let h ← checkBits 2 (plain "bits_2" (twoBits.target.lower (some "Empty")))
  let i ← checkBits 4 (plain "bits_4" (fourBits.target.lower (some "Empty")))
  IO.println s!"Checked {h+i} generated loop calls in Kraken against a bit-by-bit oracle"
  let j ← checkScheduled 5 (replay "pair_full" pairKernel)
  let k ← checkBits 4 (replay "bits_scratch" bitKernel)
  IO.println s!"Checked combined recipes in Kraken on {j} full-frame and {k} scratch calls"
  checkFour
  checkRecycling

end Lowered

def main (args : List String) : IO Unit := do
  if let ["--recipe", name] := args then return ← Lowered.runRecipe name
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
