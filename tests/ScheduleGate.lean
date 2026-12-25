import Kuno.Examples.Compilation
import Kuno.Samplers.Packing
import Kuno.Samplers.Weighted.Tables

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
  bad (parseCommand ["lower", "x", "compact+unknown"]) "unknown lowering modifier"
  let cmd ← IO.ofExcept (parseCommand ["lower", "bs", "compact+temps+fold"])
  let a ← IO.ofExcept (Kuno.Schedule.run weighted [.find "bs" "search" 0, cmd])
  let [(_, opt)] := a.plan.regions | throw (IO.userError "missing loop override")
  unless opt.reorder && opt.temps && opt.foldInputs && !a.plan.outer.temps && !a.plan.loops.foldInputs do
    throw (IO.userError "operand policy escaped the selected loop")

private def loopEntry : Entry 64 { trialShape with requests := [("More", 1)] } where
  body := .seq (.loop (.lt (.slot i) (.len a))
    (block [.op (.set x (.add (.len a) (.lit 1))), .read y "More" [.slot x],
      .op (.set i (.add (.slot i) (.lit 1)))])) (done "OK" [.slot i])
  checked := by rfl

private def checkEdits : IO Unit := do
  let change ← IO.ofExcept (Kuno.Schedule.run loopEntry [
    .find "loop" "loop" 0, .find "init" "set" 0, .find "read" "read" 0,
    .allocateAt "loop", .edit "loop" .hoist, .promote "init" "dst"])
  unless change.plan.cache == some 1 && change.plan.allocations.map Prod.fst == ["aab"] do
    throw (IO.userError "lost a cursor through guarded motion")
  for n in [0,1,3] do
    for tape in [[], [3], [3,0,9]] do
      let buf := #[Array.replicate n 0]
      let old := loopEntry.run 64 [0] tape buf
      unless old.isSome && change.entry.run 64 [0] tape buf == old do
        throw (IO.userError "hoist changed a zero-trip loop or checkpoint")
  let loop (guard : Slot trialShape) (v : Expr 64 trialShape) (dst : Slot trialShape) : Code _ :=
    .loop (.lt (.slot guard) (.len a))
      (.seq (.op (.set x v)) (.op (.set dst (.lit 2))))
  bad (Action.hoist.run (loop x (.slot i) y)) "guard"
  bad (Action.hoist.run (loop i (.slot x) y)) "depends"
  bad (Action.hoist.run (loop i (.slot y) y)) "changes"
  bad (Action.hoist.run (loop i (.slot i) x)) "changes"
  let pair (z : Slot trialShape) (value : Expr 64 trialShape) : Code _ :=
    .seq (.op (.set x (.lit 11))) (.op (.set z value))
  let killed ← IO.ofExcept (Action.dead.run (pair x (.slot i)))
  unless kind killed.out == "set" do throw (IO.userError "dead write still present")
  bad (Action.dead.run (pair x (.slot x))) "reads"
  bad (Action.dead.run (pair y (.slot i))) "different"
  bad (Action.dead.forwardPath [.left]) "destroy"
  let forward ← IO.ofExcept (Action.forward.run
    (.seq (.op (.store a (.slot i) (.len a))) (.op (.load x a (.slot i)))))
  unless (effects forward.out).loads.isEmpty && (effects forward.out).stores == [0] do
    throw (IO.userError "store forwarding failed")
  bad (Action.forward.run (.seq (.op (.store a (.slot i) (.lit 7)))
    (.op (.load x a (.slot y))))) "indices"

private def checkAllocation : IO Unit := do
  let cycle : Code trialShape := .loop (.lt (.slot i) (.lit 16))
    (.seq (.op (.set i (.slot x))) (.op (.set x (.slot y))))
  unless (liveIn cycle []).mergeSort == [0, 1, 2] do
    throw (IO.userError "back edge missed a loop-carried read")
  unless liveIn independentSets.body [] == [0] do throw (IO.userError "live-in kill failed")
  let c ← IO.ofExcept (Kuno.Schedule.run weighted [.allocate, .allocateLoops, .select])
  unless c.plan.allocations.length == 2 && c.plan.select do
    throw (IO.userError "allocation missed loop regions")
  let cfg ← IO.ofExcept (Kuno.Schedule.run weighted [.buffer 0, .writeBack,
    .propagate, .allocate, .allocateLoops])
  unless cfg.plan.buffer == some 0 && cfg.plan.writeBack && cfg.plan.guarded &&
      cfg.plan.propagate && (cfg.plan.allocate weightedSig).loan.isSome do
    throw (IO.userError "two live scalars should free two frame cells for saved registers")
  let basic ← IO.ofExcept (Kuno.Schedule.run weighted [.buffer 0, .allocate, .allocateLoops])
  unless basic.plan.cache.isSome && basic.plan.second.isNone &&
      basic.plan.allocations.all (fun (_, xs) => xs.length ≤ 1) do
    throw (IO.userError "automatic allocation stole the pointer register")
  bad (Kuno.Schedule.run weighted [.buffer 1]) "outside"
  bad (Kuno.Schedule.run weighted [.buffer 0, .buffer 0]) "already cached"
  bad (Kuno.Schedule.run weighted [.pin 1, .buffer 0, .pin 2]) "needs write-back"
  bad (Kuno.Schedule.run weighted [.find "set" "set" 0, .allocateAt "set"]) "loop"
  bad (Kuno.Schedule.run weighted [.registers 7]) "2 to 6"
  bad (Kuno.Schedule.run weighted [.registers 1]) "2 to 6"
  bad (Kuno.Schedule.run weighted [.registers 4, .pin 0, .pin 1, .pin 2, .registers 2]) "room"
  let cmd ← IO.ofExcept (parseCommand ["registers", "6"])
  let wide ← IO.ofExcept (Kuno.Schedule.run Tuned.mulShuffle
    [cmd, .pin 0, .pin 1, .pin 2, .pin 3, .pin 4, .pin 5, .buffer 0, .allocateLoops])
  let pin := wide.plan.allocate gccShuffleSig
  unless pin.loan.isSome && pin.bank.length == 4 && wide.plan.extra == [2,3,4,5] &&
      wide.plan.allocations.any (fun (_, xs) => xs.length > 2) do
    throw (IO.userError "wider allocation missed the descriptor or a loop")

-- Only the pure writes to y and the unused multiply can disappear. The
-- last two operations may still fault even though their results are dead.
private def deadTrial : Entry 64 { trialShape with requests := [("More", 1)] } where
  body := block [
    .op (.set y (.lit 42)), .op (.mulWide x y (.slot i) (.slot y)),
    .op (.set x (.lit 3)),
    .loop (.lt (.slot i) (.lit 2)) (block [
      .op (.set y (.lit 88)), .op (.set x (.add (.slot x) (.slot i))),
      .op (.set i (.add (.slot i) (.lit 1)))]),
    .read y "More" [.slot x], .op (.load y a (.slot y)),
    .op (.divRem i y (.slot x) (.slot y)), done "OK" [.slot x]]
  checked := by rfl

private def checkLoopPolicies : IO Unit := do
  let h ← IO.ofExcept (Kuno.Schedule.run loopEntry [
    .find "loop" "loop" 0, .licm "loop", .edit "loop" .nonempty, .allocate, .delay "loop"])
  unless h.plan.delayed == some "aaba" && (h.plan.entryPins trialShape).first.isNone do
    throw (IO.userError "delayed allocation lost its cursor through loop motion")
  for n in [0,1,3] do
    for tape in [[], [0], [1,2,3]] do
      let buf := #[Array.replicate n 0]
      let before := loopEntry.run 128 [0] tape buf
      unless before.isSome && h.entry.run 128 [0] tape buf == before do
        throw (IO.userError "delayed motion changed a zero-trip execution or tape request")
  let branch (v : Slot trialShape) : Code trialShape :=
    .loop (.lt (.slot i) (.len a))
      (.branch (.both (.lt (.slot v) (.len a)) (.lt (.slot i) (.lit 3)))
        (.op (.set i (.add (.slot i) (.lit 1)))) (.op (.set i (.len a))))
  let _ ← IO.ofExcept (Action.unswitch.run (branch x))
  bad (Action.unswitch.run (branch i)) "invariant"
  bad (Kuno.Schedule.run speculative [.buffers 0 0]) "distinct"
  bad (Kuno.Schedule.run speculative [.buffers 0 2]) "outside"
  bad (Kuno.Schedule.run speculative [.buffers 0 1, .pin 0]) "two scalar pins"
  bad (Kuno.Schedule.run speculative [.limit 2]) "outside"
  bad (Kuno.Schedule.run speculative [.limit 0, .limit 1]) "already cached"
  bad (parseCommand ["defaults", "fast+unrecognized", "fast"]) "modifier"
  let commands ← IO.ofExcept ([["limit", "0"], ["defaults", "fast", "fast+dest+inplace+flow+reuse"]].mapM parseCommand)
  let choice ← IO.ofExcept (Kuno.Schedule.run speculative commands)
  unless choice.plan.limit == some 0 && choice.plan.loops.dest && choice.plan.loops.inplace &&
      choice.plan.loops.flow && choice.plan.loops.reuse && !choice.plan.outer.dest do
    throw (IO.userError "instruction selection lost its allocation or regional scope")
  bad (Kuno.Schedule.run speculative [.find "scan" "loop" 0, .edit "scan" (.version 0)]) "distinct"
  bad (Kuno.Schedule.run weighted [.find "bs" "search" 0, .edit "bs" (.version 0)]) "index"
  bad (Kuno.Schedule.run weighted [.find "root" "seq" 0, .delay "root"]) "subregion"
  let localPlan ← IO.ofExcept (Kuno.Schedule.run weighted [
    .find "bs" "search" 0, .allocateAt "bs", .delay "bs", .registers 6])
  unless localPlan.plan.extra.length > 0 && localPlan.plan.allocations.isEmpty do
    throw (IO.userError "the named allocation was lost or applied twice")
  let scan ← IO.ofExcept (Kuno.Schedule.run speculative [
    .find "scan" "loop" 0, .delay "scan", .edit "scan" (.version 1),
    .ranges, .registers 6, .allocate, .buffers 0 1])
  let pin := scan.plan.allocate speculativeSig
  unless scan.plan.delayed == some "bbabbaa" && pin.hasPointer ⟨0, by decide⟩ &&
      pin.hasPointer ⟨1, by decide⟩ && !pin.hasLength ⟨0, by decide⟩ do
    throw (IO.userError "versioned scan lost a base address or reused R13 as a length")

private def checkDead : IO Unit := do
  let trimmed := (eliminate deadTrial).entry
  let kinds := (walk [] trimmed.body).map fun (_, c) => kind c
  unless kinds.count "set" == 3 && kinds.count "skip" == 3 && !kinds.contains "mulWide" &&
      ["read", "load", "divRem"].all kinds.contains do
    throw (IO.userError s!"unexpected dead scalar elimination {kinds}")
  for j in [0,1,2] do
    for tape in [[], [0], [1], [2]] do
      let before := deadTrial.run 64 [j] tape #[#[0, 7]]
      unless before.isSome && trimmed.run 64 [j] tape #[#[0, 7]] == before do
        throw (IO.userError "pruning changed a checkpoint, loop result or fault")
  let oneArm : Code trialShape := .seq (.op (.mulWide x y (.slot i) (.lit 3)))
    (.branch (.eq (.slot i) (.lit 0)) (done "OK" [.lit 0]) (done "OK" [.slot y]))
  unless (walk [] (prune oneArm [])).any (fun (_, c) => kind c == "mulWide") do
    throw (IO.userError "dropped an output used by one arm")

-- x conflicts with i and y in its first lifetime. In the second it
-- can use y's cell directly, eliminating the last copy.
private def lifetimes : Entry 64 trialShape where
  body := block [.op (.set x (.lit 8)), .op (.set y (.add (.slot i) (.slot x))),
    .op (.set y (.add (.slot y) (.slot x))), .op (.set x (.slot y)), done "OK" [.slot x]]
  checked := by rfl

private def checkColoredRuns {g : Shape} (f : Entry 64 g) : IO Unit := do
  for split in [false, true] do
    let checked := eliminate f (some ⟨[0,1,2], split⟩)
    unless checked.applied do throw (IO.userError "coloring silently fell back")
    let target := checked.entry
    for j in [0,1,2] do
      for tape in [[], [0], [1], [2]] do
        let want := f.run 128 [j] tape #[#[0, 7]]
        unless want.isSome && target.run 128 [j] tape #[#[0, 7]] == want do
          throw (IO.userError "coloring changed a checkpoint, loop result or fault")

private def checkColor : IO Unit := do
  bad (Recipe.script { entry := "test", name := "bad", steps := [["split"]] }) "scratch"
  bad (Kuno.Schedule.run lifetimes [.color false, .color true]) "choose just one"
  let conflict : Homes trialShape := fun _ => i
  if (place none lifetimes.body [] conflict).2 then
    throw (IO.userError "a write clobbering a live input passed the allocator check")
  let opts : Script := [.registers 3, .pin 0, .pin 1, .pin 2]
  let base ← IO.ofExcept (Kuno.Schedule.run lifetimes opts)
  let trimmed ← IO.ofExcept (Kuno.Schedule.run lifetimes (opts ++ [.trim]))
  unless base.scratch.1.extra == [2] && trimmed.scratch.1.extra.isEmpty &&
      (trimmed.scratchCode "test").length < (base.scratchCode "test").length do
    throw (IO.userError "an unprofitable callee-saved register was retained")
  let global ← IO.ofExcept (Kuno.Schedule.run lifetimes (opts ++ [.color false, .trim]))
  let localPlan ← IO.ofExcept (Kuno.Schedule.run lifetimes (opts ++ [.color true, .trim]))
  unless (localPlan.code "test") == (base.code "test") && localPlan.scratch.1.extra.isEmpty &&
      (localPlan.scratchCode "test").length < (global.scratchCode "test").length do
    throw (IO.userError "lost a lifetime split, dead register save or exact frame guarantee")
  checkColoredRuns lifetimes
  checkColoredRuns deadTrial
  checkColoredRuns repeatLoad

private def checkSamplerRecipe : IO Unit := do
  for (cmd, mode) in [("samples", Compiler.Analysis.sample), ("paired", .paired)] do
    let r : Recipe := {
      entry := "test", name := "test", steps := [[cmd], ["defaults", "fast+draw", "compact+draw+safe"]]}
    let a ← IO.ofExcept (r.script >>= Kuno.Schedule.run gccShuffle)
    unless a.plan.analysis == mode && a.plan.ranges && a.plan.propagate && a.plan.guarded &&
        a.plan.outer.draw && !a.plan.outer.safe && a.plan.loops.draw && a.plan.loops.safe do
      throw (IO.userError "lost a sampler analysis or region setting")
  bad (parseCommand ["defaults", "fast+draw", "fast+unsafe"]) "unknown lowering modifier"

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

private def checkWeighted : IO Unit := do
  let a := (#[2,2,8] : Array (Word 64))
  let factor := Schedule.Weighted.common a 12
  let ok ← IO.ofExcept (Schedule.Weighted.select a 12 factor 6 .buffered [.pin 0])
  unless ok.count == 6 && ok.store.mem[0] == #[0,2,2,2,3,3] do
    throw (IO.userError "wrong compressed inverse")
  let args := [ok.store.slot[0], ok.store.slot[1]]
  let some r := ok.artifact.entry.run 32 args [0,1] ok.store.mem.toArray
    | throw (IO.userError "compressed draw timeout")
  unless r.control == .done "Index" [0] && r.cursor == 2 do
    throw (IO.userError "scheduled inverse lost a retry")
  bad (Schedule.Weighted.select a 12 0 6 .buffered []) "factor"
  bad (Schedule.Weighted.select a 12 factor 5 .buffered []) "limit"
  bad (Schedule.Weighted.select #[6,3] 12 3 4 .freshIndex []) "decreasing"
  bad (Schedule.Weighted.select #[3,13] 12 3 4 .freshIndex []) "prefix"
  bad (Schedule.Weighted.select #[2,6] 12 3 4 .freshIndex []) "factor"
  bad (Schedule.Weighted.select #[3,6] 12 3 4 .buffered []) "threshold"
  let fresh ← IO.ofExcept (Schedule.Weighted.select #[3,6] 12 3 4 .freshIndex [])
  unless fresh.store.mem[0] == #[0,1,2,2] do throw (IO.userError "lost fresh optimization")

namespace Combined
open Kuno.Sampling.Examples (pair64 dependent bitRun bitKernel)
open scoped Kuno.Sampling Kuno.Lang.Slots

kuno sampler small given 64 returns Pair(Word, Word) where
  var x y
  x ← uniform(2)
  y ← uniform(4)
  return Pair(x, y)

-- Register an existing theorem without writing a matcher. Only its
-- declared frame may be used by the surrounding continuation.
private def packExact (w : Nat) (fit : 2 * 4 < 2 ^ w) (kept : Sampling.Slots small.shape) :
    Sampling.Schedule.Rule small.shape :=
  Sampling.Schedule.Rule.ofProof .adjacent
    (Sampling.Fusion.separate i%0 i%1 2 (.lit 4) : Sampling.Cmd w _)
    (Sampling.Fusion.pack i%0 i%1 2 4) kept
    (Sampling.Fusion.packed _ _ (by decide) (by decide) fit)

private def extend (rules : List (String × Sampling.Schedule.Rule small.shape)) :
    Except String Bool := do
  let json ← Lean.Json.parse r#"{"sampling":[["find","p","draw","x"],["apply","p","ticket"]],
    "machine":[["allocate"]],"fallback":"Empty"}"#
  let r ← Sampling.Recipe.ofJson small.names json rules
  let a ← r.run small
  return a.sampling.target.body ==
    (Sampling.Fusion.pack i%0 i%1 2 4).append (.done "Pair" [v%0,v%1])

-- Inline recipes and an independently checked plan agree on the source edits.
private def inlineBits := bitRun.compile {
  sampling := [.find "l" .loop, .batch "l", .batch "l"]
  fallback := some "Empty"
  machine := [.allocate] }

#guard inlineBits.sampling.target.body == bitKernel.sampling.target.body

private def bits (raw : String) : Except String Bool := do
  let r ← Sampling.Recipe.ofJson bitRun.names (← Lean.Json.parse raw)
  let a ← r.run bitRun
  return a.sampling.target.body == bitKernel.sampling.target.body

kuno sampler uncertain (m : Word) given 64 returns Pair(Word, Word) scratch 2 where
  var x y
  x ← uniform(2)
  y ← uniform(m)
  return Pair(x, y)

-- A loop that can take the back edge without a read needs a custom proof.
-- The other branch may also exit directly without reading.
private def gate (skip : Stmt 64 small.shape) :=
  let p : Test 64 small.shape := .eq v%0 (.lit 0)
  Sampling.Lowering.responsive (.loop p (.branch p (.read i%0 "Empty" []) skip))

#guard !gate (.op .skip)
#guard gate (.op (.ret "Pair" [v%0,v%1]))

def check : IO Unit := do
  let full := packExact 64 (by decide) Finset.univ
  unless (← IO.ofExcept (extend [("ticket", full)])) do
    throw (IO.userError "registered rule emitted the wrong body")
  bad (extend []) "unknown or ambiguous"
  bad (extend [("ticket", full), ("ticket", full)]) "unknown or ambiguous"
  bad (extend [("ticket", packExact 64 (by decide) {i%0})]) "discard a live output"
  bad (extend [("ticket", packExact 4 (by decide) Finset.univ)]) "different word width"
  let good := bits r#"{"sampling":[["find","store","store","xs"],["find","b","loop"],
    ["batch","b"],["batch","b"]],"machine":[["find","b","loop"],["allocate","b"],
    ["samples"],["split"]],"fallback":"Empty","scratch":true}"#
  unless (← IO.ofExcept good) do throw (IO.userError "JSON and typed schedules disagree")
  bad (bits r#"{"sampling":[],"machine":[]}"#) "lowering"
  bad (bits r#"{"sampling":[],"machine":[],"fallbak":"Empty"}"#) "unknown recipe field"
  bad (bits r#"{"sampling":[["find","bad","draw","z"]],"machine":[]}"#) "sampling step 0"
  bad (bits r#"{"sampling":[["find","bad","loop"],["pack","bad"]],"machine":[]}"#)
    "sampling step 1"
  bad (bits r#"{"sampling":[],"machine":[["split"]],"fallback":"Empty"}"#) "scratch contract"
  bad (bits r#"{"sampling":[],"machine":[["allocate","missing"]],"fallback":"Empty"}"#)
    "machine: step 0"
  bad (bits r#"{"sampling":[],"machine":[["bad-policy"]],"fallback":"Empty"}"#) "machine step 0"
  let pending : Sampling.Recipe uncertain.shape :=
    { sampling := [.find "x" (.draw uncertain.slots.x), .fuse "x" 4], fallback := some "Empty" }
  bad (pending.run uncertain) "sampling step 1"
  let badSwap : Sampling.Recipe dependent.shape :=
    { sampling := [.find "x" (.draw dependent.slots.x), .swap "x"], fallback := some "Empty" }
  bad (badSwap.run pair64) "second bound depends"
  IO.println "Combined recipes checked for names, extensions, open proofs, scratch use and progress"

end Combined

def main : IO Unit := do
  Combined.check
  checkCursors
  checkLegality
  checkEdits
  checkAllocation
  checkLoopPolicies
  checkDead
  checkColor
  checkSamplerRecipe
  checkLaw
  checkWeighted
  IO.println "Schedules checked: cursors, data flow, allocation, lifetime splitting, dead writes, motion, faults, packing and table compression"
