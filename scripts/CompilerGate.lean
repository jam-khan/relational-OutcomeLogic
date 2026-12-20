import Kuno.Schedule.Recipe
import Kuno.Schedule.Pack
import Kuno.Lang.Alias
import Kuno.Lang.Tuned
import Kuno.Lang.ShuffleLoop
import Kuno.Lang.Subset.Bitmap
import Kuno.Lang.Transfer
import Kuno.X64.Program
import Kuno.X64.Vector
import Kraken.X64.PrintATT

/-! Differential execution with independent hand translations. The extra
assembly file uses `tape_end` from the three proved hand kernels. -/

open Kuno.Lang Kuno.Lang.Programs Kuno.Compiler
open Kraken.X64 Kraken.X64.Parser

set_option maxHeartbeats 8000000
set_option maxRecDepth 4000

private def hand : Program := Kuno.X64.kernels ++ include_x64 "scripts/KunoReference.S"

private structure Trial where
  args : List UInt64
  tape : List UInt64 := []
  buffers : List (List UInt64) := []
  deriving Repr

private structure Kernel where
  name : String
  shape : Shape
  entry : Entry 64 shape
  trials : List Trial

private def kernel {g : Shape} (name : String) (entry : Entry 64 g) (ts : List Trial) : Kernel :=
  ⟨name, g, entry, ts⟩

private def top : UInt64 := 0xffffffffffffffff
private def tapes : List (List UInt64) :=
  [[], [0], [1], [top], [0, top], [2, 2], [0, 0, 0], [0, 0], [1, 2, 3], [0, 5, 17], [0, 8],
    [top/2], [top/2+1], [top, 1, top], List.replicate 31 0 ++ [top]]

private def threshold (n : UInt64) := (0 - n) % n

private def draws (args : List (List UInt64)) :=
  args.flatMap fun a => tapes.map fun t => {args := a, tape := t : Trial}

private def suite : List Kernel :=
  let ns : List UInt64 := [1, 3, 10, 2^32-1, 2^63+1, top]
  let pairs : List (UInt64 × UInt64) := [(3, 2), (3, 3), (2^31+1, 2^32-1)]
  let binary := draws (pairs.map fun (a, b) => [a, b])
  let unary := draws (ns.map fun n => [n, threshold n])
  let tables := fun data => (List.range 8).map fun i =>
    {args := [i.toUInt64], buffers := [data] : Trial}
  [kernel "mul" (mul 64) unary, kernel "mod" (mod 64) unary,
   kernel "batch" (batch 64) (draws (pairs.map fun (a, b) => [a, b, threshold (a*b)])),
   kernel "geo" geo (draws [[]]),
   kernel "recycle" (recycle 64) ([1, 2, 7, 14, top].flatMap fun m =>
     [1, 3, 4, 17, top].flatMap fun n =>
       [0, m/2, m-1, min 10 (m-1)].eraseDups.map fun u => {args := [u, m, n]}),
   kernel "cdf" cdf (tables [2, 0, 3, 1] ++ tables []),
   kernel "search" search (tables [2, 2, 5, 6] ++ tables []),
   kernel "alias" aliasTable ([0, 1, 2, 3, top, 2^32].map fun x =>
     {args := [1, x], buffers := [[0, 1, 2^32, 0]]}),
   kernel "dice" dice ([0, 1, 7, top, top/2].flatMap fun x =>
     [1, 3, 10, (2:UInt64)^63].map fun n => {args := [x, n]}),
   kernel "shuffle" (shuffle 64) ({args := [0], buffers := [[]]} ::
     ([ [0, 1, top] ] ++ tapes).map fun t => {args := [3], tape := t, buffers := [[1, 2, 3]]}),
   kernel "below" (below 64) (draws (ns.map fun n => [n])),
   kernel "rank" (rank 64) binary, kernel "fused" (fused 64) binary,
   kernel "separate" (separate 64) binary, kernel "second" (second 64) binary]

private def proposed (q p : List UInt64) : List Trial :=
  let recovery := (q.zip p).foldl (fun r (a,b) => r + (b.toNat - a.toNat)) 0
  (List.range q.length).flatMap fun i =>
    (List.range (q.getD i 0).toNat).flatMap fun u =>
      (List.range (max 1 recovery)).map fun v =>
        {args := [i.toUInt64, u.toUInt64, v.toUInt64], buffers := [q,p]}

/-- The exact same cases feed the pinned library runners in check-ports.py. -/
private def production : List Kernel :=
  let bounds := [1, 2, 3, 10, (2:UInt64)^32, top/2 + 2, top]
  let stream := (List.range 24).map fun i => (i.toUInt64+1) * 11400714819323198485
  let tables : List (UInt64 × List UInt64) :=
    [(1, []), (6, [2,2,5]), (6, [0,2,2,6]), (top/2+2, [0,1,1]), (top, [top-1])]
  [kernel "gcc_bound" gccBound (draws (bounds.map fun n => [n])),
   kernel "gcc_pair" gccPair (draws [[1,1], [2,3], [3,4], [1000,999], [2^31+1,2^32-1]]),
   kernel "gcc_shuffle" gccShuffle ([0,1,2,3,4,5,8,9,16,31].flatMap fun n =>
     [[], [0], [1], [0, top, 1], stream.take 3, stream, [0,0] ++ stream].map fun tape =>
       {args := [1], tape, buffers := [(List.range n).map Nat.toUInt64]}),
   kernel "weighted" weighted (tables.flatMap fun (n, xs) =>
     tapes.map fun tape => {args := [n, threshold n], tape, buffers := [xs]}),
   kernel "speculative" speculative (
     proposed [4,0,0] [2,1,1] ++ proposed [1,3,2] [2,0,4] ++ proposed [0,2,2] [0,2,2] ++
     [{args := [0,top-1,top-1], buffers := [[top,0],[0,top]]},
      {args := [0,0,0], buffers := [[0,1],[1,0]]},
      {args := [0,1,1], buffers := [[2,0],[1,1]]}])]

-- Invalid intervals have no corresponding library call. Reject them before a read.
#guard (gccBound.run 32 [0] [1]).map Result.control == some (.done "Invalid" [])
#guard (gccPair.run 32 [0, 3] [1]).map Result.control == some (.done "Invalid" [])
#guard (gccPair.run 32 [2^32, 2^32] [1]).map Result.control == some (.done "Invalid" [])

/-- The extra sampler suite has a separate catalog. Keep the original
comparison and all past schedule searches on their original inputs. -/
private def transfer : List Kernel :=
  let mix := (List.range 32).map fun i => (i.toUInt64+1) * 11400714819323198485
  let cuts := [[], [0], [top], [0,0,top], [top,1,top,0], mix.take 5, mix]
  let trials := fun args buffers => cuts.map fun tape => {args, tape, buffers : Trial}
  let empty := List.replicate 8 top
  [kernel "debias" Transfer.debias (trials [2^63] [] ++ trials [2^60] [] ++
      [{args := [0], tape := [0,top]}]),
   kernel "disk" Transfer.disk (trials [] [] ++
      [{args := [], tape := [top,top,0]}, {args := [], tape := [2147483647]}]),
   kernel "ruin" Transfer.ruin (trials [3,6,12] [] ++
      [{args := [0,3,2]}, {args := [4,3,1]}, {args := [3,3,2]}, {args := [1,3,0]}]),
   kernel "dropout" Transfer.dropout (trials [2^63] [empty] ++
      [{args := [0], tape := mix, buffers := [empty]}, {args := [top], buffers := [[]]}]),
   kernel "rounding" Transfer.rounding (trials [] [[0,1,2^32-1,2^32,top,top/2,4,5],empty] ++
      [{args := [], buffers := [[],[]]}, {args := [], buffers := [[1],[]]}]),
   kernel "reservoir" Transfer.reservoir (trials [9] [[top,top,top]] ++
      [{args := [1], buffers := [[1,2]]}, {args := [0], buffers := [[]]},
       {args := [2], buffers := [[top,top]]}, {args := [4], tape := mix, buffers := [[]]}]),
   kernel "urn" Transfer.urn (trials [11,5,7] [] ++ trials [top/2+2,top/2,3] [] ++
      [{args := [0,0,0]}, {args := [1,0,2]}, {args := [1,2,1]}]),
   kernel "walk" Transfer.walk (trials [0,6] [[0,3,5,6],[1,2,0,0,1,0]] ++
      [{args := [0,1], buffers := [[0,0],[]]}, {args := [0,1], buffers := [[0,1],[]]},
       {args := [1,1], buffers := [[0,0],[]]}, {args := [0,1], buffers := [[],[]]},
       {args := [0,0], buffers := [[],[]]}]),
   kernel "bootstrap" Transfer.bootstrap (trials [7] [[0,top,3,4,9]] ++
      [{args := [0], buffers := [[0]]}, {args := [4], buffers := [[]]},
       {args := [3], tape := [0,0,0], buffers := [[top]]}]),
   kernel "systematic" Transfer.systematic (trials [3] [[0,4,4,7,24],empty] ++
      [{args := [0], buffers := [[],[]]}, {args := [2], tape := mix, buffers := [[],[]]},
       {args := [3], tape := mix, buffers := [[2],empty]}])]

-- Fixed paths for disassembly and cycle models, separate from the gate vectors.
private def transferProbe (name : String) : Trial :=
  let xs := (List.range 64).map fun i => (i.toUInt64+9) * 11400714819323198485
  let out := List.replicate 16 top
  match name with
  | "debias" => {args := [2^62], tape := [top, top, 0, top]}
  | "disk" => {args := [], tape := [top,top,1]}
  | "ruin" => {args := [4,8,16], tape := xs}
  | "dropout" => {args := [2^63], tape := xs, buffers := [out]}
  | "rounding" => {args := [], tape := xs.drop 16, buffers := [xs.take 16, out]}
  | "reservoir" => {args := [20], tape := xs, buffers := [out.take 4]}
  | "urn" => {args := [32,12,16], tape := xs}
  | "walk" => {args := [1,16], tape := xs, buffers := [[0,2,5,6],[1,2,2,0,1,0]]}
  | "bootstrap" => {args := [16], tape := xs, buffers := [xs.drop 16]}
  | _ => {args := [5], tape := xs, buffers := [[0,15,24,24,47,50,73,80],out]}

/-- On rejection the decision ticket is either 2 or 3. Reusing the high bit
always picks the last token. Re-indexing the surviving interval reaches both. -/
private def reuse (recovery : Nat → Nat) := (List.range 4).map fun u => do
  let r ← speculative.run 32 [0, .ofNat 64 u, .ofNat 64 (recovery u)] []
    #[#[4, 0, 0], #[2, 1, 1]]
  let .done _ [y] := r.control | none
  return y.toNat

#guard reuse (· / 2) == [some 0, some 0, some 2, some 2]
#guard reuse (· - 2) == [some 0, some 0, some 1, some 2]

private def cdf (q p : List UInt64) : List UInt64 :=
  ((q.zip p).map fun (a,b) => (b.toNat - a.toNat).toUInt64).scanl (· + ·) 0 |>.drop 1

-- The reference sees the original buffers. For residual reuse compare each
-- (x,u) with the reference at exactly the corresponding offset, once.
private structure Comparison where
  original : Kernel
  tuned : Kernel

private def compareWith {g : Shape} (k : Kernel) (name : String) (entry : Entry 64 g)
    (prepare : Trial → Option Trial) : Comparison :=
  let cases := k.trials.filterMap fun c => (prepare c).map fun d => (c,d)
  ⟨{k with trials := cases.map Prod.fst}, kernel name entry (cases.map Prod.snd)⟩

private def tuning : List Comparison := production.flatMap fun k =>
  match k.name with
  | "gcc_bound" => [compareWith k "cached_bound" Tuned.cachedBound fun c =>
      some {c with args := c.args ++ [threshold (c.args.getD 0 0)]}]
  | "gcc_pair" => [compareWith k "mul_pair" Tuned.mulPair some]
  | "gcc_shuffle" => [compareWith k "mul_shuffle" Tuned.mulShuffle some]
  | "weighted" => [compareWith k "inverse" Tuned.inverse fun c => do
      let [bounds] := c.buffers | none
      let n := (c.args.getD 0 0).toNat
      guard (n ≤ 4096)
      let table := (List.range n).map fun u => (bounds.takeWhile (· ≤ u.toUInt64)).length.toUInt64
      return {c with buffers := [table]}]
  | "speculative" => [false, true].map fun recycle =>
      compareWith k (if recycle then "spec_reuse" else "spec_cdf") (Tuned.prepared recycle) fun c => do
        let [q,p] := c.buffers | none
        let [x,u,v] := c.args | none
        if recycle then
          guard (v.toNat == u.toNat - (p.getD x.toNat 0).toNat)
        return {c with args := if recycle then [x,u] else c.args, buffers := [q,p,cdf q p]}
  | _ => []

private def tuned := tuning.map Comparison.tuned

-- Fixed first counterexamples, in ascending input order within each case.
-- Omitting the cut accepts zero before the first legal sample.
#guard (Tuned.cachedBound.run 32 [3, 1] [0]).map Result.control == some (.need "Restart" [])
#guard (Tuned.cachedBound.run 32 [3, 0] [0]).map Result.control == some (.done "Sample" [0])

-- The first accepted rank 1 for (2,3) uses the low half for the second
-- lane. Scaling the original word by 3 again would give zero.
private def firstOne : Nat := (2^64 + 4 + 5) / 6
#guard firstOne * 3 / 2^64 == 0
#guard (Tuned.mulPair.run 32 [2,3] [⟨firstOne, by decide⟩]).map Result.control ==
  some (.done "Pair" [0,1])
#guard (Tuned.mulPair.run 32 [2^32,2^32] [1]).map Result.control == some (.done "Invalid" [])

-- The first legal draw for three rows touches position zero twice.
-- Swapping in the other order would yield [1,2,0].
#guard (Tuned.mulShuffle.run 64 [1] [1] #[#[0,1,2]]).map Result.memory == some #[#[2,0,1]]

-- Ticket zero skips the first, zero-weight bucket. A non-strict CDF search
-- would wrongly select it. Prefixes [0,2] and total 3 yield this inverse.
#guard (Tuned.inverse.run 32 [3,1] [1] #[#[1,1,2]]).map Result.control ==
  some (.done "Index" [1])

-- The first rejected decision on [4,0,0] -> [2,1,1] has offset zero.
#guard ((Tuned.prepared true).run 64 [0,2] [] #[#[4,0,0], #[2,1,1], #[0,1,2]]).map
  Result.control == some (.done "Recovered" [1])

-- Two proposals can reject. Either local interval is too small to recycle.
#guard ((Tuned.prepared true).run 32 [0, 0] [] #[#[1,1,0,0], #[0,0,1,1], #[0,0,1,2]]).map
  Result.control == some (.done "Invalid" [])

-- Multiple rejecting proposals. A local offset would always recover token 2.
#guard (Tuned.rankedSpec.run 64 [1,0] []
  #[#[1,1,0,0], #[0,0,1,1], #[0,0,1,2], #[0,1,2,2]]).map Result.control ==
    some (.done "Recovered" [3])

-- Matching thresholds preserve the cursor distribution, but not replay.
#guard (weighted.run 64 [12,4] [3074457345618258603] #[#[2,2,8]]).map Result.control ==
  some (.done "Index" [2])
#guard (Tuned.inverse.run 64 [6,4] [3074457345618258603] #[#[0,2,2,2,3,3]]).map Result.control ==
  some (.need "Restart" [])

private def rankedKernel : Kernel :=
  let tables : List (List UInt64 × List UInt64) :=
    [([4,0,0], [2,1,1]), ([1,1,0,0], [0,0,1,1]), ([3,1,4,0,0], [0,2,1,2,3]),
     ([0,2,2], [0,2,2])]
  let ts := tables.flatMap fun (q,p) => (List.range q.length).flatMap fun x =>
    (List.range ((q.getD x 0).toNat + 1)).map fun u =>
      {args := [x.toUInt64,u.toUInt64], buffers := [q,p,cdf q p,0 :: (cdf p q).dropLast] : Trial}
  kernel "ranked" Tuned.rankedSpec (ts ++
    [{args := [0,top-1], buffers := [[top,0],[0,top],[0,top],[0,top]]}])

private def symbol (k : Kernel) := "kuno_gen_" ++ k.name
private def kernelCode (k : Kernel) := compile (symbol k) k.entry

private def work : UInt64 := 0x2000
private def src : UInt64 := 0x4000
private def buf (i : Nat) : UInt64 := 0x6000 + 0x1000 * i.toUInt64
private def sp : UInt64 := 0x18008
private def ra : UInt64 := 0x3210

private def words (m : DataMem) (a : UInt64) (xs : List UInt64) :=
  Mem.storeBytes m a.toBitVec (xs.flatMap UInt64.toBytes)

private def inputs (c : Trial) : DataMem := Id.run do
  let mut m := words (words ∅ sp [ra]) src c.tape
  for xs in c.buffers, i in [:c.buffers.length] do m := words m (buf i) xs
  return m

private def caller (m : DataMem) (args : List UInt64) : MachineData :=
  { dmem := m, regs := {
    rsp := sp, rdi := args.getD 0 0, rsi := args.getD 1 0, rdx := args.getD 2 0,
    rcx := args.getD 3 0, r8 := args.getD 4 0, r9 := 123, r10 := 456,
    rbx := 11, rbp := 12, r12 := 13, r13 := 14, r14 := 15, r15 := 16 } }

/-- Use a nonuniform instruction layout and check the same two layout
hypotheses used in the theorem before executing the generated code. -/
private def checkedLayout (p : Program) : Except String (Kraken.WellFormedLayout p) := do
  letI base : Kraken.Layout p := {
    start := 0x200000
    instrSize := fun i => i % 7 + 1
    instrSize_pos := fun _ => Nat.succ_pos _
    alignSize := fun _ => 0 }
  if labels : (Kraken.Program.labels p).Nodup then
    if fits : Kraken.Program.size p < 2 ^ 64 then
      return { base with unique_labels := labels, no_overflow := fits }
    else throw "program too large"
  else throw "label collision"

private def execute (exe : Executable) (name : String) (t : MachineData) :
    Except String MachineData := do
  let some pc := exe.labels.label? name | throw s!"entry {name} missing"
  let mut st : MachineState := ⟨t, pc⟩
  for i in [:20000] do
    if st.pc == ra.toInt64 then
      let r := st.data.regs
      unless r.rsp == sp+8 && !st.data.df &&
          [r.rbx, r.rbp, r.r12, r.r13, r.r14, r.r15] == [11, 12, 13, 14, 15, 16] do
        throw s!"{name} violated the calling convention"
      return st.data
    st ← (exe.step st .done).run i.toUInt64
  throw s!"{name} exceeded machine budget"

private def wordAt (m : DataMem) (i : Nat) : Except String UInt64 := do
  let some v := Mem.loadInt m (work + 8*i.toUInt64).toBitVec 8 | throw "missing cell"
  return .ofBitVec (.ofInt 64 v)

private def frameImage (k : Kernel) (c : Trial) :=
  let slots := c.args ++ List.replicate (k.shape.slots - k.shape.args) 0
  let sizes := c.buffers.map fun xs => xs.length.toUInt64
  let ptrs := (List.range c.buffers.length).map buf
  slots ++ sizes ++ ptrs ++ List.replicate (2 * budget k.entry.body) top

private def checkCompiled (k : Kernel) (c : Trial) (plan : Plan := .fast)
    (target : Entry 64 k.shape := k.entry) (scratch : Bool := false) : Except String (Result 64) := do
  let some st := start k.shape (c.args.map UInt64.toBitVec)
      (c.buffers.map (fun xs => (xs.map UInt64.toBitVec).toArray)).toArray
      (c.tape.map (fun x => x.toBitVec.toFin)) | throw "invalid source arguments"
  let some last := runSteps 512 k.entry.body st | throw "source timeout"
  let r := last.result
  let frame := frameImage k c
  let init := caller (words (inputs c) work frame) [work, src, c.tape.length.toUInt64]
  let env : Env k.shape := {
    entry := init, ra := ra.toInt64, size := fun a => (c.buffers.getD a.val []).length,
    base := fun a => (buf a.val).toBitVec, cap := budget k.entry.body }
  let prog := compileWith plan (symbol k) target scratch
  let layout ← checkedLayout prog
  let t ← execute (layout.toLayout.apply prog) (symbol k) init
  unless decode env t == some r do
    throw s!"decoded {repr (decode env t)}, expected {repr r}"
  unless t.regs.rax.toBitVec == status k.shape r.control && t.regs.rdx.toNat == r.cursor do
    throw s!"status/cursor {t.regs.rax}, {t.regs.rdx} for {repr r}"
  let mut expected := inputs c
  for xs in r.memory, i in [:r.memory.size] do
    expected := words expected (buf i) (xs.toList.map UInt64.ofBitVec)
  let mut target := frame.toArray
  for x in last.store.slot.toArray, i in [:k.shape.slots] do
    let value ← if scratch then wordAt t.dmem i else pure (.ofBitVec x)
    target := target.set! i value
  for i in [:budget k.entry.body] do
    let pos := outPos k.shape i
    if let some v := (payload r.control)[i]? then target := target.set! pos (.ofBitVec v)
    target := target.set! (pos+1) (← wordAt t.dmem (pos+1))
  unless t.dmem == words expected work target.toList do
    throw s!"wrong frame, fields or buffer effects for {repr r}"
  return r


/-- The hand assembly predates the source language. Its callers pack
pairs into one word and sometimes discard checkpoint fields. Compare
only that projection here. `checkCompiled` checks the full exit above. -/
private def project (r : Result 64) : Except String (UInt64 × UInt64) := do
  let cur := r.cursor.toUInt64
  match r.control with
  | .done "Sample" [x] | .done "Complete" [x] | .need "Prefix" [x] => pure (.ofBitVec x, cur)
  | .done "Pair" [x, y] => pure (x.toNat.toUInt64 + y.toNat.toUInt64 * 2^32, cur)
  | .done "Sample" [x, y] | .done "Bucket" [x, y] | .done "Choice" [x, y] | .done "Hit" [x, y, _] =>
    pure (.ofBitVec x,.ofBitVec y)
  | .done "Tail" [x, _] | .done "Spent" [x] | .done "Miss" [x] => pure (top,.ofBitVec x)
  | .need .. => pure (top, cur)
  | _ => throw s!"unsupported hand exit {repr r.control}"

private def reference (name : String) (c : Trial) (r : Result 64) :
    Except String (UInt64 × UInt64) := do
  let n := c.tape.length.toUInt64
  let len := (c.buffers.getD 0 []).length.toUInt64
  let call := fun (fn : String) (args : List UInt64) => do
    let t ← execute hand.fakeLayout ("kuno_" ++ fn) (caller (inputs c) args)
    let mut m := inputs c
    for xs in r.memory, i in [:r.memory.size] do
      m := words m (buf i) (xs.toList.map UInt64.ofBitVec)
    unless t.dmem == m do throw "unexpected hand memory effects"
    pure (t.regs.rax, t.regs.rdx)
  -- The five library entries use the hand routines with the threshold
  -- computed by the caller. The second call sees only the unread suffix.
  let draw := fun (b off : UInt64) => call "mul" [src+8*off, n-off, b, threshold b]
  match name, c.args with
  | "below", [a] => draw a 0
  | "rank", [a, b] =>
    let (z, i) ← draw (a*b) 0
    return (if z == top then top else z/b + z%b * 2^32, i)
  | "fused", [a, b] => call "batch" [src, n, a, b, threshold (a*b)]
  | "separate", [a, b] | "second", [a, b] =>
    let (x, i) ← if name == "second" then pure (a, 0) else draw a 0
    if x == top then return (top, i)
    let (y, j) ← draw b i
    return (if y == top then top else x + y * 2^32, i+j)
  | "mul", _ | "mod", _ | "batch", _ | "geo", _ => call name ([src, n] ++ c.args)
  | "recycle", _ | "dice", _ => call name c.args
  | "alias", _ => call name (buf 0 :: c.args)
  | "cdf", _ | "search", _ => call name ([buf 0, len] ++ c.args)
  | "shuffle", [a] => call name [buf 0, a, src, n]
  | _, _ => throw "unknown hand adapter"

-- Nested spilling, shifts at both endpoints, two disjoint buffers, and
-- a short circuit. These exercise compiler paths absent from the ten kernels.
private def stressShape : Shape :=
  { slots := 2, args := 1, buffers := [.ro,.rw], results := [("OK", 2), ("Other", 0)] }

local macro:max "i%" n:num : term => `(⟨$n, by decide⟩)

private def stress : Entry 64 stressShape where
  body := .branch (.both (.neg (.eq (.slot i%0) (.lit 0))) (.lt (.slot i%0) (.len i%0)))
    (.seq (.op (.load i%1 i%0 (.slot i%0)))
      (.seq (.op (.store i%1 (.lit 0) (.slot i%1)))
        (.op (.ret "OK" [.shr (.slot i%1) 0, .shr (.sub (.add (.slot i%1) (.lit 8))
          (.mask (.slot i%0) (.lit 0xffffffffffffffff))) 63]))))
    (.op (.ret "Other" []))
  checked := by rfl

-- When the index changes, neither the original guard nor a successful
-- load justifies indexing the other buffer or the same one at a new slot value.
private def reindex : Entry 64 stressShape where
  body := .branch (.lt (.slot i%0) (.len i%0))
    (block [.op (.load i%0 i%0 (.slot i%0)), .op (.load i%1 i%0 (.slot i%0)),
      .op (.store i%1 (.slot i%0) (.slot i%1)), done "OK" [.slot i%0, .slot i%1]])
    (done "Other" [])
  checked := by rfl

private def aliasSelect : Entry 64 stressShape where
  body := block [.op (.set i%1 (.lit 10)),
    .branch (.lt (.slot i%0) (.slot i%1)) (.op (.set i%0 (.slot i%1)))
      (.op (.set i%0 (.add (.slot i%0) (.lit 1)))),
    done "OK" [.slot i%0, .slot i%1]]
  checked := by rfl

-- The first multiply's outputs are overwritten or private at every exit.
-- The read can stop, arithmetic can fault, and the index may change.
private def exitShape : Shape :=
  { slots := 4, args := 1, buffers := [.ro], results := [("OK", 2), ("Other", 0)],
    requests := [("More", 1)] }

private def exits : Entry 64 exitShape where
  body := .branch (.lt (.slot i%0) (.len i%0))
    (block [.op (.set i%1 (.lit 17)), .op (.set i%2 (.lit 42)),
      .op (.mulWide i%3 i%2 (.slot i%2) (.slot i%1)), .read i%2 "More" [.slot i%1],
      .op (.ctz i%3 (.slot i%2)), .op (.divRem i%1 i%2 (.slot i%1) (.slot i%3)),
      .branch (.lt (.lit 1) (.slot i%3)) (.op (.set i%0 (.lit 8))) (.op .skip),
      .op (.load i%2 i%0 (.slot i%0)), done "OK" [.slot i%1, .slot i%2]])
    (done "Other" [])
  checked := by rfl

-- Both subtractions have a complex right input. The first can keep it
-- in RCX. The second needs RCX to materialize the left input's large literal.
private def pressure : Entry 64 stressShape where
  body :=
    let rhs := Expr.add (.slot i%0) (.lit 7)
    let diff := fun k => Expr.sub (.add (.slot i%0) (.lit k)) rhs
    .branch (.lt (.slot i%0) rhs)
      (done "OK" [diff 127, diff 128])
      (done "OK" [.mask (.slot i%0) (.len i%0), .sub (.len i%0) (.slot i%0)])
  checked := by rfl

private def checkTemporaries : IO Unit := do
  let k := kernel "pressure" pressure
    ([0, 1, 128, 2^63, top].map fun x => {args := [x], buffers := [[0, 1, 2], []]})
  for opt in [({ temps := true } : Passes), { foldInputs := true },
      { temps := true, foldInputs := true, reorder := true }] do
    let base : Plan := { outer := opt, loops := opt }
    let pinned := { base with cache := some 0, second := some 1, writeBack := true, buffer := some 0 }
    for c in k.trials do
      for plan in [base, pinned] do
        let _ ← IO.ofExcept (checkCompiled k c plan)
  let pin := Plan.fast.allocate stressShape
  let opt : Passes := { temps := true }
  let lower := fun k => pair pin opt (.add (.slot i%0) (.lit k)) (.add (.slot i%0) (.lit 7))
  let spill := ins (.mov (frame (tmpPos stressShape 0)) (arg .rax))
  if (lower 127).contains spill || !(lower 128).contains spill then
    throw (IO.userError "incorrect RCX lifetime or missing spill fallback")

-- Every saved register is in use, including the two descriptor loans.
-- Change all the homes on entry to the second loop and inside its body.
private def checkBank : IO Unit := do
  let k := kernel "bank" Tuned.mulShuffle
    ([[], [0], [top], [0,top,top], List.replicate 16 top].map fun tape =>
      {args := [1], tape, buffers := [(List.range 10).map Nat.toUInt64]})
  let fused : Passes := { temps := true, foldInputs := true, reorder := true }
  let full : Plan := {
    cache := some 0, second := some 1, extra := [2,3,4,5],
    buffer := some 0, writeBack := true, guarded := true, propagate := true,
    outer := fused, loops := fused }
  let regions := { full with
    allocations := [("a", [5,4,3,2,1,0]), ("ba", [0,1,4,5,6,7]), ("baa", [7,6,5,4,1,0])] }
  let pruned := (Kuno.Schedule.eliminate k.entry).entry
  unless (compileWith full "bank" pruned true).length < (compileWith full "bank" k.entry).length do
    throw (IO.userError "scratch exit did not remove any instructions")
  for plan in [full, regions, {full with extra := [0, 3]}, {full with extra := [3, 3]}] do
    for c in k.trials do
      let _ ← IO.ofExcept (checkCompiled k c plan)
      let _ ← IO.ofExcept (checkCompiled k c plan pruned true)

-- A failed preheader test must preserve every write before a short
-- destination faults. The fast version can use the same scaled index twice.
private def copyRows : Entry 64 stressShape where
  body := .seq (.loop (.lt (.slot i%0) (.len i%0)) (block [
      .op (.load i%1 i%0 (.slot i%0)), .op (.store i%1 (.slot i%0) (.slot i%1)),
      .op (.set i%0 (.add (.slot i%0) (.lit 1)))])) (done "Other" [])
  checked := by rfl

-- The first iteration invalidates the high endpoint. A check based only
-- on the initial length would read beyond the table on iteration two.
private def badHigh : Entry 64 weightedSig where
  body := block [
    .op (.set i%3 (.lit 0)), .op (.set i%4 (.len i%0)),
    .loop (.lt (.slot i%3) (.slot i%4)) (block [
      .op (.set i%5 (.add (.slot i%3) (.shr (.sub (.slot i%4) (.slot i%3)) 1))),
      .op (.load i%6 i%0 (.slot i%5)), .op (.set i%4 (.lit 10))]),
    done "Index" [.slot i%3]]
  checked := by rfl

private def checkLoopCode : IO Unit := do
  let k := kernel "copy" copyRows ([0,1,3,top].flatMap fun i =>
    [0,1,2,3,5].map fun n => {args := [i], buffers := [[9,8,7], List.replicate n 0]})
  let opt : Passes := { stride := true, foldInputs := true }
  let a ← IO.ofExcept (Kuno.Schedule.run k.entry [
    .find "copy" "loop" 0, .delay "copy", .edit "copy" (.version 1), .edit "copy" .nonempty,
    .ranges, .pin 0, .pin 1, .buffers 0 1, .defaults opt opt])
  let code := a.code "copy"
  unless code.contains (ins (.add (reg .r11) (lit 1))) &&
      code.contains (ins (.mov (reg .rax) (.regOrMem (indexed .r12 .r11)))) &&
      code.contains (ins (.mov (indexed .r13 .r11) (arg .r10))) do
    throw (IO.userError "the fast loop lost an in-place increment or scaled access")
  for c in k.trials do
    let _ ← IO.ofExcept (checkCompiled k c a.plan a.entry)
    let _ ← IO.ofExcept (checkCompiled k c a.plan (Kuno.Schedule.eliminate a.entry).entry true)
  let m := kernel "badHigh" badHigh []
  let invalid ← IO.ofExcept (checkCompiled m {args := [1,0], buffers := [[1,2]]}
    {ranges := true, loops := opt, cache := some 5, writeBack := true})
  unless invalid.control == .fault .bounds do throw (IO.userError "missed a broken invariant")
  let bs ← IO.ofExcept (Kuno.Schedule.run weighted [.find "pair" "seq" 7, .edit "pair" .group,
    .ranges, .defaults opt {opt with reorder := true}])
  let fault := ins (.mov (reg .rax) (lit (faultId .bounds)))
  unless (compileWith {bs.plan with ranges := false} "old" bs.entry).contains fault &&
      !(bs.code "new").contains fault do
    throw (IO.userError "the binary search still checks its proved midpoint")
  for plan in [({ cache := some 0, second := some 0, writeBack := true } : Plan),
      { cache := some 0 }, { second := some 0, writeBack := true }, { extra := [0,1] }] do
    let _ ← IO.ofExcept (checkCompiled k {args := [0], buffers := [[13,11],[0,0]]}
      {plan with loops := opt, ranges := true})

-- RDX is live across a multiply, a division, and a checked load. Each
-- successful path consumes the length again immediately after a clobber.
private def clobber : Entry 64 exitShape where
  body := block [
    .op (.mulWide i%1 i%2 (.slot i%0) (.len i%0)),
    .op (.set i%1 (.add (.slot i%1) (.len i%0))),
    .op (.divRem i%2 i%3 (.slot i%0) (.slot i%1)),
    .op (.set i%2 (.mask (.slot i%2) (.len i%0))),
    .read i%3 "More" [.slot i%2],
    .op (.load i%3 i%0 (.slot i%3)),
    .op (.set i%3 (.sub (.slot i%3) (.len i%0))),
    done "OK" [.slot i%2, .slot i%3]]
  checked := by rfl

-- The first pair may share its sum. The second pair changes an input.
private def repeated : Entry 64 exitShape where
  body :=
    let rhs := Expr.add (.slot i%0) (.lit 7)
    block [
      .seq (.op (.set i%1 rhs)) (.op (.set i%2 rhs)),
      .seq (.op (.set i%0 rhs)) (.op (.set i%3 rhs)),
      done "OK" [.add (.slot i%1) (.slot i%2), .slot i%3]]
  checked := by rfl

private def repeatedGuard : Entry 64 stressShape where
  body :=
    let q := Test.lt (.slot i%0) (.len i%0)
    .branch q (block [
      .branch q (.op (.set i%0 (.add (.slot i%0) (.lit 1)))) (.op .skip),
      .branch q (done "OK" [.slot i%0, .len i%0]) (done "Other" [])])
      (done "Other" [])
  checked := by rfl

private def selected : Passes :=
  { dest := true, inplace := true, flow := true, reuse := true, stride := true,
    foldInputs := true, temps := true, reorder := true }

private def checkSelection : IO Unit := do
  let plan : Plan := {
    outer := selected, loops := selected, writeBack := true,
    cache := some 0, second := some 1, extra := [2,3], limit := some 0, ranges := true }
  let sum := ins (.add (reg .rax) (arg .r11))
  let compareLimit := ins (.cmp (reg .r11) (arg .rdx))
  let direct := compileWith plan "clobber" clobber
  unless direct.contains (ins (.mov (reg .r15) (.regOrMem (indexed .rsi .r9)))) &&
      direct.contains (ins (.and (reg .r14) (arg .rdx))) &&
      direct.contains (ins (.sub (reg .r15) (arg .rdx))) do
    throw (IO.userError "lost direct tape read or destructive arithmetic")
  let pair := compileWith plan "repeated" repeated
  unless pair.count sum == 2 && pair.contains (ins (.add (reg .r11) (lit 7))) &&
      (compileWith plan "guards" repeatedGuard).count compareLimit == 2 do
    throw (IO.userError "a shared computation or a guard survived an input change")
  let probes := [kernel "clobber" clobber ([[], [0], [1], [top]].flatMap fun tape =>
      [[], [7], [0,top,3]].map fun xs => {args := [top], buffers := [xs], tape}),
    kernel "repeated" repeated ([0,top].map fun x => {args := [x], buffers := [[]]}),
    kernel "guards" repeatedGuard ([0,1,2,top].map fun x => {args := [x], buffers := [[0,1],[]]})]
  for k in probes do
    for c in k.trials do
      let _ ← IO.ofExcept (checkCompiled k c plan)
      let _ ← IO.ofExcept (checkCompiled k c plan (Kuno.Schedule.eliminate k.entry).entry true)
  IO.println "Checked register destinations, RDX reloads, repeated expressions and guard invalidation"

private def chained : Entry 64 exitShape where
  body :=
    let x := Expr.slot i%0
    .seq (.seq (.op (.mulWide i%1 i%2 (.add x (.lit 1)) (.add x (.lit 2))))
      (.op (.mulWide i%3 i%2 (.slot i%2) (.add x (.lit 3)))))
      (done "OK" [.add (.slot i%1) (.slot i%3), .slot i%2])
  checked := by rfl

private def tight : Entry 64 stressShape where
  body :=
    let x := Expr.slot i%0
    let left := Expr.sub x (.lit 128)
    let right := Expr.add x (.lit 3)
    done "OK" [.mask left right, .add (.lit 3) right]
  checked := by rfl

private def checkScheduling : IO Unit := do
  let opt := { selected with pressure := true, pipeline := true }
  let plan : Plan := { outer := opt, loops := opt, cache := some 0, writeBack := true }
  let pin := plan.allocate exitShape
  let old := compileWith { plan with outer := selected } "old" tight
  let new := compileWith plan "new" tight
  let spill := ins (.mov (frame (tmpPos stressShape 0)) (arg .rax))
  unless old.contains spill && !new.contains spill do
    throw (IO.userError "pressure ordering failed to remove a temporary")
  let first : Stmt 64 exitShape := .op (.mulWide i%1 i%2 (.slot i%0) (.lit 3))
  let second := fun c => Stmt.op (.mulWide i%3 i%2 (.slot i%2) c) (g := exitShape) (w := 64)
  unless (productChain pin opt first (second (.slot i%0))).isSome &&
      (productChain pin opt first (second (.slot i%2))).isNone &&
      (productChain { pin with bound := some i%0 } opt first (second (.slot i%0))).isNone &&
      (productChain pin opt first (second (.add (.slot i%0) (.lit 128)))).isNone do
    throw (IO.userError "unsafe or missed low-word forwarding")
  let chain := compileWith plan "chain" chained
  unless chain.count (ins (.mov (frame 2) (arg .rax))) == 1 &&
      chain.contains (ins (.add (reg .rcx) (lit 2))) &&
      (product pin opt (.slot i%1) (.slot i%0)).contains (ins (.mul (reg .r11))) do
    throw (IO.userError "materialized an intermediate low word or lost a register multiply")
  let xs := [0,1,128,2^32,2^63,top]
  let cases := [kernel "chained" chained (xs.map fun x => { args := [x], buffers := [[]] }),
    kernel "tight" tight (xs.map fun x => { args := [x], buffers := [[],[]] }),
    kernel "exits" exits (tapes.map fun tape => { args := [0], buffers := [[5]], tape })]
  for k in cases do
    for c in k.trials do
      let _ ← IO.ofExcept (checkCompiled k c plan)
      for split in [false,true] do
        let a ← IO.ofExcept (Kuno.Schedule.run k.entry [.registers 4, .allocate, .color split,
          .trim, .defaults opt opt])
        let (p, target) := a.scratch
        unless target.applied do throw (IO.userError "unchecked scratch target")
        let _ ← IO.ofExcept (checkCompiled k c p target.entry true)
  IO.println "Checked split lifetimes, pressure ordering, independent loads and product forwarding"

-- One row remains. Treating the current index as the start of a pair
-- would wrongly remove the bounds fault on the high product.
private def shortPair : Entry 64 exitShape where
  body := .branch (.lt (.slot i%0) (.len i%0))
    (block [.op (.mulWide i%1 i%2 (.lit 0xffffffffffffffff) (.add (.slot i%0) (.lit 2))),
      .op (.load i%3 i%0 (.slot i%1)), done "OK" [.slot i%1, .slot i%3]])
    (done "Other" [])
  checked := by rfl

private def staleFactor : Entry 64 exitShape where
  body := block [.op (.mulWide i%1 i%2 (.lit 3) (.slot i%0)),
    .branch (.lt (.lit 0) (.slot i%2))
      (block [.op (.set i%0 (.lit 0)), .op (.divRem i%1 i%3 (.slot i%2) (.slot i%0)),
        done "OK" [.slot i%1, .slot i%3]]) (done "Other" [])]
  checked := by rfl

-- A product of two 32-bit factors fits. Dropping the second bound must
-- bring the high-word test back, even though the first factor is small.
private def guardedProduct (both : Bool) : Entry 64 gccPairSig where
  body :=
    let small := fun (x : Slot gccPairSig) => Test.lt (.slot x) (.lit 4294967296) (w := 64)
    .branch (if both then .both (small i%0) (small i%1) else small i%0)
      (.seq (.op (.mulWide i%2 i%3 (.slot i%0) (.slot i%1)))
        (.branch (.eq (.slot i%2) (.lit 0)) (done "Pair" [.slot i%2, .slot i%3])
          (done "Invalid" []))) (done "Invalid" [])
  checked := by cases both <;> rfl

private def checkSamplers : IO Unit := do
  let opts : Passes := { safe := true, draw := true, pipeline := true, foldInputs := true }
  let plan : Plan := { outer := opts, loops := opts, analysis := .paired }
  let scalar := { plan with analysis := .sample }
  let bounds := ins (.mov (reg .rax) (lit (faultId .bounds)))
  let zero := ins (.mov (reg .rax) (lit (faultId .divideZero)))
  for f in [gccShuffle, Tuned.mulShuffle] do
    let code := compileWith plan "paired" f
    unless (compileWith scalar "scalar" f).contains bounds &&
        !code.contains bounds && !code.contains zero do
      throw (IO.userError "paired shuffle lost the parity or retry proof")
    let k := kernel "resumed" f []
    for i in [0,1,2,3,4,5,top] do
      for tape in [[], [0], [top], [0,0,1,top,top]] do
        let _ ← IO.ofExcept (checkCompiled k {args := [i], buffers := [[9,8,7,6]], tape} plan)
  unless !(compileWith plan "pair" gccPair).contains zero &&
      !(compileWith plan "bound" gccBound).contains zero &&
      (compileWith plan "inverse" Tuned.inverse).contains bounds do
    throw (IO.userError "missing nonzero proof or unchecked caller table")
  let cached := compileWith plan "cached" Tuned.cachedBound
  unless cached.count (ins (.mul (reg .rcx))) == 1 &&
      cached.contains (ins (.cmp (reg .rax) (.regOrMem (frame 1)))) &&
      !cached.contains (ins (.mov (reg .rax) (.regOrMem (frame 3)))) do
    throw (IO.userError "the retry did not share the multiply and low product")
  let pin := plan.allocate exitShape
  let step : Attempt exitShape := ⟨i%1, i%2, "More", [.slot i%0], .slot i%0⟩
  let changed := { step with payloads := [.slot i%1] }
  let test := Test.lt (.slot step.lo) (.slot i%0) (w := 64)
  unless (retryCode pin opts "test" step.body (.loop test changed.body)).isNone &&
      (Attempt.emit {step with factor := .slot i%1} pin opts "test").isNone &&
      (Attempt.emit step { pin with bound := some i%0 } opts "test").isNone do
    throw (IO.userError "fused different checkpoints, an aliased word or a live RDX")
  for both in [true, false] do
    let f := guardedProduct both
    let checkHigh := ins (.cmp (reg .rax) (lit 0))
    unless (compileWith {plan with analysis := .plain} "old" f).contains checkHigh &&
        (compileWith plan "new" f).contains checkHigh == !both do
      throw (IO.userError "overflow test must require both 32-bit bounds")
    let k := kernel "product" f []
    for args in [[2^32-1, 2^32-1], [2, top], [0, 0], [2^32, 2^32]] do
      let _ ← IO.ofExcept (checkCompiled k {args} plan)
  let invalid ← IO.ofExcept (checkCompiled (kernel "short" shortPair [])
    {args := [0], buffers := [[1]]} plan)
  let stale ← IO.ofExcept (checkCompiled (kernel "stale" staleFactor [])
    {args := [2], buffers := [[]]} plan)
  unless invalid.control == .fault .bounds && stale.control == .fault .divideZero do
    throw (IO.userError "lost a fault after an invalid pair or divisor update")
  IO.println "Checked sampler bounds, paired loops, divisor and overflow guards, and fused retries"

private def checkOptimizations : IO Unit := do
  checkTemporaries
  checkBank
  checkLoopCode
  checkSelection
  checkScheduling
  checkSamplers
  let a ← IO.ofExcept (Kuno.Schedule.run exits [])
  let mul := ins (.mul (reg .rcx))
  unless (a.code "exits").contains mul && !(a.scratchCode "exits").contains mul do
    throw (IO.userError "the dead multiply should disappear only on the scratch path")
  let tests := [kernel "alias_select" aliasSelect
      ([0, 9, 10, top].map fun x => {args := [x], buffers := [[], []]}),
    kernel "reindex" reindex
      ([0, 1, 2, 3, top].map fun x => {args := [x], buffers := [[2, top, 0], [3]]}),
    kernel "exits" exits
      ([[], [0], [1], [2], [4]].map fun tape => {args := [0], tape, buffers := [[42]]})]
  let plan : Plan := { guarded := true, select := true, cache := some 0, second := some 1 }
  let wb := { plan with writeBack := true, propagate := true }
  let both := { wb with buffer := some 0 }
  let fused : Passes := { foldInputs := true, temps := true }
  let plans := [plan, wb, both, { both with outer := fused, loops := fused }, { both with second := some 0 },
    { wb with second := none, buffer := some 0 },
    { wb with cache := none, second := none, buffer := some 0 },
    { wb with allocations := [("a", [1,2]), ("ab", [0,1]), ("abb", [2,3])] },
    { both with allocations := [("a", [1,2]), ("ab", [0]), ("abb", [2,3])] }]
  for k in tests do
    let pruned := (Kuno.Schedule.eliminate k.entry).entry
    let wide := { both with extra := [2,3], outer := fused, loops := fused }
    for c in k.trials do
      let _ ← IO.ofExcept (checkCompiled k c wide pruned true)
      let fast := { wide with outer := selected, loops := selected }
      let _ ← IO.ofExcept (checkCompiled k c fast)
      let _ ← IO.ofExcept (checkCompiled k c fast pruned true)
      let _ ← IO.ofExcept (checkCompiled k c { fast with second := some 0, limit := some 0 })
      for candidate in plans do
        let _ ← IO.ofExcept (checkCompiled k c candidate)
  IO.println "Checked full and scratch exits, requests, faults, aliases and regional reallocations"

private def zeroCount : Entry 64 drawSig where
  body := .seq (.op (.ctz i%2 (.slot i%0))) (.op (.ret "Sample" [.slot i%2]))
  checked := by rfl

-- Preserve the sign and width of immediates at the compact encoding boundary.
#guard immediate Plan.fast.outer (g := stressShape) (.lit 127) == some 127
#guard immediate Plan.fast.outer (g := stressShape) (.lit 128) == none
#guard immediate Plan.baseline.outer (g := stressShape) (.lit 1) == none
#guard (({ cache := some 0, second := some 0, buffer := some 0, writeBack := true } : Plan).allocate stressShape).loan.isNone
#guard ({ cache := some 2 } : Plan).pinned stressShape == none
#guard ({ cache := some 1 } : Plan).pinned stressShape == some (i%1)
#guard (({ cache := some 0, extra := [0,1] } : Plan).allocate stressShape).bank.isEmpty
#guard (({ extra := [1,1] } : Plan).allocate stressShape).bank.isEmpty
#guard (({ extra := [2,3] } : Plan).allocate stressShape).bank.isEmpty

private def probes := [
  kernel "stress" stress ([0, 1, 2, 3].map fun x =>
    {args := [x], buffers := [[0, top, 2^63],[123, 456]]}),
  kernel "ctz" zeroCount [{args := [0, 0]}, {args := [top, 0]}]]

private def faults := [
  kernel "below" (below 64) [{args := [0]}],
  kernel "rank" (rank 64) [{args := [2^32, 2^32], tape := [1]}],
  kernel "shuffle" (shuffle 64) [{args := [2], tape := [1], buffers := [[0]]}],
  kernel "alias" aliasTable [{args := [3, 3], buffers := [[1, 2]]}]]

#guard (Kuno.Alias.prepare []).isNone
#guard (Kuno.Alias.prepare [0,0]).isNone
#guard (Kuno.Alias.prepare [2^63,0]).isNone
#guard (Kuno.Alias.prepare [2^64-1]).isSome

private def integerAlias : Kernel :=
  kernel "integer_alias" Kuno.Alias.kernel <|
    [[0,2,5,9], [1], [0,3,0], [1,2,3,4,0], [2^62,1], [2^64-1]].flatMap fun ws =>
      let t := ws.sum * ws.length
      let buf := Kuno.Alias.encode (Kuno.Alias.build ws)
      [[], [0], [0,1], [1], [top], [top/2], [top/3]].map fun tape =>
        {args := [t.toUInt64, ((2^64 % t : Nat)).toUInt64], tape,
         buffers := [buf.toList.map UInt64.ofBitVec]}

private def subsets : List Kernel :=
  let mix := (List.range 20).map fun i => (i.toUInt64+1) * 11400714819323198485
  let cases := [(0,0), (1,0), (1,1), (2,3), (3,2), (4,4), (7,3), (9,8),
    (16,4), (63,4), (64,4), (65,6), (130,9)]
  let ts := cases.flatMap fun (n,k) =>
    [[], [0], [1], [top,top,top], mix.take 3, mix, [0,0] ++ mix, List.replicate 12 1].map
      fun tape => {args := [n], buffers := [List.replicate k top], tape : Trial}
  let aux := ts.map fun c =>
    let b := Kuno.Subset.Bits.buffer (c.args.headD 0).toNat ((c.buffers.headD []).map UInt64.toBitVec)
    {c with buffers := [b.map UInt64.ofBitVec]}
  [kernel "reservoir" Transfer.reservoir ts, kernel "floyd" Kuno.Subset.floyd ts,
    kernel "floyd_bits" Kuno.Subset.Bits.floydBits aux]

open Lean Meta Kraken.Parser in
run_meta do
  for k in suite ++ production ++ tuned ++ probes ++ transfer ++ subsets.drop 1 ++ [rankedKernel, integerAlias] do
    let prog := kernelCode k
    let parsed ← Meta.parse (toATT prog)
    unless parsed == prog do
      for (a, b) in prog.zip parsed do
        if a != b then throwError "AT&T round trip for {k.name} changed {repr a} to {repr b}"
      throwError "AT&T changed the length of {k.name}"

open Lean in
private def vector (k : Kernel) (c : Trial) (r : Result 64) :=
  Json.compress <| Json.mkObj [
    ("name", toJson (symbol k)), ("frame", toJson (frameImage k c |>.map UInt64.toNat)),
    ("tape", toJson (c.tape.map UInt64.toNat)),
    ("buffers", toJson (c.buffers.map fun xs => xs.map UInt64.toNat)),
    ("after", toJson (r.memory.map fun xs => xs.map BitVec.toNat)),
    ("status", toJson (status k.shape r.control).toNat), ("cursor", toJson r.cursor),
    ("pos", toJson (outPos k.shape 0)), ("slots", toJson k.shape.slots),
    ("fields", toJson ((payload r.control).map BitVec.toNat))]

/-- IDs and workspace indices for the C client come from the compiled signature. -/
private def declarations (k : Kernel) : String :=
  let id := symbol k
  let base := id.toUpper
  let scalar := k.shape.slots
  let out := outPos k.shape 0
  let sizes := s!"#define {base}_WORDS {frameWords k.entry}\n#define {base}_OUTPUT {out}\n"
  let desc := s!"#define {base}_SIZES {scalar}\n#define {base}_PTRS {scalar + k.shape.buffers.length}\n"
  let tag := fun (name : String) (exit : Control 64) =>
    s!"#define {base}_{name.toUpper} {(status k.shape exit).toNat}\n"
  let tags := k.shape.results.map (fun t => tag t.1 (.done t.1 [])) ++
    k.shape.requests.map (fun t => tag t.1 (.need t.1 []))
  s!"extern KunoResult {id}(uint64_t *, const uint64_t *, uint64_t);\n" ++
    sizes ++ desc ++ String.join tags

private def checkSplits (c : Trial) (r : Result 64) : Except String Nat := do
  let tape := c.tape.map (fun x => x.toBitVec.toFin)
  let memory := (c.buffers.map fun xs => (xs.map UInt64.toBitVec).toArray).toArray
  for i in [:tape.length + 1] do
    let some first := Tuned.mulShuffle.run 512 [1] (tape.take i) memory | throw "shuffle timeout"
    let combined ← match first.control with
      | .need "Next" [j] => do
        unless first.cursor == i do throw "unexpected cursor at refill"
        let some last := Tuned.mulShuffle.run 512 [j] (tape.drop i) first.memory
          | throw "shuffle resume timeout"
        pure {last with cursor := first.cursor + last.cursor}
      | _ => pure first
    unless combined == r do throw s!"tuned shuffle split {i}: {repr c}"
  return tape.length + 1

/-- A small search space. Candidates change lowering only. The generated
header and every caller-visible input and output stay fixed. -/
private def candidates (g : Shape) : List (String × Plan) :=
  let off := Plan.baseline.outer
  let direct : Passes := { fallthrough := false }
  let branch : Passes := { direct := false }
  [("baseline", .baseline), ("fast", .fast), ("direct", { outer := direct, loops := direct }),
   ("branch", { outer := branch, loops := branch }), ("loop", { outer := off }), ("outer", { loops := off })] ++
    (List.range g.slots).map fun i => (s!"slot{i}", { cache := some i })

open Lean in
private def catalog (all : Bool) (entries := production ++ tuned)
    (file := ".lake/build/kuno-plans.jsonl") : IO Unit := do
  let mut lines := #[]
  let mut checked := 0
  for k in entries do
    for (id, plan) in candidates k.shape do
      let prog := compileWith plan (symbol k) k.entry
      let _ ← IO.ofExcept (checkedLayout prog)
      -- Check a nonempty case as well as a possible early return for each
      -- plan. The optional full sweep and object replay cover all vectors.
      let trials := if all then k.trials else k.trials.take 1 ++ k.trials.reverse.take 1
      checked := checked + trials.length
      for c in trials do
        let _ ← IO.ofExcept ((checkCompiled k c plan).mapError fun s =>
          s!"{k.name}/{id} {repr c}: {s}")
      let passes := fun (o : Passes) => Json.mkObj [
        ("direct", toJson o.direct), ("fallthrough", toJson o.fallthrough)]
      lines := lines.push (Json.compress (Json.mkObj [
        ("entry", toJson k.name), ("id", toJson id), ("outer", passes plan.outer),
        ("loops", passes plan.loops), ("cache", toJson plan.cache),
        ("assembly", toJson (toATT prog))]))
  IO.FS.writeFile file ("\n".intercalate lines.toList ++ "\n")
  IO.println s!"Checked {checked} calls to {lines.size} plans across {entries.length} entries"

private def singleKernel : Kernel :=
  kernel "single_shuffle" Kuno.Shuffle.singleShuffle
    ((production.filter (·.name == "gcc_shuffle")).flatMap (·.trials))

private def findKernel (name : String) : IO Kernel := do
  let some k := (production ++ tuned ++ transfer ++ [singleKernel, rankedKernel, integerAlias] ++ subsets).find? fun k => k.name == name |
    throw (IO.userError s!"unknown scheduled entry '{name}'")
  return k

open Lean Kuno.Schedule in
private def schedules (file : String) : IO Unit := do
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let recipes : List Recipe ← IO.ofExcept (fromJson? json)
  if recipes.isEmpty then throw (IO.userError "empty schedule list")
  let mut seen := []
  let mut rows := #[]
  for r in recipes do
    let k ← findKernel r.entry
    let id := "sched_" ++ r.name
    if seen.contains (r.entry, id) then
      throw (IO.userError s!"duplicate schedule {r.entry}/{id}")
    seen := (r.entry, id) :: seen
    let a ← IO.ofExcept ((r.script >>= Kuno.Schedule.run k.entry).mapError fun msg =>
      s!"{r.entry}/{id}: {msg}")
    let (plan, target) ← if r.scratch then do
        let (plan, checked) := a.scratch
        unless checked.applied do
          throw (IO.userError s!"{r.entry}/{id}: scratch allocation failed validation")
        pure (plan, checked.entry)
      else pure (a.plan, a.entry)
    let prog := compileWith plan (symbol k) target r.scratch
    let _ ← IO.ofExcept (checkedLayout prog)
    -- The comparison uses the unmodified source entry and caller frame.
    for c in k.trials do
      let _ ← IO.ofExcept ((checkCompiled k c plan target r.scratch).mapError fun msg =>
        s!"{r.entry}/{id} on {repr c}: {msg}")
    rows := rows.push (Json.mkObj [
      ("entry", toJson r.entry), ("id", toJson id), ("steps", toJson r.steps),
      ("allocations", toJson plan.allocations), ("guarded", toJson plan.guarded),
      ("writeBack", toJson plan.writeBack), ("buffer", toJson plan.buffer),
      ("propagate", toJson plan.propagate), ("ranges", toJson plan.ranges),
      ("analysis", toJson (match plan.analysis with
        | .plain => "plain" | .sample => "samples" | .paired => "paired")),
      ("delayed", toJson plan.delayed), ("peer", toJson plan.peer), ("limit", toJson plan.limit),
      ("select", toJson plan.select), ("cache", toJson plan.cache), ("second", toJson plan.second),
      ("extra", toJson plan.extra), ("scratch", toJson r.scratch),
      ("cases", toJson k.trials.length), ("assembly", toJson (toATT prog))])
  IO.println (Json.compress (.arr rows))

open Kuno.Schedule in
private def checkPack : IO Unit := do
  let choice ← IO.ofExcept (Pack.select 2 false [.pin 0, .pin 1])
  let trials : List Trial := [[], [0], [top], [0,top], [top,0], [2^32,1],
    [0x12345678abcdef01,0x44444444,0]].map fun tape => {args := [], tape}
  let pairs := [(kernel "two_words" Pack.original trials, Plan.fast),
    (kernel "one_word" choice.artifact.entry trials, choice.artifact.plan)]
  let mut asm := ".text\n"
  let mut cases := #[]
  for (k, plan) in pairs do
    let p := compileWith plan (symbol k) k.entry
    asm := asm ++ s!".globl {symbol k}\n" ++ toATT p ++ "\n"
    for c in k.trials do
      let r ← IO.ofExcept (checkCompiled k c plan)
      cases := cases.push (vector k c r)
  IO.FS.writeFile ".lake/build/kuno-pack-x64.S" asm
  IO.FS.writeFile ".lake/build/kuno-pack.jsonl" ("\n".intercalate cases.toList ++ "\n")
  IO.println s!"Checked {cases.size} packing calls including short tapes"

open Kuno.Schedule in
private def checkVector : IO Unit := do
  let prog := Kuno.X64.Vector.kernel
  let layout ← IO.ofExcept (checkedLayout prog)
  let exe := layout.toLayout.apply prog
  let data := [0, top, 1, 2^32, 0x87654321abcdef01, 0x1122334455667788]
  let mut count := 0
  for blocks in [0,1,2,3,7,16] do
    let tape := (List.range (2*blocks)).map fun i => data.getD (i % data.length) 0
    let mut want := []
    for u in tape do
      let .done "Pair" [a,b] := (Pack.out [u.toBitVec.toFin]).control |
        throw (IO.userError "packed sampler did not return a pair")
      want := want ++ [UInt64.ofBitVec a, UInt64.ofBitVec b]
    for offset in [0,8] do
      let dst := work + offset
      let mem := words (words ∅ sp [ra]) (src + offset) tape
      let m := words mem dst (List.replicate (4*blocks) 0)
      let t ← IO.ofExcept (execute exe "kuno_unpack_pairs"
        (caller m [src + offset, dst, blocks.toUInt64]))
      unless t.dmem == words mem dst want do throw (IO.userError "wrong vector output or frame")
      count := count + 1
  let asm := ".text\n.globl kuno_unpack_pairs\n" ++ toATT prog ++
    "\n.section .note.GNU-stack,\"\",@progbits\n"
  IO.FS.writeFile ".lake/build/kuno-vector-x64.S" asm
  IO.println s!"Checked {count} Kraken SIMD calls against the packed sampler"

private def cHeader := "#pragma once\n#include <stdint.h>\ntypedef struct { uint64_t status, cursor; } KunoResult;\n"

/-- Isolate the probabilistic comparison from the fixed compiler benchmark pools. -/
private def samplerCatalog (stem : String) (ks : List Kernel) : IO Unit := do
  let prog := ks.flatMap kernelCode
  let _ ← IO.ofExcept (checkedLayout prog)
  let mut lines := #[]
  for k in ks do
    for c in k.trials do
      let r ← IO.ofExcept (checkCompiled k c)
      lines := lines.push (vector k c r)
  IO.FS.writeFile s!".lake/build/kuno-{stem}.h" (cHeader ++ String.join (ks.map declarations))
  IO.FS.writeFile s!".lake/build/kuno-{stem}.S" (toATT prog ++ "\n")
  IO.FS.writeFile s!".lake/build/kuno-{stem}.jsonl" ("\n".intercalate lines.toList ++ "\n")
  IO.println s!"Checked {lines.size} Kraken calls across {ks.length} sampler implementations"

private def transferCatalog : IO Unit := do
  let mut lines := #[]
  let mut paths := #[]
  for k in transfer do
    for c in k.trials do
      let r ← IO.ofExcept (checkCompiled k c)
      lines := lines.push (vector k c r)
    let c := transferProbe k.name
    let r ← IO.ofExcept (checkCompiled k c)
    unless status k.shape r.control == 5 do throw (IO.userError s!"probe failed: {k.name}")
    paths := paths.push (vector k c r)
  catalog false transfer ".lake/build/kuno-transfer-plans.jsonl"
  IO.FS.writeFile ".lake/build/kuno-transfer.h" (cHeader ++ String.join (transfer.map declarations))
  IO.FS.writeFile ".lake/build/kuno-transfer.jsonl" ("\n".intercalate lines.toList ++ "\n")
  IO.FS.writeFile ".lake/build/kuno-transfer-probes.jsonl" ("\n".intercalate paths.toList ++ "\n")
  IO.println s!"Checked {lines.size} new sampler vectors and {paths.size} assembly probes"

def main (args : List String) : IO Unit := do
  if args == ["--choices"] then
    return ← samplerCatalog "choices" ((production ++ tuned).filter (fun k =>
      ["weighted", "inverse", "spec_cdf"].contains k.name) ++ [integerAlias, rankedKernel])
  if args == ["--rewrites"] then
    return ← samplerCatalog "rewrites" ((production ++ tuned).filter (fun k =>
      ["weighted", "inverse", "speculative", "spec_cdf"].contains k.name) ++ [rankedKernel])
  if args == ["--subsets"] then return ← samplerCatalog "subsets" subsets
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
    throw (IO.userError "expected --inspect ENTRY, --schedules FILE, --all-plans, --transfer, --choices, --rewrites, --epochs, --subsets or no arguments")
  checkPack
  checkOptimizations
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
