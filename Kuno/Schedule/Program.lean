import Kuno.Schedule.Dead

/-! A schedule can be computed by arbitrary policy code. Each successful
edit carries its local proof, and finalization checks the original ABI. -/

namespace Kuno.Schedule
open Lang Compiler
open Kraken (WellFormedLayout)
variable {g : Shape} {f : Entry 64 g}

/-- A checked implementation of one fixed entry. -/
structure Artifact (f : Entry 64 g) where
  entry : Entry 64 g
  plan : Plan
  same : Same f.body entry.body
  fits : budget entry.body ≤ budget f.body
  coloring : Option Coloring := none
  trim : Bool := false

abbrev Artifact.code (a : Artifact f) (name : String) := compileWith a.plan name a.entry

/-- Clients may keep their original workspace and reason about the original program. -/
theorem Artifact.correct (a : Artifact f) (name : String) [WellFormedLayout (a.code name)]
    {e : Env g} {s t : State 64 g} (fit : TagsFit g) (init : Input e f s)
    (run : Exec f.body s t) :
    CallSpec (a.code name) (some name) e.ra (fun m => m = e.entry)
      (fun _ m => Final e t m ∧ decode e m = some t.result)
      (by simp [Artifact.code, compileWith, Kraken.Program.labels, mark]) :=
  compileWith_decode a.plan name a.entry fit
    ⟨init.1, init.2.1, Nat.le_trans a.fits init.2.2.1, init.2.2.2⟩ ((a.same s t).mp run)

/-- Reprice the surviving cells after coloring and pruning. A scratch
bank register costs three instructions to acquire and one to release.
A descriptor loan still needs two distinct cells. -/
private def trimPlan (plan : Plan) (body : Code g) : Plan := Id.run do
  let regions := (walk [] body).map fun (p,c) => (pathString p, c)
  let kept := fun (path : String) (xs : List Nat) =>
    let c := (regions.lookup path).getD body
    let used := union (effects c).reads (effects c).writes
    let cells := xs.filter used.contains
    let primary := if plan.buffer.isSome then (cells ++ xs).eraseDups.take 2 else cells.take 2
    primary ++ (cells.drop 2).filter (fun x => transfers x c > 4)
  let regs := kept (plan.delayed.getD "") (plan.cache.toList ++ plan.second.toList ++ plan.extra)
  return { plan with
    cache := regs[0]?, second := regs[1]?, extra := regs.drop 2
    allocations := plan.allocations.map fun (p,xs) => (p, kept p xs) }

def Artifact.scratch (a : Artifact f) : Plan × Pruned a.entry :=
  let pruned := eliminate a.entry a.coloring
  (if a.trim then trimPlan a.plan pruned.entry.body else a.plan, pruned)

/-- Opt-in ABI for clients that consume only the decoded result and never
read private scalar cells on exit. The ordinary code path remains exact. -/
abbrev Artifact.scratchCode (a : Artifact f) (name : String) :=
  compileWith a.scratch.1 name a.scratch.2.entry true

theorem Artifact.scratch_correct (a : Artifact f) (name : String)
    [WellFormedLayout (a.scratchCode name)]
    {e : Env g} {s t : State 64 g} (fit : TagsFit g) (init : Input e f s)
    (run : Exec f.body s t) :
    CallSpec (a.scratchCode name) (some name) e.ra (fun m => m = e.entry)
      (fun _ m => Final e t m true ∧ decode e m = some t.result)
      (by simp [Artifact.scratchCode, compileWith, Kraken.Program.labels, mark]) := by
  obtain ⟨_, exec, eq⟩ := a.scratch.2.sound ((a.same s t).mp run)
  have size := Nat.le_trans a.scratch.2.fits (Nat.le_trans a.fits init.2.2.1)
  exact compileMode_spec true a.scratch.1 name a.scratch.2.entry
    ⟨init.1, init.2.1, size, init.2.2.2⟩ exec (fun _ ht =>
      ⟨eq.final ht, (eq.final ht).decode fit (f.exit_declared init.1 run)⟩)

structure Session (f : Entry 64 g) where
  tree : Change f.body := ⟨f.body, .refl _⟩
  cursors : List (String × Path) := []
  registers : List Nat := []
  capacity : Nat := 2
  auto : Bool := false
  coloring : Option Bool := none
  trim : Bool := false
  regional : Bool := false
  localLoops : List String := []
  guarded : Bool := false
  select : Bool := false
  writeBack : Bool := false
  buffer : Option Nat := none
  peer : Option Nat := none
  limit : Option Nat := none
  ranges : Bool := false
  analysis : Analysis := .plain
  delayed : Option String := none
  propagate : Bool := false
  regions : List (String × Passes) := []
  outer : Passes := {}
  loops : Passes := {}

namespace Session

def path (s : Session f) (name : String) : Except String Path := do
  let some loc := s.cursors.lookup name | throw s!"unbound cursor '{name}'"
  return loc

def focus (s : Session f) (name : String) : Except String (Code g) := do
  let loc ← s.path name
  let some c := lookup s.tree.out loc | throw s!"cursor '{name}' is no longer live"
  return c

def find (s : Session f) (name : String) (pred : Code g → Bool) (nth : Nat := 0) :
    Except String (Session f) := do
  if name.isEmpty || (s.cursors.lookup name).isSome then
    throw s!"empty or reused cursor name '{name}'"
  let found := (walk [] s.tree.out).filter fun (_, c) => pred c
  let some (loc, _) := found[nth]? |
    throw s!"cursor '{name}' requests match {nth}, found {found.length} (zero based)"
  return { s with cursors := (name, loc) :: s.cursors }

def edit (s : Session f) (name : String) (act : Action) : Except String (Session f) := do
  let loc ← s.path name
  let change ← transform act s.tree.out loc
  let cursors ← s.cursors.mapM fun (key, p) => do
    let dest ← (Edit.mk loc act).rebase p
    if (lookup change.out dest).isNone then throw s!"edit lost cursor '{key}'"
    return (key, dest)
  return { s with tree := ⟨change.out, s.tree.sound.trans change.sound⟩, cursors }

/-- Hoist a maximal prefix of invariant assignments, then unswitch an
invariant test when possible. Each successful edit rebases all live cursors. -/
def licm (s : Session f) (name : String) : Except String (Session f) := do
  let c ← s.focus name
  unless kind c == "loop" do throw "licm requires a loop"
  let mut current := s
  for _ in [: (walk [] c).length] do
    let body ← current.focus name
    if (Action.hoist.run body).toOption.isSome then
      current ← current.edit name .hoist
    else
      if (Action.unswitch.run body).toOption.isSome then
        return ← current.edit name .unswitch
      break
  return current

def pin (s : Session f) (i : Nat) : Except String (Session f) := do
  if i ≥ g.slots then throw s!"slot {i} outside entry of {g.slots} slots"
  if s.registers.contains i then throw s!"slot {i} already has a register"
  if s.registers.length ≥ s.capacity then throw s!"{s.capacity} scalar registers already allocated"
  return { s with registers := s.registers ++ [i] }

def promote (s : Session f) (name role : String) : Except String (Session f) := do
  let rs := roles (← s.focus name)
  let some i := rs.lookup role |
    throw s!"no '{role}' at '{name}', available roles {rs.map Prod.fst}"
  s.pin i

def lower (s : Session f) (name : String) (opt : Passes) : Except String (Session f) := do
  unless kind (← s.focus name) == "loop" do throw s!"'{name}' must point to a loop"
  return { s with regions := (name, opt) :: s.regions }

/-- Resolve regional policies only after the final cursor update. -/
def finish (s : Session f) : Except String (Artifact f) := do
  let regions ← s.regions.mapM fun (name, opt) => do
    let path ← s.path name
    return (pathString path, opt)
  let localPaths ← s.localLoops.mapM s.path
  if let some a := s.buffer then
    if a ≥ g.buffers.length then throw s!"buffer {a} outside entry of {g.buffers.length} buffers"
    if s.registers.length > 1 && !s.writeBack then
      throw "caching a buffer alongside two scalar pins needs write-back"
  let delayPath ← s.delayed.mapM s.path
  if let some path := delayPath then
    if path.isEmpty then throw "delay requires a proper subregion"
    if localPaths.any (fun p => !(path.isPrefixOf p)) then
      throw "explicit loop allocation outside the delayed region"
  let capacity := if s.buffer.isSome && !s.writeBack then 1 else s.capacity
  let mut allocations := []
  for (path, code) in walk [] s.tree.out do
    let within := delayPath.all (fun start => start.isPrefixOf path && start != path)
    if within && !path.isEmpty && kind code == "loop" && (s.regional || localPaths.contains path) then
      allocations := (pathString path, allocateSlots code [] capacity) :: allocations
  let scope ← match s.delayed with
    | none => pure s.tree.out
    | some name => s.focus name
  let registers := if s.auto || localPaths.contains (delayPath.getD []) then
    allocateSlots scope s.registers capacity else s.registers
  if s.peer.isSome && registers.length < 2 then
    throw "two buffer pointers need two scalar pins to save registers"
  let plan : Plan := {
    outer := s.outer, loops := s.loops, cache := registers[0]?
    second := registers[1]?, extra := registers.drop 2, regions, allocations
    guarded := s.guarded || s.propagate || s.ranges, select := s.select
    peer := s.peer, limit := s.limit, delayed := delayPath.map pathString, ranges := s.ranges
    analysis := s.analysis
    writeBack := s.writeBack, buffer := s.buffer, propagate := s.propagate }
  if ok : s.tree.out.valid = true then
    if small : budget s.tree.out ≤ budget f.body then
      return ⟨⟨s.tree.out, ok⟩, plan, s.tree.sound, small,
        s.coloring.map (fun split => ⟨registers, split⟩), s.trim⟩
    else throw "schedule exceeds the original workspace"
  else throw "transformed entry fails the shape or definite-initialization checks"

end Session

inductive Command where
  | find (name pattern : String) (nth : Nat)
  | edit (name : String) (action : Action)
  | registers (count : Nat)
  | allocate
  | color (split : Bool)
  | trim
  | licm (name : String)
  | allocateLoops
  | allocateAt (name : String)
  | guarded
  | propagate
  | writeBack
  | buffer (index : Nat)
  | limit (index : Nat)
  | buffers (first second : Nat)
  | ranges
  | analyze (mode : Analysis)
  | delay (name : String)
  | select
  | pin (slot : Nat)
  | promote (name role : String)
  | lower (name : String) (opt : Passes)
  | defaults (outer loops : Passes)
  deriving Repr

abbrev Script := List Command

def Command.apply (s : Session f) : Command → Except String (Session f)
  | .find key pat n => s.find key (matchesKind pat) n
  | .edit key a => s.edit key a
  | .registers count => do
    unless 2 ≤ count && count ≤ 6 && s.registers.length ≤ count do
      throw "choose 2 to 6 registers with room for all existing pins"
    return { s with capacity := count, writeBack := true }
  | .allocate => pure { s with auto := true }
  | .color split => do
    if s.coloring.isSome then throw "choose just one of coalesce or split"
    return { s with coloring := some split }
  | .trim => pure { s with trim := true }
  | .licm key => s.licm key
  | .allocateLoops => pure { s with regional := true }
  | .allocateAt key => do
    unless kind (← s.focus key) == "loop" do throw s!"'{key}' must point to a loop"
    return { s with localLoops := key :: s.localLoops }
  | .guarded => pure { s with guarded := true }
  | .propagate => pure { s with propagate := true }
  | .writeBack => pure { s with writeBack := true }
  | .delay key => do
    if s.delayed.isSome then throw "a delayed region is already selected"
    let c ← s.focus key
    unless ["loop", "seq", "branch"].contains (kind c) do
      throw "delay targets a loop, sequence or branch"
    return { s with delayed := some key }
  | .analyze mode => pure { s with analysis := mode, ranges := true, propagate := true }
  | .ranges => pure { s with ranges := true, propagate := true }
  | .buffers a b => do
    if s.buffer.isSome then throw "a buffer is already cached"
    if a == b then throw "choose distinct buffer pointers"
    if b ≥ g.buffers.length then throw "second buffer outside entry"
    return { s with buffer := some a, peer := some b, writeBack := true }
  | .limit i => do
    if s.limit.isSome then throw "a length is already cached"
    if i ≥ g.buffers.length then throw "length outside entry"
    return { s with limit := some i }
  | .buffer i => do
    if s.buffer.isSome then throw "a buffer is already cached"
    return { s with buffer := some i }
  | .select => pure { s with select := true }
  | .pin i => s.pin i
  | .promote key role => s.promote key role
  | .lower key opt => s.lower key opt
  | .defaults outer loops => pure { s with outer, loops }

def run (f : Entry 64 g) (script : Script) : Except String (Artifact f) := do
  let mut s : Session f := {}
  for cmd in script, i in [:script.length] do
    s ← (cmd.apply s).mapError fun err => s!"step {i} ({repr cmd}): {err}"
  s.finish

end Kuno.Schedule
