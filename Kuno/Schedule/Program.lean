import Kuno.Schedule.Liveness
import Kuno.Compiler.Decode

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

structure Session (f : Entry 64 g) where
  tree : Change f.body := ⟨f.body, .refl _⟩
  cursors : List (String × Path) := []
  registers : List Nat := []
  auto : Bool := false
  regional : Bool := false
  localLoops : List String := []
  guarded : Bool := false
  select : Bool := false
  writeBack : Bool := false
  buffer : Option Nat := none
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

def pin (s : Session f) (i : Nat) : Except String (Session f) := do
  if i ≥ g.slots then throw s!"slot {i} outside entry of {g.slots} slots"
  if s.registers.contains i then throw s!"slot {i} already has a register"
  if s.registers.length ≥ 2 then throw "R11 and R10 already allocated. Remove one pin"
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
  let capacity := if s.buffer.isSome && !s.writeBack then 1 else 2
  let mut allocations := []
  for (path, code) in walk [] s.tree.out do
    if !path.isEmpty && kind code == "loop" && (s.regional || localPaths.contains path) then
      allocations := (pathString path, (allocateSlots code).take capacity) :: allocations
  let registers := if s.auto || localPaths.contains [] then
    (allocateSlots s.tree.out s.registers).take capacity else s.registers
  let plan : Plan := {
    outer := s.outer, loops := s.loops, cache := registers[0]?
    second := registers[1]?, regions, allocations
    guarded := s.guarded || s.propagate, select := s.select
    writeBack := s.writeBack, buffer := s.buffer, propagate := s.propagate }
  if ok : s.tree.out.valid = true then
    if small : budget s.tree.out ≤ budget f.body then
      return ⟨⟨s.tree.out, ok⟩, plan, s.tree.sound, small⟩
    else throw "schedule exceeds the original workspace"
  else throw "transformed entry fails the shape or definite-initialization checks"

end Session

inductive Command where
  | find (name pattern : String) (nth : Nat)
  | edit (name : String) (action : Action)
  | allocate
  | allocateLoops
  | allocateAt (name : String)
  | guarded
  | propagate
  | writeBack
  | buffer (index : Nat)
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
  | .allocate => pure { s with auto := true }
  | .allocateLoops => pure { s with regional := true }
  | .allocateAt key => do
    unless kind (← s.focus key) == "loop" do throw s!"'{key}' must point to a loop"
    return { s with localLoops := key :: s.localLoops }
  | .guarded => pure { s with guarded := true }
  | .propagate => pure { s with propagate := true }
  | .writeBack => pure { s with writeBack := true }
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
