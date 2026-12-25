import Kuno.Scheduling.Liveness
import Kuno.Word.Logic
import Lean.Data.Json

/-! # Scheduling and compiled guarantees -/

/-!
## Building and checking a schedule

A schedule can be computed by arbitrary policy code. Each successful
edit carries its local proof, and finalization checks the original ABI.
-/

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

/-- Decode the original result even when a schedule reuses dead private frame slots. -/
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
    if within && !path.isEmpty && kind code == "loop" &&
        (s.regional || localPaths.contains path) then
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

/-- Both recipe formats require an explicit scratch convention before a
schedule may reuse or trim private cells. -/
def Script.checkFrame (script : Script) (scratch : Bool) : Except String Unit := do
  unless scratch do
    for cmd in script, i in [:script.length] do
      match cmd with
      | .color _ | .trim => throw s!"step {i}: {repr cmd} requires the scratch contract"
      | _ => pure ()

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

/-!
## JSON recipes

A data-only interchange format. Agents can generate a list of steps in
any language. Parsing never evaluates external Lean, Python or assembly.
-/

namespace Kuno.Schedule
open Lean
open Kuno.Compiler

structure Recipe where
  entry : String
  name : String
  steps : List (List String)
  scratch? : Option Bool := none
  deriving FromJson, ToJson

def Recipe.scratch (r : Recipe) := r.scratch?.getD false

private def number (s : String) : Except String Nat := do
  let some i := s.toNat? | throw s!"expected an unsigned slot or occurrence, got '{s}'"
  return i

private def basePasses : String → Except String Passes
  | "fast" => pure {}
  | "compact" => pure { reorder := true }
  | "baseline" => pure Plan.baseline.outer
  | "branch" => pure { direct := false }
  | "direct" => pure { fallthrough := false }
  | s => throw s!"unknown lowering '{s}'"

/-- Modifiers work for the whole entry or a single selected loop. -/
private def passes (s : String) : Except String Passes := do
  let base :: mods := s.splitOn "+" | throw "missing lowering"
  let mut opt ← basePasses base
  for mod in mods do
    match mod with
    | "temps" => opt := { opt with temps := true }
    | "stride" => opt := { opt with stride := true }
    | "dest" => opt := { opt with dest := true }
    | "inplace" => opt := { opt with inplace := true }
    | "flow" => opt := { opt with flow := true }
    | "reuse" => opt := { opt with reuse := true }
    | "pressure" => opt := { opt with pressure := true }
    | "safe" => opt := { opt with safe := true }
    | "draw" => opt := { opt with draw := true }
    | "pipeline" => opt := { opt with pipeline := true }
    | "fold" => opt := { opt with foldInputs := true }
    | _ => throw s!"unknown lowering modifier '{mod}'"
  return opt

def parseCommand : List String → Except String Command
  | ["find", key, pattern] => pure (.find key pattern 0)
  | ["find", key, pattern, nth] => do return .find key pattern (← number nth)
  | ["licm", key] => pure (.licm key)
  | ["nonempty", key] => pure (.edit key .nonempty)
  | ["version", key, i] => do return .edit key (.version (← number i))
  | ["unswitch", key] => pure (.edit key .unswitch)
  | ["delay", key] => pure (.delay key)
  | ["samples"] => pure (.analyze .sample)
  | ["paired"] => pure (.analyze .paired)
  | ["ranges"] => pure .ranges
  | ["limit", i] => do return .limit (← number i)
  | ["buffers", a, b] => do return .buffers (← number a) (← number b)
  | ["peel", key] => pure (.edit key .peel)
  | ["unroll", key] => pure (.edit key .unroll)
  | ["group", key] => pure (.edit key .group)
  | ["swap", key] => pure (.edit key .swap)
  | ["dead", key] => pure (.edit key .dead)
  | ["hoist", key] => pure (.edit key .hoist)
  | ["forward", key] => pure (.edit key .forward)
  | ["registers", count] => do return .registers (← number count)
  | ["coalesce"] => pure (.color false)
  | ["split"] => pure (.color true)
  | ["trim"] => pure .trim
  | ["allocate"] => pure .allocate
  | ["allocate", key] => pure (.allocateAt key)
  | ["allocate-loops"] => pure .allocateLoops
  | ["guarded"] => pure .guarded
  | ["propagate"] => pure .propagate
  | ["write-back"] => pure .writeBack
  | ["buffer", i] => do return .buffer (← number i)
  | ["select"] => pure .select
  | ["pin", i] => do return .pin (← number i)
  | ["promote", key, role] => pure (.promote key role)
  | ["lower", key, opt] => do return .lower key (← passes opt)
  | ["defaults", outer, loops] => do return .defaults (← passes outer) (← passes loops)
  | args => throw s!"unknown command or incorrect arity: {args}"

def Recipe.script (r : Recipe) : Except String Script := do
  unless !r.name.isEmpty && r.name.length ≤ 64 &&
      r.name.toList.all (fun c => c.isAlphanum || c == '_') do
    throw "use 1–64 letters, digits or underscores for a schedule name"
  let mut result := []
  for step in r.steps, i in [:r.steps.length] do
    let cmd ← (parseCommand step).mapError fun err => s!"step {i}: {err}"
    result := cmd :: result
  let script := result.reverse
  Script.checkFrame script r.scratch
  return script

/-- Preorder indices distinguish occurrences with the same pattern. -/
def inspectTree {g : Lang.Shape} (tree : Code g) : Json := Id.run do
  let mut rows := #[]
  let mut counts : List String := []
  let ranges := flow [] [] tree
  for (p, c) in walk [] tree do
    let (before, after) := (ranges.lookup p).getD ([], [])
    let info := effects c
    let patterns := [kind c] ++ if (searchRoles c).isSome then ["search"] else []
    let queries := Json.mkObj (patterns.map fun pat => (pat, toJson (counts.count pat)))
    counts := patterns ++ counts
    rows := rows.push (Json.mkObj [
      ("path", toJson (pathString p)), ("find", queries),
      ("hoist", toJson (Action.hoist.run c).toOption.isSome),
      ("unswitch", toJson (Action.unswitch.run c).toOption.isSome),
      ("roles", Json.mkObj ((roles c).map fun (r, i) => (r, toJson i))),
      ("liveIn", toJson before), ("liveOut", toJson after),
      ("liveInOnly", toJson (before.filter fun x => !after.contains x)),
      ("liveCount", toJson (max before.length after.length)),
      ("allocation", toJson (allocateSlots c)), ("extended", toJson (allocateSlots c [] 6)),
      ("reads", toJson info.reads), ("writes", toJson info.writes),
      ("loads", toJson info.loads), ("stores", toJson info.stores),
      ("tape", toJson info.tape), ("mayFault", toJson info.fault),
      ("mayExit", toJson info.exits)])
  return .arr rows

end Kuno.Schedule

/-! ## Finite input laws and machine answers -/

namespace Kuno.Compiler

open Lang RelOL RelOL.Prob

/-- A total tape specification determines both the pRelOL finite input law
and the machine answer on each tape representable by the caller. -/
theorem finite_correct {g : Shape} (f : Entry 64 g) (fit : TagsFit g) (s : Store 64 g)
    (out : Tape 64 → Result 64)
    (run : ∀ xs, ∃ t, Exec f.body { store := s, tape := xs } t ∧ t.result = out xs) :
    (∀ k, finiteLaw f.body s k = pushforward out (iid (uniform (2 ^ 64)) k)) ∧
    ∀ xs, Implements f { store := s, tape := xs } (out xs) := by
  refine ⟨fun k => finiteLaw_of_exec _ _ k _ run, fun xs => ?_⟩
  obtain ⟨t, ht, eq⟩ := run xs
  rw [← eq]
  exact implements_of_exec f fit ht

end Kuno.Compiler

/-!
## Composing rewrites with schedules

A law rewrite is allowed only at an entry boundary with a declared
observation. Exact schedules can follow it without changing the observation.
-/

namespace Kuno.Schedule
open Lang RelOL RelOL.Prob
open scoped ENNReal

variable {g : Shape} {f : Entry 64 g} {β : Type}

theorem Same.tape {a b : Code g} (eq : Same a b) (s : State 64 g) :
    sem (interpret .tape a) s = sem (interpret .tape b) s := by
  by_cases run : ∃ t, Exec a s t
  · obtain ⟨t, r⟩ := run
    rw [r.tape_sem, ((eq s t).mp r).tape_sem]
  · rw [tape_diverges run, tape_diverges (c := b) (s := s)]
    exact fun ⟨t, r⟩ => run ⟨t, (eq s t).mpr r⟩

theorem Same.finite {a b : Code g} (eq : Same a b) (s : Store 64 g) (k : ℕ) :
    finiteLaw a s k = finiteLaw b s k := by
  unfold finiteLaw
  exact Weight.bind_congr_on_support _ fun _ _ => congrArg (pushforward State.result) (eq.tape _)

/-- Exact schedules also preserve fresh draws and all cursor costs. -/
theorem Same.supply {a b : Code g} (eq : Same a b) (s : Store 64 g) (u : Supply 64) :
    u.law a s = u.law b s := by
  have replay (xs : Tape 64) :
      Supply.law a s (.replay xs) = Supply.law b s (.replay xs) :=
    congrArg (pushforward State.result) (eq.tape { store := s, tape := xs })
  by_cases live : s.control.needs = false
  · exact u.eq_of_replay live replay
  cases u with
  | replay xs => exact replay xs
  | finite k => exact eq.finite s k
  | fresh =>
    have stop : ({ store := s } : State 64 g).active = false := by
      cases h : s.control <;> simp [h, Control.needs, State.active] at live ⊢
    simp only [Supply.law, freshLaw, sem_stopped .fresh _ _ stop]

/-- After a probabilistic change, scheduling preserves its expected savings. -/
theorem Artifact.preserves {I : Contract 64 g β} {src : Code g} {n : ℝ≥0∞}
    (a : Artifact f) (proof : Logic.Improves I src f.body n) :
    Logic.Improves I src a.entry.body n where
  same s u ok := by rw [← a.same.supply]; exact proof.same s u ok
  total := proof.total
  finite := proof.finite
  bound s u ok := by rw [← a.same.supply]; exact proof.bound s u ok

/-- A scheduled implementation preserves the public law and the expected
word saving. The charge is the cursor decoded from the machine answer. -/
theorem Artifact.compiledImprovement {I : Contract 64 g β} {src : Code g} {n : ℝ≥0∞}
    (a : Artifact f) (proof : Logic.Improves I src f.body n)
    (s : Store 64 g) (k : ℕ) (ok : I.allowed s (.finite k))
    (fit : Compiler.TagsFit g) (out : Tape 64 → Result 64)
    (total : ∀ xs, ∃ t, Exec f.body { store := s, tape := xs } t ∧ t.result = out xs) :
    let answers := pushforward out (iid (uniform (2 ^ 64)) k)
    pushforward I.observe (finiteLaw src s k) = pushforward I.observe answers ∧
    exitWords answers + n ≤ exitWords (finiteLaw src s k) ∧
    ∀ xs, Compiler.Implements a.entry { store := s, tape := xs } (out xs) := by
  obtain ⟨laws, runs⟩ := Compiler.finite_correct a.entry fit s out fun xs => by
    obtain ⟨t, run, eq⟩ := total xs
    exact ⟨t, (a.same _ _).mp run, eq⟩
  have kept := a.preserves proof
  dsimp only
  rw [← laws k]
  exact ⟨kept.same s (.finite k) ok, kept.bound s (.finite k) ok, runs⟩

/-- The caller chooses what is public and the admissible input distribution.
The optimized entry can have a different cursor or private store. -/
structure Rule (source : Entry 64 g) (observe : Result 64 → β)
    (allowed : Store 64 g → ℕ → Prop) where
  target : Entry 64 g
  law : ∀ s k, allowed s k → pushforward observe (finiteLaw source.body s k) =
    pushforward observe (finiteLaw target.body s k)

variable {obs : Result 64 → β} {allowed : Store 64 g → ℕ → Prop}

/-- Export the finite part of an observation contract with its input conditions. -/
def Rule.ofEquivalent (source target : Entry 64 g) {I : Contract 64 g β}
    (law : I.Equivalent source.body target.body) :
    Rule source I.observe (fun s k => I.allowed s (.finite k)) where
  target := target
  law s k ok := law s (.finite k) ok

/-- A pRelOL derivation supplies the same input to the scheduler. -/
def Rule.ofProof (source target : Entry 64 g) {I : Contract 64 g β}
    (proof : Logic.Proves I source.body target.body) :
    Rule source I.observe (fun s k => I.allowed s (.finite k)) :=
  Rule.ofEquivalent source target proof.sound

/-- View the result through a further public projection. -/
def Rule.map {γ : Type} (r : Rule f obs allowed) (view : β → γ) :
    Rule f (view ∘ obs) allowed where
  target := r.target
  law s k ok := by
    have e := congrArg (pushforward view) (r.law s k ok)
    rw [pushforward_pushforward, pushforward_pushforward] at e
    exact e

/-- Extend a finite-buffer rewrite to a contract for adaptive callers.
Detecting requests allows passage to the fresh-input limit. -/
theorem Rule.equivalent (r : Rule f obs allowed) (needs : β → Bool)
    (detect : ∀ x, needs (obs x) = x.control.needs) :
    (Contract.buffered obs allowed).Equivalent f.body r.target.body := by
  intro s u ok
  cases u with
  | replay => exact False.elim ok
  | finite k => exact r.law s k ok
  | fresh =>
    obtain ⟨live, start, valid⟩ := ok
    exact fresh_of_finite live obs needs detect start fun k hk => r.law s k (valid k hk)

/-- Chain two law rewrites only under the same observation and input contract. -/
def Rule.follow (r : Rule f obs allowed) (next : Rule r.target obs allowed) :
    Rule f obs allowed where
  target := next.target
  law s k ok := (r.law s k ok).trans (next.law s k ok)

/-- Exact compilation choices can be made after sampling decisions. -/
def Rule.schedule (r : Rule f obs allowed) (a : Artifact r.target) : Rule f obs allowed where
  target := a.entry
  law := fun s k ok => by rw [r.law s k ok, a.same.finite]

/-- At every representable tape, the selected code implements the optimized
answer. The law of those answers agrees after the authorized projection. -/
theorem Rule.compiled (r : Rule f obs allowed) (s : Store 64 g) (k : ℕ) (ok : allowed s k)
    (fit : Compiler.TagsFit g) (out : Tape 64 → Result 64)
    (total : ∀ xs, ∃ t, Exec r.target.body { store := s, tape := xs } t ∧ t.result = out xs) :
    pushforward obs (finiteLaw f.body s k) =
      pushforward (obs ∘ out) (iid (uniform (2 ^ 64)) k) ∧
    ∀ xs, Compiler.Implements r.target { store := s, tape := xs } (out xs) := by
  obtain ⟨laws, runs⟩ := Compiler.finite_correct r.target fit s out total
  refine ⟨?_, runs⟩
  rw [r.law _ _ ok, laws, pushforward_pushforward]
  rfl

open Compiler in
/-- Combine a sampling rule with a scheduled scratch-frame implementation.
The projected law is the source law. The machine returns the entire optimized
answer on each tape, including the optimized cursor and checkpoint fields. -/
theorem Rule.compiledScratch (r : Rule f obs allowed) (a : Artifact r.target)
    (s : Store 64 g) (k : ℕ) (ok : allowed s k) (fit : TagsFit g) (out : Tape 64 → Result 64)
    (total : ∀ xs, ∃ t, Exec r.target.body { store := s, tape := xs } t ∧ t.result = out xs) :
    pushforward obs (finiteLaw f.body s k) =
      pushforward (obs ∘ out) (iid (uniform (2 ^ 64)) k) ∧
    ∀ xs, ∃ t, Exec r.target.body { store := s, tape := xs } t ∧ t.result = out xs ∧
      ∀ (name : String) [Kraken.WellFormedLayout (a.scratchCode name)]
        (e : Env g), Input e r.target { store := s, tape := xs } →
        CallSpec (a.scratchCode name) (some name) e.ra (fun m => m = e.entry)
          (fun _ m => Final e t m true ∧ decode e m = some (out xs))
          (by simp [Artifact.scratchCode, compileWith, Kraken.Program.labels, mark]) := by
  refine ⟨(r.compiled s k ok fit out total).1, fun xs => ?_⟩
  obtain ⟨t, run, eq⟩ := total xs
  refine ⟨t, run, eq, ?_⟩
  rw [← eq]
  exact fun name _ _ init => a.scratch_correct name fit init run

end Kuno.Schedule

/-! ## Calls with different inputs, workspace layouts and observations -/

namespace Kuno.Schedule
open Lang RelOL RelOL.Prob
variable {g h j : Shape} {β γ : Type}

/-- Each implementation prepares its own buffers and exports the same public type. -/
structure Call (g : Shape) (β : Type) where
  entry : Entry 64 g
  store : Store 64 g
  view : Result 64 → β

/-- Count caller data words, including the output. Tape and compiler stack are separate. -/
def Call.words (c : Call g β) : ℕ := (c.store.mem.toArray.toList.map Array.size).sum

noncomputable def Call.law (c : Call g β) (u : Supply 64) : Weight β :=
  pushforward c.view (u.law c.entry.body c.store)

/-- A chain fixes the random supply and caller budget. Its intermediate endpoints
must agree on the entire call, including the observation of private storage. -/
structure Chain (u : Supply 64) (capacity : ℕ) (a : Call g β) (b : Call h β) : Prop where
  source : a.words ≤ capacity
  target : b.words ≤ capacity
  law : a.law u = b.law u

variable {a : Call g β} {b : Call h β} {c : Call j β} {u : Supply 64} {cap : ℕ}

theorem Chain.follow (ab : Chain u cap a b) (bc : Chain u cap b c) : Chain u cap a c :=
  ⟨ab.source, bc.target, ab.law.trans bc.law⟩

/-- Only the public reply may be passed to a downstream randomized computation. -/
theorem Chain.bind (ab : Chain u cap a b) (use : β → Weight γ) :
    Weight.bind (a.law u) use = Weight.bind (b.law u) use := by rw [ab.law]

theorem Chain.map (ab : Chain u cap a b) (f : β → γ) :
    Chain u cap {a with view := f ∘ a.view} {b with view := f ∘ b.view} := by
  refine ⟨ab.source, ab.target, ?_⟩
  have eq := congrArg (pushforward f) ab.law
  simp only [Call.law, pushforward_pushforward] at eq
  exact eq

theorem Chain.schedule (ab : Chain u cap a b) (plan : Artifact b.entry) :
    Chain u cap a {b with entry := plan.entry} := by
  exact ab.follow ⟨ab.target, ab.target, congrArg (pushforward b.view)
    (plan.same.supply b.store u)⟩

/-- Admit an existing finite-buffer rule as one step in a larger chain. -/
theorem Rule.chain {src : Entry 64 g} {obs : Result 64 → β}
    {allowed : Store 64 g → ℕ → Prop} (r : Rule src obs allowed)
    (s : Store 64 g) (k : ℕ) (ok : allowed s k) (room : (Call.mk src s obs).words ≤ cap) :
    Chain (.finite k) cap ⟨src,s,obs⟩ ⟨r.target,s,obs⟩ :=
  ⟨room,room,r.law s k ok⟩

/-- Lift a coupling on identical tapes across two different buffer conventions.
Both views must distinguish refill requests before taking a fresh-input limit. -/
theorem Call.ofReplay (a : Call g β) (b : Call h β)
    (liveA : a.store.control.needs = false) (liveB : b.store.control.needs = false)
    (needs : β → Bool) (da : ∀ r, needs (a.view r) = r.control.needs)
    (db : ∀ r, needs (b.view r) = r.control.needs)
    (same : ∀ xs, a.law (.replay xs) = b.law (.replay xs)) (supply : Supply 64) :
    a.law supply = b.law supply := by
  have finite (k : ℕ) : pushforward a.view (finiteLaw a.entry.body a.store k) =
      pushforward b.view (finiteLaw b.entry.body b.store k) := by
    unfold finiteLaw pushforward
    rw [Weight.bind_assoc, Weight.bind_assoc]
    exact Weight.bind_congr_on_support _ fun xs _ => same xs
  cases supply with
  | replay => exact same _
  | finite => exact finite _
  | fresh =>
    simp only [law, Supply.law]
    rw [fresh_observed _ liveA _ needs da 0, fresh_observed _ liveB _ needs db 0]
    exact iSup_congr fun k => by rw [finite]

end Kuno.Schedule
