import Kuno.Schedule.Program
import Lean.Data.Json

/-! A data-only interchange format. Agents can generate a list of steps in
any language. Parsing never evaluates external Lean, Python or assembly. -/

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
    match cmd with
    | .color _ | .trim =>
      unless r.scratch do throw s!"step {i}: {step} requires the scratch contract"
    | _ => pure ()
    result := cmd :: result
  return result.reverse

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
