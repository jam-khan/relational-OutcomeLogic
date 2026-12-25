import Kuno

/-! Resolve the public theorem guide and check documentation of the probability foundation. -/

open Lean

/-- Declarations Lean generates, or that belong to syntax rather than to the logic. -/
def skip (env : Environment) (n : Name) (ci : ConstantInfo) : Bool :=
  n.isInternalDetail || isPrivateName n || isAuxRecursor env n || isNoConfusion env n ||
  (env.getProjectionFnInfo? n).isSome || ci matches .ctorInfo _ || ci matches .recInfo _ ||
  (Meta.instanceExtension.getState env).instanceNames.contains n ||
  ci.type.getUsedConstants.any (`Lean).isPrefixOf ||
  match n with
  | .str _ s => s.startsWith "eq_" || ["eq_def", "injEq", "inj", "sizeOf_spec", "ext_iff",
      "casesOn", "recOn", "brecOn", "below", "noConfusionType", "binductionOn", "ibelow",
      "mk", "ctorIdx", "toCtorIdx", "ofNat", "ctorElimType", "go"].contains s
  | _ => false

/-- Whether the gate asks `n` for a docstring. -/
def wanted (index : NameSet) (n : Name) (ci : ConstantInfo) : Bool :=
  !(ci matches .thmInfo _) || index.contains n ||
  match n with
  | .str _ s => s.endsWith "_iff" ||
      ["quad_", "quadSem_", "prhl_"].any (fun p => s.startsWith p)
  | _ => false

run_cmd Elab.Command.liftCoreM do
  let env ← getEnv
  let guide ← IO.FS.readFile "GUIDE.md"
  let [_, indexText] := guide.splitOn "<!-- theorems -->" | throwError "missing theorem index"
  let [body, _] := indexText.splitOn "<!-- /theorems -->" | throwError "unterminated theorem index"
  let names := (body.splitOn "`").toArray.filter fun t =>
    t.startsWith "RelOL." || t.startsWith "Kuno."
  if names.isEmpty then throwError "empty theorem index"
  for name in names do
    let some i := env.getModuleIdxFor? name.toName
      | throwError "unknown indexed declaration {name}"
    let source := (toString env.header.moduleNames[i.toNat]!).replace "." "/" ++ ".lean"
    unless body.contains s!"[`{name}`]({source})" do
      throwError "the link for {name} should point to {source}"
  let index := names.foldl
    (fun s t => s.insert t.toName) {}
  let mut missing : Array Name := #[]
  let mut checked : Nat := 0
  for (n, ci) in env.constants.toList do
    let some i := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[i.toNat]!
    unless (`Kuno).isPrefixOf m do continue
    if skip env n ci then continue
    unless index.contains n || ((`Kuno.Core).isPrefixOf m && wanted index n ci) do continue
    checked := checked + 1
    if (← findDocString? env n).isNone then missing := missing.push n
  unless missing.isEmpty do
    throwError "missing docstrings:{missing.foldl (fun m n => m ++ m!"\n  {n}") m!""}"
  logInfo m!"doc gate: {names.size} indexed names and {checked} declarations documented"
