import RelationalOutcomeLogic

/-! Fails unless every public library definition, rule (`quad_`, `prhl_`, `rhl_`, `triple_`),
characterization (`*_iff`) and theorem-index name carries a docstring. Examples are exempt. -/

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
      ["quad_", "quadSem_", "prhl_", "rhl_", "triple_"].any (fun p => s.startsWith p)
  | _ => false

run_cmd Elab.Command.liftCoreM do
  let env ← getEnv
  let text ← IO.FS.readFile "docs/theorem-index.md"
  let body := (text.splitOn "## Renames")[0]!
  let names := (body.splitOn "`").toArray.filter fun t =>
    t.startsWith "RelOL." || t.startsWith "OL."
  let index := names.foldl
    (fun s t => s.insert t.toName) {}
  let mut missing : Array Name := #[]
  let mut checked : Nat := 0
  for (n, ci) in env.constants.toList do
    let some i := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[i.toNat]!
    unless (`RelationalOutcomeLogic).isPrefixOf m do continue
    if (`RelationalOutcomeLogic.Examples).isPrefixOf m || skip env n ci then continue
    unless wanted index n ci do continue
    checked := checked + 1
    if (← findDocString? env n).isNone then missing := missing.push n
  unless missing.isEmpty do
    throwError "missing docstrings:{missing.foldl (fun m n => m ++ m!"\n  {n}") m!""}"
  logInfo m!"doc gate: {checked} declarations documented"
