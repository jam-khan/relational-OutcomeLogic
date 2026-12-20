import ProofStudy
import Lean.Util.NumObjs

/-! Audit the ticket and stateful proofs before optionally timing their kernel checks.
Every replay starts from the same immutable environment and discards its extension. -/

open Lean Kuno Kuno.Study

private def methods := [`Kuno.Study.Direct, `Kuno.Study.Relational, `Kuno.Study.Equational]
private def goals := [(`shuffle, ``Shuffle.Laws), (`subset, ``Subset.Laws),
  (`weighted, ``WeightedLaw), (`ranked, ``RankedLaw), (`publicProposal, ``PublicLaw),
  (`rejects, ``Counter.Invalid), (`compiled, ``Contracts)]

private def dependencies (env : Environment) (root : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := [root]
  while let n :: rest := todo do
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    let some i := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[i.toNat]!
    unless [`ProofStudy, `Kuno, `RelationalOutcomeLogic].any (·.isPrefixOf m) do continue
    let some ci := env.find? n | continue
    todo := ci.getUsedConstantsAsSet.toList ++ todo
  return seen

open Reservoir in
private def auditReservoir (env : Environment) : CoreM Unit := do
  for n in [``Reservoir.Direct.correct, ``Reservoir.Relational.correct] do
    let some (.thmInfo th) := env.find? n | throwError "missing theorem {n}"
    unless th.type.isConstOf ``Goal do throwError "wrong reservoir goal for {n}"
    let seen := dependencies env n
    let direct := n == ``Reservoir.Direct.correct
    let forbidden := if direct then [``RelOL.Generic.Derives] else
      [``Reservoir.Direct.correct, ``RelOL.Algebra.Weighted.bind_loopSem_reconstruction,
       `RelOL.Generic.Derives.complete]
    let required := if direct then [``RelOL.Algebra.Weighted.bind_loopSem_reconstruction] else
      [``RelOL.Generic.Derives.lifted_act, ``RelOL.Generic.Derives.seq,
       ``RelOL.Generic.Derives.while_closed, ``RelOL.Generic.Derives.sound]
    for dep in forbidden do
      if seen.contains dep then throwError "{n} used {dep}"
    for dep in ``Reservoir.grow :: ``Reservoir.split :: ``Reservoir.guard :: required do
      unless seen.contains dep do throwError "{n} missing {dep}"

private def audit (env : Environment) : CoreM Unit := do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for (n, _) in env.constants.toList do
    let some i := env.getModuleIdxFor? n | continue
    unless (`ProofStudy).isPrefixOf env.header.moduleNames[i.toNat]! do continue
    for ax in ← collectAxioms n do
      unless allowed.contains ax do throwError "{n} depends on {ax}"
  for method in methods do
    for (goal, type) in goals do
      let n := method ++ goal
      let some (.thmInfo th) := env.find? n | throwError "missing theorem {n}"
      unless th.type.isAppOf type do throwError "wrong contract for {n}"
      let seen := dependencies env n
      for dep in seen.toList do
        if methods.any (fun m => m != method && m.isPrefixOf dep) then
          throwError "{n} depends on another method via {dep}"
      for dep in [``Shuffle.ticketLaws, ``Shuffle.tickets, ``Subset.ticketLaws,
          ``Subset.floydTickets, ``Subset.complementTickets, ``Subset.slotTickets,
          ``Lang.Programs.Weighted.Blocks.tickets, ``Speculative.rankedProof] do
        if seen.contains dep then throwError "{n} reuses a completed answer via {dep}"
      if method != `Kuno.Study.Relational then
        for dep in [``Logic.Draws, ``Logic.fuseTickets, ``RelOL.Generic.Derives,
            ``RelOL.Generic.Derives.sound] do
          if seen.contains dep then throwError "{n} uses pRelOL via {dep}"
      let required := if goal == `compiled then
          [``Proofs.compiled, method ++ `shuffle, method ++ `subset,
           method ++ `weighted, method ++ `ranked]
        else if goal == `rejects then
          [``Separates.ne, ``Counter.shuffle, ``Counter.subset, ``Counter.weighted, ``Counter.ranked]
        else if method == `Kuno.Study.Relational then [``Logic.fuseTickets, ``Logic.Draws.sound]
        else if method == `Kuno.Study.Equational then [``Equational.Rewrite.sound]
        else [``RelOL.Prob.pushforward_equiv]
      for dep in required do
        unless seen.contains dep do throwError "{n} missing {dep}"
  auditReservoir env
  logInfo "Proof study gate passed (contracts, dependencies and axioms)"

private def replay (env : Kernel.Environment) (th : TheoremVal) (round : Nat) : IO Nat := do
  let decl := Declaration.thmDecl { th with name := .num (`ProofReplay ++ th.name) round }
  let start ← IO.monoNanosNow
  let .ok _ := env.addDeclCore 0 0 decl none | throw <| IO.userError s!"kernel rejected {th.name}"
  let stop ← IO.monoNanosNow
  return stop - start

private def measureStudy (env : Environment) (rounds : Nat) : CoreM Unit := do
  let mut names := #[]
  for (goal, _) in goals do
    for method in methods do names := names.push (method ++ goal)
  names := names ++ #[``Direct.uniformImage, ``Direct.marginal, ``Relational.continueDraw,
    ``Equational.Rewrite.sound, ``Equational.Rewrite.erase, ``Equational.Rewrite.bind,
    ``Proofs.compiled, ``matchPublic, ``Separates.ne, ``Counter.reject,
    ``Counter.shuffle, ``Counter.subset, ``Counter.valid, ``Counter.weighted, ``Counter.ranked,
    ``Shuffle.swap_arrange, ``Shuffle.Laws.one_swap, ``Shuffle.Laws.uniform_finish,
    ``Subset.slotRelabel, ``Subset.SetLaws.retain, ``Subset.SetLaws.ideal_uniform, ``Subset.Laws.limit,
    ``Lang.Programs.Weighted.Blocks.source, ``Lang.Programs.Weighted.Blocks.target,
    ``Speculative.match_reply, ``Speculative.ranked_implementations]
  if (← IO.getEnv "KUNO_RESERVOIR") == some "1" then
    names := #[``Reservoir.Direct.correct, ``Reservoir.Relational.derivation,
      ``Reservoir.Relational.correct, ``Reservoir.Relational.while_lifted,
      ``Reservoir.seed_support, ``Reservoir.guard, ``Reservoir.grow, ``Reservoir.split,
      ``Reservoir.progress, ``Reservoir.visible, ``Reservoir.total,
      ``Reservoir.Counterexample.marginals, ``Reservoir.Counterexample.joint]
  let mut proofs := #[]
  let kernel := env.toKernelEnv
  for n in names do
    let some (.thmInfo th) := env.find? n | throwError "missing theorem {n}"
    let some r ← findDeclarationRanges? n | throwError "missing source range {n}"
    let lines := r.range.endPos.line + 1 - r.selectionRange.pos.line
    let nodes ← th.value.numObjs
    IO.println s!"proof,{n},{lines},{nodes}"
    proofs := proofs.push th
    discard <| replay kernel th 0
  -- Rotate the first theorem so the same case does not always lead a pass.
  for r in [:rounds] do
    for k in [:proofs.size] do
      let th := proofs[(k + r) % proofs.size]!
      let elapsed ← replay kernel th (r+1)
      IO.println s!"time,{th.name},{r+1},{elapsed}"

set_option maxHeartbeats 0 in
run_cmd Elab.Command.liftCoreM do
  let env ← getEnv
  audit env
  if let some raw ← IO.getEnv "KUNO_PROOF_ROUNDS" then
    let some rounds := raw.toNat? | throwError "invalid round count"
    measureStudy env rounds
