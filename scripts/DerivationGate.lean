import RelationalOutcomeLogic

/-!
Check both model instances, exercise the public tactics, and inspect proof
dependencies of representative derivations separately from the semantic clients.
-/

open RelOL
open RelOL.Generic (Derives)
open scoped ENNReal

universe u

section Instances

example (P Q : RelOL.RAssn State State) (c d : RelOL.Cmd) :
    Derives P c d Q ↔ ⦃P⦄ c ~ d ⦃Q⦄ := Generic.derives_iff_quad

example {α β : Type u} (P Q : Prob.RAssn α β) (c : Prob.Cmd α) (d : Prob.Cmd β) :
    Derives P c d Q ↔ Generic.quad P (Generic.sem c) (Generic.sem d) Q :=
  Generic.derives_iff_quad

end Instances

section Tactics

-- A coupling contains an existential joint. Opening it as an arbitrary
-- shared witness would destroy the information needed by the sampling rule.
example (c : Prob.Cmd Bool) (d : Prob.Cmd ℕ) (R S : Bool → ℕ → Prop)
    (h : Derives (Generic.couple R) c d (Generic.couple S)) :
    Derives (Generic.couple R) c d (Generic.couple S) := by
  fail_if_success rol_step
  exact h

example (P Q : RelOL.RAssn Bool ℕ) :
    Generic.entail (Generic.both P Q) (Generic.both Q P) := by rol_entail

example (P : ℕ → Prob.RAssn Bool ℕ) :
    Generic.entail (Generic.existsA fun i => Generic.both (P i) (Prob.massEq 1 1))
      (Prob.massEq 1 1) := by rol_entail

example (P : Prop) (Q : Prob.RAssn Bool ℕ) :
    Derives (Generic.existsA fun _ : P => Q) .skip .skip Q := by rol

example (k : Bool → Weight Bool)
    (hk : ∀ a, Weight.IsProbability (k a)) (r : ℝ≥0∞) :
    Derives (Prob.scale r (Prob.massEq 1 1)) (.act k) (.act k)
      (Prob.scale r (Prob.massEq 1 1)) := by
  rol

example (g : Bool → Prop) :
    Derives (Generic.couple Eq : Prob.RAssn Bool Bool) (.ite g .skip .skip)
      (.ite g .skip .skip) (Generic.couple Eq) := by
  rol_step
  · rintro a _ rfl
    exact Iff.rfl
  · exact .skip_of_entail (Generic.couple_mono fun _ _ h => h.1)
  · exact .skip_of_entail (Generic.couple_mono fun _ _ h => h.1)

example (f : Bool → ℝ≥0∞) (r : ℝ≥0∞) :
    Derives (Prob.expectationLe f f r r) (.act Weight.pure) (.act Weight.pure)
      (Prob.expectationLe f f r r) := by rol

example (k : Bool → Weight Bool) (l : ℕ → Weight ℕ) :
    Derives (Generic.onSupport (fun _ => True) (fun _ => True)) (.act k) (.act l)
      (Generic.both Generic.rtop (Generic.onSupport (fun _ => True) (fun _ => True))) := by rol

example (P : Set Bool → Set ℕ → Prop) (g : Bool → Bool) (h : ℕ → ℕ)
    (R : Bool → ℕ → Prop) (c : Generic.Cmd Set Bool) (d : Generic.Cmd Set ℕ)
    (mid : Derives P c d (atom fun x y => R (g x) (h y))) :
    Derives P (.seq c (.assign g)) (.seq d (.assign h)) (atom R) := by
  rol_step
  exact mid

example (r : ℝ≥0∞) (f : Bool → ℝ≥0∞) (g : ℕ → ℝ≥0∞) :
    Generic.entail (Prob.scale r (Prob.expectationLe f g 1 2))
      (Prob.expectationLe f g (r * 1) (r * 2)) := by rol_entail

example (μ : Weight Bool) (r : ℝ≥0∞) (n : ℕ) :
    OutcomeModel.SupportedIn (fun x : ℕ × Bool => x.1 = n)
      (r • Prob.pushforward (fun b => (n, b)) μ) := by rol_support

example (R : Bool → ℕ → Prop) (k : Bool → Weight Bool)
    (hk : ∀ a, Weight.IsProbability (k a))
    (pres : ∀ a b, R a b → ∀ t ∈ Weight.support (k a), R t b) :
    Derives (Generic.couple R) (.act k) .skip (Generic.couple R) := by rol

end Tactics

open Lean

-- Traverse library declarations, including local helper proofs and their types.
-- Primitive kernel facts, assertion reasoning and algebra remain available.
run_cmd Elab.Command.liftCoreM do
  let env ← getEnv
  let proofs := [
    ``RelOL.choice_copy_derivation,
    ``RelOL.retry_exit_derivation,
    ``RelOL.Prob.Examples.fair_choice_left_derivation,
    ``RelOL.Prob.PRHLExamples.sample_then_negate_derivation,
    ``RelOL.Prob.LoopExamples.retry_opposite_derivation,
    ``RelOL.Prob.OutcomeLoops.Rejection.trial_derivation,
    ``RelOL.Prob.OutcomeLoops.Rejection.loop_derivation,
    ``RelOL.Prob.Search.search_derivation]
  let banned := [``Generic.sem, ``Generic.loopSem, ``Generic.loopIter,
    ``Derives.sound, ``Derives.complete, ``Generic.derives_iff_quad]
  for proof in proofs do
    let some root := env.find? proof | throwError "missing derivation {proof}"
    unless root.type.getForallBody.isAppOf ``Derives do
      throwError "{proof} must prove a command derivation"
    let mut todo := [proof]
    let mut seen : NameSet := {}
    while let name :: rest := todo do
      todo := rest
      if seen.contains name then continue
      seen := seen.insert name
      let some i := env.getModuleIdxFor? name | continue
      let modName := env.header.moduleNames[i.toNat]!
      unless (`RelationalOutcomeLogic).isPrefixOf modName do continue
      if banned.contains name || modName == `RelationalOutcomeLogic.Generic.Completeness then
        throwError "{proof} depends on {name} via {modName}"
      let some ci := env.find? name | continue
      todo := ci.getUsedConstantsAsSet.toList ++ todo
  logInfo m!"derivation gate: {proofs.length} proofs independent of completeness and command semantics"
