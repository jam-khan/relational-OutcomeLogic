import RelationalOutcomeLogic.Examples.Probability.ParallelSampling.Correctness
import RelationalOutcomeLogic.Examples.Probability.ParallelSampling.Faults

/-!
# Generations

Version validation for speculative look-ahead, and adaptive generations by
relational sequencing.
-/

/-!
## Version validation for speculative look-ahead

The reconstruction invariant gives an outstanding sample its generating law
conditional on the public version context. Validation inspects only versions,
never the sampled value. Matching kernels permit reuse; a mismatch discards a
normalized sample and executes the current kernel. This local rule composes with
generation contracts. It does not justify reusing a sample whose conditional law
has changed through sample-dependent choice of the context.
-/

namespace RelOL.Prob.ParallelSampling

variable {ι α : Type}

noncomputable section

structure VersionContext (ι : Type) where
  generated : ι
  required : ι

/-- The hidden sample's conditional reconstruction, given the public versions. -/
def versionBuffer (law : ι → Weight α) (c : VersionContext ι) :
    Weight (VersionContext ι × α) :=
  pushforward (fun x => (c, x)) (law c.generated)

/-- Validation is deliberately a function of versions alone. -/
def validateLookahead (law : ι → Weight α) (valid : ι → ι → Bool)
    (s : VersionContext ι × α) : Weight α :=
  if valid s.1.generated s.1.required then Weight.pure s.2 else law s.1.required

theorem validation_square (law : ι → Weight α)
    (hlaw : ∀ v, Weight.IsProbability (law v))
    (valid : ι → ι → Bool)
    (hsound : ∀ old current, valid old current = true → law old = law current)
    (c : VersionContext ι) :
    Weight.bind (versionBuffer law c) (validateLookahead law valid) = law c.required := by
  rw [versionBuffer, bind_pushforward]
  unfold validateLookahead
  cases hv : valid c.generated c.required with
  | false =>
      simp only [hv, Bool.false_eq_true, ↓reduceIte]
      exact Weight.bind_const_of_isProbability _ (hlaw _) _
  | true =>
      simp only [hv, ↓reduceIte, Weight.bind_pure]
      exact hsound _ _ hv

/-- A rule-level contract for consuming one outstanding proposal. The postcondition
is equality of the complete sampled outcomes, under arbitrary input mixtures. -/
theorem validateLookahead_quad (law : ι → Weight α)
    (hlaw : ∀ v, Weight.IsProbability (law v))
    (valid : ι → ι → Bool)
    (hsound : ∀ old current, valid old current = true → law old = law current) :
    Generic.quad (Generic.lifted (versionBuffer law))
      (fun c => law c.required) (validateLookahead law valid)
      (Generic.lifted (Weight.pure : α → Weight α)) := by
  apply Generic.quad_lifted
  intro c
  simpa only [Weight.outcome_bind, Weight.bind_pure] using
    validation_square law hlaw valid hsound c

/-- Equality of version identifiers is sufficient when the law is version-indexed. -/
theorem validateEqualVersion_quad [DecidableEq ι] (law : ι → Weight α)
    (hlaw : ∀ v, Weight.IsProbability (law v)) :
    Generic.quad (Generic.lifted (versionBuffer law))
      (fun c => law c.required)
      (validateLookahead law (fun old current => decide (old = current)))
      (Generic.lifted (Weight.pure : α → Weight α)) := by
  apply validateLookahead_quad law hlaw
  intro old current heq
  simp only [decide_eq_true_eq] at heq
  rw [heq]

/-- Public execution samples the speculative candidate before validation. -/
def validatedSample (law : ι → Weight α) (valid : ι → ι → Bool)
    (c : VersionContext ι) : Weight α :=
  Weight.bind (versionBuffer law c) (validateLookahead law valid)

/-- Extract the public equality from the local rule's reconstruction precondition. -/
theorem validatedSample_eq (law : ι → Weight α)
    (hlaw : ∀ v, Weight.IsProbability (law v))
    (valid : ι → ι → Bool)
    (hsound : ∀ old current, valid old current = true → law old = law current)
    (c : VersionContext ι) :
    validatedSample law valid c = law c.required := by
  have h := validateLookahead_quad law hlaw valid hsound
    (Weight.pure c) (versionBuffer law c) (Generic.lifted_pure _ _)
  simpa only [validatedSample, Generic.lifted, Weight.outcome_bind, Weight.pure_bind,
    Weight.bind_pure] using h

open scoped ENNReal

/-- A naive stale proposal ignores the required version and returns the old draw. -/
def stalePopulation (old : ℝ≥0∞) : Weight (Result Bool) :=
  pushforward singletonPopulation (raceCoin old)

def stalePopulationDeficit :
    MassDeficitCert Eq (referenceRacePopulation (1 / 2)) (stalePopulation (3 / 4)) where
  left := {singletonPopulation false}
  right := {singletonPopulation false}
  cover := by intro a ha b hab; simpa only [← hab] using ha
  deficit := by
    simp only [Weight.eventMass, Finset.sum_singleton, referenceRacePopulation,
      stalePopulation, singletonPopulation_weight, raceCoin_false]
    apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_sub_of_le (by
      rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]
      norm_num) ENNReal.one_ne_top,
      ENNReal.toReal_sub_of_le (by norm_num) ENNReal.one_ne_top]
    norm_num

def stalePopulationBug :
    BugCert (populationSampler (referenceRacePopulation (1 / 2)))
      (populationSampler (stalePopulation (3 / 4))) Eq where
  s₀ := ()
  s₀' := ()
  deficit := by
    simpa only [populationSampler, Weight.pure_bind] using stalePopulationDeficit

theorem stale_population_contract_refuted :
    ¬ quadSem (populationSampler (referenceRacePopulation (1 / 2)))
      (populationSampler (stalePopulation (3 / 4)))
      (exactly (Weight.pure ()) (Weight.pure ())) (couple Eq) :=
  stalePopulationBug.refutes (exactly_self _ _)

end
end RelOL.Prob.ParallelSampling

/-!
## Adaptive generations by relational sequencing

The next generation may choose its whole joint job law, quota, and proposal cap
from the committed history. Each generation finishes before that choice changes;
outstanding work is not silently reused under a different law. Version validation,
above, is a separate reconstruction contract for validated look-ahead.
-/

namespace RelOL.Prob.ParallelSampling
variable {α : Type}
noncomputable section

abbrev GenerationHistory (α : Type) := List (Result α)

def referenceGeneration (law : GenerationHistory α → Weight (Job α))
    (quota cap : GenerationHistory α → Nat) (h : GenerationHistory α) :
    Weight (GenerationHistory α) :=
  pushforward (fun r => h ++ [r]) (capped (law h) (cap h) (quota h))

def parallelGeneration (law : GenerationHistory α → Weight (Job α))
    (quota cap : GenerationHistory α → Nat) (workers window : Nat)
    (h : GenerationHistory α) : Weight (GenerationHistory α) :=
  pushforward (fun r => h ++ [r.answer])
    (freshCollector (law h) workers window (quota h) (cap h))

theorem generation_quad (law : GenerationHistory α → Weight (Job α))
    (hlaw : ∀ h, Weight.IsProbability (law h)) (quota cap : GenerationHistory α → Nat)
    (workers window : Nat) (hworkers : 0 < workers) (hwindow : 0 < window) :
    Generic.quad (Generic.lifted Weight.pure) (referenceGeneration law quota cap)
      (parallelGeneration law quota cap workers window) (Generic.lifted Weight.pure) := by
  apply Generic.quad_lifted
  intro h
  simp only [Weight.outcome_bind, Weight.pure_bind, Weight.bind_pure]
  have ho := freshCollector_answer (law h) (hlaw h) workers window (quota h) (cap h)
    hworkers hwindow
  rw [parallelGeneration, referenceGeneration, ← ho]
  simp only [pushforward, Weight.bind_assoc, Weight.pure_bind]

def adaptiveReference (law : GenerationHistory α → Weight (Job α))
    (quota cap : GenerationHistory α → Nat) (generations : Nat) :
    GenerationHistory α → Weight (GenerationHistory α) :=
  Generic.boundedSteps (fun _ => referenceGeneration law quota cap) generations

def adaptiveParallel (law : GenerationHistory α → Weight (Job α))
    (quota cap : GenerationHistory α → Nat) (workers window generations : Nat) :
    GenerationHistory α → Weight (GenerationHistory α) :=
  Generic.boundedSteps (fun _ => parallelGeneration law quota cap workers window) generations

/-- Every generation's rule consumes the previous generation's whole history law. -/
theorem adaptive_quad (law : GenerationHistory α → Weight (Job α))
    (hlaw : ∀ h, Weight.IsProbability (law h)) (quota cap : GenerationHistory α → Nat)
    (workers window generations : Nat) (hworkers : 0 < workers) (hwindow : 0 < window) :
    Generic.quad (Generic.lifted Weight.pure) (adaptiveReference law quota cap generations)
      (adaptiveParallel law quota cap workers window generations) (Generic.lifted Weight.pure) :=
  Generic.quad_boundedSteps_invariant _ _ _
    (fun _ => generation_quad law hlaw quota cap workers window hworkers hwindow) generations

theorem adaptive_equal (law : GenerationHistory α → Weight (Job α))
    (hlaw : ∀ h, Weight.IsProbability (law h)) (quota cap : GenerationHistory α → Nat)
    (workers window generations : Nat) (hworkers : 0 < workers) (hwindow : 0 < window)
    (h : GenerationHistory α) :
    adaptiveParallel law quota cap workers window generations h =
      adaptiveReference law quota cap generations h := by
  have he := Generic.quad_lifted_iff.mp
    (adaptive_quad law hlaw quota cap workers window generations hworkers hwindow) h
  simpa only [Weight.outcome_bind, Weight.pure_bind, Weight.bind_pure] using he

/-- Kernel-validated look-ahead can be substituted into any complete generation.
The validation context must carry the stipulated conditional generating law. -/
theorem validated_generation {ι : Type} (law : ι → Weight (Job α))
    (hlaw : ∀ v, Weight.IsProbability (law v)) (valid : ι → ι → Bool)
    (hsound : ∀ old current, valid old current = true → law old = law current)
    (context : VersionContext ι) (workers window quota cap : Nat)
    (hworkers : 0 < workers) (hwindow : 0 < window) :
    pushforward PoolResult.answer
      (freshCollector (validatedSample law valid context) workers window quota cap) =
      capped (law context.required) cap quota := by
  rw [validatedSample_eq law hlaw valid hsound context]
  exact freshCollector_answer _ (hlaw _) workers window quota cap hworkers hwindow

end
end RelOL.Prob.ParallelSampling
