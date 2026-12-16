import RelationalOutcomeLogic.Examples.Probability.ParallelSampling.Proof
import RelationalOutcomeLogic.Examples.Probability.ParallelSampling.Faults

/-!
# Parallel sampling

A collector draws a population of accepted values by rejection sampling on a
pool of workers. It launches jobs with jointly sampled value, acceptance and
duration, runs them in parallel, commits them in launch order, and may launch
past the quota. Read `Programs`, then `Spec` and `Proof`, then `Faults`.

For positive worker count, window size and acceptance probability,
`collector_contract` gives the reference tally law, almost-sure termination,
at most `window - 1` discarded jobs and at most `quota / acceptance + (window - 1)`
launches in expectation. Without a cap, the population consists of `quota`
independent accepted draws and the expected number of committed proposals is
exactly `quota / acceptance` (`collector_expected_committed`). Completion-order
commitment, duplicate delivery and stale versions can each break the population
law (`Faults`).

With a finite cap, `collector_capped_contract` separates success from budget
exhaustion and proves termination even when every proposal is rejected.

The ranked observation (`observation`) matches launches below the quota to
reference iterations. Every other event is silent.

The pool is a discrete event scheduler. It omits processes, IPC, worker failures
and real time. Order-preserving collection follows pyABC's multicore sampler
(commit `914ce7c`) with an explicit window limiting speculation. The model is
handwritten, and the faulty policies are hypothetical mutations. Version
validation covers a single look-ahead sample.
-/

namespace RelOL.Prob.ParallelSampling

open scoped ENNReal

variable {α : Type}

noncomputable section

/-- The collector meets its contract against the reference sampler. -/
theorem collector_contract {law : Weight (Job α)} (hlaw : Weight.IsProbability law)
    (ha : 0 < acceptance law) {workers window : Nat} (hw : 0 < workers) (hv : 0 < window)
    (quota : Nat) (cap : Option Nat) :
    quadSem (sampler (reference law (Ref.init quota cap)))
      (sampler (collector law workers window quota cap))
      (exactly (Weight.pure ()) (Weight.pure ())) (Contract law quota window) := by
  rw [quadSem_exactly_iff]
  simp only [sampler, Weight.pure_bind]
  exact ⟨(collector_tally hlaw hw hv).symm,
    ⟨reference_probability hlaw ha _, collector_probability hlaw ha hw hv⟩,
    collector_work hw hv, collector_expected_started hlaw ha hw hv⟩

/-- With any finite cap, split the coupled tally by success and exhaustion.
The cap alone proves termination. -/
theorem collector_capped_contract {law : Weight (Job α)} (hlaw : Weight.IsProbability law)
    {workers window : Nat} (hw : 0 < workers) (hv : 0 < window) (quota cap : Nat) :
    quadSem (sampler (reference law (Ref.init quota (some cap))))
      (sampler (collector law workers window quota (some cap)))
      (exactly (Weight.pure ()) (Weight.pure ())) (CappedContract window) := by
  rw [quadSem_exactly_iff]
  simp only [sampler, Weight.pure_bind]
  have h := collector_coupled (quota := quota) (cap := some cap) hlaw hw hv
  have hm := reference_capped_probability hlaw quota cap
  exact ⟨⟨hm, h.mass_eq.symm.trans hm⟩, h.split_mass (fun r => r.tally.quota = 0)
    (fun s => s.tally.quota = 0) (fun _ _ hrs => by rw [hrs.1])⟩

/-- Uncapped, the collected population is `quota` independent accepted draws. -/
theorem collector_population {law : Weight (Job α)} (hlaw : Weight.IsProbability law)
    (ha : 0 < acceptance law) {workers window : Nat} (hw : 0 < workers) (hv : 0 < window)
    (quota : Nat) :
    pushforward (fun s => s.tally.values) (collector law workers window quota none) =
      iid (conditional law) quota :=
  collector_values hlaw ha hw hv

/-- With no quota, nothing is launched. -/
theorem collector_zero (law : Weight (Job α)) (workers window : Nat) (cap : Option Nat) :
    collector law workers window 0 cap = Weight.pure (State.init 0 cap) :=
  loopSem_neg (by simp [State.Active, State.action, State.init, Tally.init]) _

/-- In the race of `Faults`, the ordered collector commits a fresh coin, which is
exactly the law completion-order commitment breaks (`completionRace_refuted`). -/
theorem ordered_race {θ : ℝ≥0∞} (hθ : θ ≤ 1) {workers window : Nat} (hw : 0 < workers)
    (hv : 0 < window) :
    pushforward (fun s => s.tally.values) (collector (raceLaw θ) workers window 1 none) =
      single (coin θ) := by
  have hlaw : Weight.IsProbability (raceLaw θ) := by
    simpa only [Weight.IsProbability, raceLaw, mass_pushforward] using coin_probability hθ
  have hacc : acceptedWeight (raceLaw θ) = coin θ := by
    simp only [acceptedWeight, raceLaw, bind_pushforward, raceJob, if_true]
    exact Weight.bind_pure _
  have ha : acceptance (raceLaw θ) = 1 := by rw [acceptance, hacc]; exact coin_probability hθ
  rw [collector_values hlaw (by rw [ha]; exact one_pos) hw hv, conditional, ha, hacc, inv_one,
    one_smul]
  simp only [iid, single, pushforward_pure]
  rfl

/-! ## Adaptive generations

Each generation may choose its job law, quota and cap from the committed
history. A generation finishes before the next choice; outstanding work is not
reused under a different law. Relational sequencing carries the contract across
any number of generations. -/

/-- Committed tallies of earlier generations. -/
abbrev History (α : Type) := List (Tally α)

/-- One reference generation. -/
def referenceGeneration (law : History α → Weight (Job α)) (quota : History α → Nat)
    (cap : History α → Option Nat) (h : History α) : Weight (History α) :=
  pushforward (fun t => h ++ [t]) (referenceTally (law h) (quota h) (cap h))

/-- One collector generation. -/
def collectorGeneration (law : History α → Weight (Job α)) (quota : History α → Nat)
    (cap : History α → Option Nat) (workers window : Nat) (h : History α) :
    Weight (History α) :=
  pushforward (fun s => h ++ [s.tally]) (collector (law h) workers window (quota h) (cap h))

theorem generation_quad {law : History α → Weight (Job α)}
    (hlaw : ∀ h, Weight.IsProbability (law h)) (quota : History α → Nat)
    (cap : History α → Option Nat) {workers window : Nat} (hw : 0 < workers)
    (hv : 0 < window) :
    quad (lifted Weight.pure) (referenceGeneration law quota cap)
      (collectorGeneration law quota cap workers window) (lifted Weight.pure) := by
  apply quad_lifted
  intro h
  change Weight.bind (Weight.pure h) _ = Weight.bind _ Weight.pure
  rw [Weight.pure_bind, Weight.bind_pure, collectorGeneration, referenceGeneration,
    ← collector_tally (hlaw h) hw hv]
  simp only [pushforward, Weight.bind_assoc, Weight.pure_bind]

/-- Any number of adaptive generations: the collector's history law is the reference's. -/
theorem adaptive_quad {law : History α → Weight (Job α)}
    (hlaw : ∀ h, Weight.IsProbability (law h)) (quota : History α → Nat)
    (cap : History α → Option Nat) {workers window : Nat} (hw : 0 < workers)
    (hv : 0 < window) (generations : Nat) :
    quad (lifted Weight.pure)
      (boundedSteps (fun _ => referenceGeneration law quota cap) generations)
      (boundedSteps (fun _ => collectorGeneration law quota cap workers window) generations)
      (lifted Weight.pure) :=
  quad_boundedSteps_invariant _ _ _ (fun _ => generation_quad hlaw quota cap hw hv) generations

/-! ## Version validation

A look-ahead sample was drawn under the law of version `generated`; the current
version is `required`. Validation reads only the versions: it reuses the sample
when the laws agree and redraws otherwise. A lifted reconstruction gives the
sample its generating law given the public versions. -/

/-- The public versions of a look-ahead sample. -/
structure Versions (ι : Type) where
  generated : ι
  required : ι

variable {ι : Type}

/-- The hidden sample's law given the public versions. -/
def versionBuffer (law : ι → Weight α) (c : Versions ι) : Weight (Versions ι × α) :=
  pushforward (fun x => (c, x)) (law c.generated)

/-- Validation looks at the versions, never at the sample. -/
def validate (law : ι → Weight α) (valid : ι → ι → Bool) (s : Versions ι × α) : Weight α :=
  if valid s.1.generated s.1.required then Weight.pure s.2 else law s.1.required

/-- Sound validation yields the current law, for every mixture of version contexts. -/
theorem validate_quad {law : ι → Weight α} (hlaw : ∀ v, Weight.IsProbability (law v))
    {valid : ι → ι → Bool} (hsound : ∀ old new, valid old new = true → law old = law new) :
    quad (lifted (versionBuffer law)) (fun c => law c.required) (validate law valid)
      (lifted Weight.pure) := by
  apply quad_lifted
  intro c
  change Weight.bind (versionBuffer law c) (validate law valid) =
    Weight.bind (law c.required) Weight.pure
  rw [Weight.bind_pure, versionBuffer, bind_pushforward]
  unfold validate
  by_cases hv : valid c.generated c.required = true
  · simp only [hv, if_true]
    exact (Weight.bind_pure _).trans (hsound _ _ hv)
  · simp only [hv, if_false, Bool.false_eq_true]
    exact Weight.bind_const_of_isProbability _ (hlaw _) _

/-- A validated look-ahead sampler can feed a whole generation of the collector. -/
theorem validated_generation {law : ι → Weight (Job α)}
    (hlaw : ∀ v, Weight.IsProbability (law v)) {valid : ι → ι → Bool}
    (hsound : ∀ old new, valid old new = true → law old = law new) (c : Versions ι)
    {workers window : Nat} (hw : 0 < workers) (hv : 0 < window) (quota : Nat)
    (cap : Option Nat) :
    pushforward State.tally
        (collector (Weight.bind (versionBuffer law c) (validate law valid)) workers window
          quota cap) =
      referenceTally (law c.required) quota cap := by
  have h := quad_lifted_iff.mp (validate_quad hlaw hsound) c
  change Weight.bind (versionBuffer law c) (validate law valid) =
    Weight.bind (law c.required) Weight.pure at h
  rw [Weight.bind_pure] at h
  rw [h]
  exact collector_tally (hlaw _) hw hv

end

end RelOL.Prob.ParallelSampling
