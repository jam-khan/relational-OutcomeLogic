import RelationalOutcomeLogic.Examples.Probability.ParallelSampling.Reference
import RelationalOutcomeLogic.Examples.Probability.ParallelSampling.Scheduler

/-!
# Capped correctness

The joint population and work contract of the fresh-launch collector, and the
batch policy.
-/

/-!
## Joint population and work contracts

These finite-prefix kernels are the ghost denotations consumed by the fresh-launch
event-loop refinement. The contract relates the complete population result and
the reference stopping ticket to all proposal counters in one coupling. Success
and exhaustion split into actual weighted outcomes with matching masses.
-/

namespace RelOL.Prob.ParallelSampling
open scoped ENNReal
variable {α : Type}
noncomputable section

abbrev ReferenceResult (α : Type) := Result α × Nat

def referenceRecord (law : Weight (Job α)) (cap quota : Nat) : Weight (ReferenceResult α) :=
  pushforward (fun js => (select quota js, used quota js)) (draws law cap)

def scheduledPrefix (law : Weight (Job α)) (workers window quota cap : Nat) :
    Weight (PoolResult α) := pushforward (pool workers window quota) (draws law cap)

/-- Population agreement, the exact stopping ticket, and bounded speculation. -/
def PopulationWork (window : Nat) (r : ReferenceResult α) (p : PoolResult α) : Prop :=
  r.1 = p.answer ∧ r.2 = p.committed ∧
  p.started = r.2 + p.discarded ∧ p.discarded ≤ window - 1

def populationWorkSpec (window : Nat) : RAssn (ReferenceResult α) (PoolResult α) :=
  fun μ ν => Coupled (PopulationWork window) μ ν ∧ massEq 1 1 μ ν

theorem scheduledPrefix_coupled (law : Weight (Job α))
    (workers window quota cap : Nat) (hworkers : 0 < workers) (hwindow : 0 < window) :
    Coupled (PopulationWork window) (referenceRecord law cap quota)
      (scheduledPrefix law workers window quota cap) := by
  apply (coupled_eq_iff.mpr (rfl : draws law cap = draws law cap)).pushforward
  intro js js' h
  subst js'
  have ho := poolFuel_observed workers window hworkers hwindow (waitingPotential js)
    (⟨quota, [], js⟩ : PoolInput α) (by simp [PoolInput.potential, poolPotential])
  simp only [poolKernel, pushforward_pure, PoolInput.expected, List.map_nil,
    List.nil_append, PoolResult.observe] at ho
  have he : ((pool workers window quota js).answer,
      (pool workers window quota js).committed) = (select quota js, used quota js) := by
    classical
    by_contra hne
    have hh := congrFun ho ((pool workers window quota js).answer,
      (pool workers window quota js).committed)
    change Weight.pure ((pool workers window quota js).answer,
        (pool workers window quota js).committed) _ = _ at hh
    simp [Weight.pure, hne] at hh
  exact ⟨(congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm,
    pool_started_eq _ _ _ hworkers hwindow _, pool_discarded_le _ _ _ hwindow _⟩

theorem referenceRecord_probability (law : Weight (Job α))
    (hlaw : Weight.IsProbability law) (cap quota : Nat) :
    Weight.IsProbability (referenceRecord law cap quota) :=
  (draws_probability law hlaw cap).bind (fun _ => Weight.isProbability_pure _)

theorem scheduledPrefix_probability (law : Weight (Job α))
    (hlaw : Weight.IsProbability law) (workers window quota cap : Nat) :
    Weight.IsProbability (scheduledPrefix law workers window quota cap) :=
  (draws_probability law hlaw cap).bind (fun _ => Weight.isProbability_pure _)

theorem scheduledPrefix_contract (law : Weight (Job α)) (hlaw : Weight.IsProbability law)
    (workers window quota cap : Nat) (hworkers : 0 < workers) (hwindow : 0 < window) :
    populationWorkSpec window (referenceRecord law cap quota)
      (scheduledPrefix law workers window quota cap) :=
  ⟨scheduledPrefix_coupled law workers window quota cap hworkers hwindow,
   referenceRecord_probability law hlaw cap quota,
   scheduledPrefix_probability law hlaw workers window quota cap⟩

theorem referenceRecord_answer (law : Weight (Job α)) (hlaw : Weight.IsProbability law)
    (cap quota : Nat) : pushforward Prod.fst (referenceRecord law cap quota) =
      capped law cap quota := by
  rw [capped_eq_prefix law hlaw, referenceRecord, pushforward, bind_pushforward]
  rfl

theorem scheduledPrefix_answer (law : Weight (Job α)) (hlaw : Weight.IsProbability law)
    (workers window quota cap : Nat) (hworkers : 0 < workers) (hwindow : 0 < window) :
    pushforward PoolResult.answer (scheduledPrefix law workers window quota cap) =
      capped law cap quota := by
  have h := (scheduledPrefix_coupled law workers window quota cap hworkers hwindow).pushforward
    Prod.fst PoolResult.answer (fun _ _ h => h.1)
  exact (coupled_eq_iff.mp h).symm.trans (referenceRecord_answer law hlaw cap quota)

def Result.succeeded : Result α → Prop
  | .success _ => True
  | .exhausted _ => False

/-- Each side's success/exhaustion piece has its own exact mass, including zero. -/
def populationSplit (window : Nat) (μ : Weight (ReferenceResult α)) :
    RAssn (ReferenceResult α) (PoolResult α) :=
  oplus
    (fun μ₁ ν₁ => couple (fun r p => PopulationWork window r p ∧
        r.1.succeeded ∧ p.answer.succeeded) μ₁ ν₁ ∧
      massEq (Weight.mass (Weight.restrict μ (fun r => r.1.succeeded)))
        (Weight.mass (Weight.restrict μ (fun r => r.1.succeeded))) μ₁ ν₁)
    (fun μ₂ ν₂ => couple (fun r p => PopulationWork window r p ∧
        ¬ r.1.succeeded ∧ ¬ p.answer.succeeded) μ₂ ν₂ ∧
      massEq (Weight.mass (Weight.restrict μ (fun r => ¬ r.1.succeeded)))
        (Weight.mass (Weight.restrict μ (fun r => ¬ r.1.succeeded))) μ₂ ν₂)

theorem scheduledPrefix_split (law : Weight (Job α))
    (workers window quota cap : Nat) (hworkers : 0 < workers) (hwindow : 0 < window) :
    populationSplit window (referenceRecord law cap quota) (referenceRecord law cap quota)
      (scheduledPrefix law workers window quota cap) :=
  (scheduledPrefix_coupled law workers window quota cap hworkers hwindow).split_mass
    (fun r => r.1.succeeded) (fun p => p.answer.succeeded)
    (fun _ _ h => by rw [h.1])

/-- Expected launch work follows from the same coupling as population correctness. -/
theorem scheduledPrefix_expected_started (law : Weight (Job α))
    (hlaw : Weight.IsProbability law) (workers window quota cap : Nat)
    (hworkers : 0 < workers) (hwindow : 0 < window) :
    Weight.expectation (scheduledPrefix law workers window quota cap) (fun p => p.started) ≤
      Weight.expectation (referenceRecord law cap quota) (fun r => r.2) + (window - 1 : Nat) := by
  have h := (scheduledPrefix_coupled law workers window quota cap hworkers hwindow).swap
  have hb := h.expectation_le (fun p => (p.started : ℝ≥0∞))
    (fun r => (r.2 : ℝ≥0∞) + (window - 1 : Nat)) (by
      intro p r h
      rcases h with ⟨_, _, hs, hd⟩
      rw [hs, Nat.cast_add]
      have hd' : (p.discarded : ℝ≥0∞) ≤ (window - 1 : Nat) := by exact_mod_cast hd
      exact add_le_add_right hd' _)
  have hm : Weight.mass (referenceRecord law cap quota) = 1 :=
    referenceRecord_probability law hlaw cap quota
  simpa only [Weight.expectation_add_cost, Weight.expectation_const,
    hm, one_mul] using hb

end
end RelOL.Prob.ParallelSampling

/-!
## Correctness of fresh-launch parallel collection

The implementation is the event loop, with draws at launch. Its finite-prefix
representation follows from the distributional loop rule and the finite ghost
interpreter correspondence. The population component of the resulting contract
comes from the scheduler's local continuation contracts and recursion rule.
-/

namespace RelOL.Prob.ParallelSampling

open scoped ENNReal
variable {α : Type}
noncomputable section

/-- The actual event-loop implementation and its finite ghost representation
have the same complete law, including proposal accounting and elapsed ticks. -/
theorem freshCollector_eq_scheduledPrefix (law : Weight (Job α))
    (hlaw : Weight.IsProbability law) (workers window quota cap : Nat)
    (hworkers : 0 < workers) (hwindow : 0 < window) :
    freshCollector law workers window quota cap =
      scheduledPrefix law workers window quota cap := by
  rw [freshCollector, event_loop_observed law hlaw,
    eventReconstruction, bind_pushforward, scheduledPrefix, pushforward]
  apply Weight.bind_congr_on_support
  intro jobs hjobs
  have hlength := draws_support_length law cap jobs hjobs
  simpa only [ghostObserved, EventState.initial, hlength] using
    ghostObserved_pool workers window quota hworkers hwindow jobs

/-- One joint pRelOL contract simultaneously relates the complete population,
its stopping ticket, exact proposal accounting, and the speculation bound. -/
theorem freshCollector_contract (law : Weight (Job α)) (hlaw : Weight.IsProbability law)
    (workers window quota cap : Nat) (hworkers : 0 < workers) (hwindow : 0 < window) :
    populationWorkSpec window (referenceRecord law cap quota)
      (freshCollector law workers window quota cap) := by
  rw [freshCollector_eq_scheduledPrefix law hlaw workers window quota cap hworkers hwindow]
  exact scheduledPrefix_contract law hlaw workers window quota cap hworkers hwindow

/-- Full joint-population law equality, retaining explicit budget exhaustion. -/
theorem freshCollector_answer (law : Weight (Job α)) (hlaw : Weight.IsProbability law)
    (workers window quota cap : Nat) (hworkers : 0 < workers) (hwindow : 0 < window) :
    pushforward PoolResult.answer (freshCollector law workers window quota cap) =
      capped law cap quota := by
  rw [freshCollector_eq_scheduledPrefix law hlaw workers window quota cap hworkers hwindow]
  exact scheduledPrefix_answer law hlaw workers window quota cap hworkers hwindow

/-- Almost-sure completion of the finite-cap collector needs positive capacities
and finite individual job durations, with no common duration bound. -/
theorem freshCollector_probability (law : Weight (Job α))
    (hlaw : Weight.IsProbability law) (workers window quota cap : Nat)
    (hworkers : 0 < workers) (hwindow : 0 < window) :
    Weight.IsProbability (freshCollector law workers window quota cap) :=
  (freshCollector_contract law hlaw workers window quota cap hworkers hwindow).2.2

theorem freshCollector_split (law : Weight (Job α)) (hlaw : Weight.IsProbability law)
    (workers window quota cap : Nat) (hworkers : 0 < workers) (hwindow : 0 < window) :
    populationSplit window (referenceRecord law cap quota) (referenceRecord law cap quota)
      (freshCollector law workers window quota cap) := by
  rw [freshCollector_eq_scheduledPrefix law hlaw workers window quota cap hworkers hwindow]
  exact scheduledPrefix_split law workers window quota cap hworkers hwindow

/-- A composable judgment for a generation starting from the unit input. -/
theorem freshCollector_quad (law : Weight (Job α)) (hlaw : Weight.IsProbability law)
    (workers window quota cap : Nat) (hworkers : 0 < workers) (hwindow : 0 < window) :
    quadSem
      (fun μ : Weight Unit => Weight.bind μ (fun _ => referenceRecord law cap quota))
      (fun ν : Weight Unit => Weight.bind ν (fun _ => freshCollector law workers window quota cap))
      (exactly (Weight.pure ()) (Weight.pure ())) (populationWorkSpec window) := by
  rw [quadSem_exactly_iff]
  simpa only [Weight.pure_bind] using
    freshCollector_contract law hlaw workers window quota cap hworkers hwindow

/-- Quantitative correctness is a consequence of the same coupling, not a
separately assumed work model. -/
theorem freshCollector_expected_started (law : Weight (Job α))
    (hlaw : Weight.IsProbability law) (workers window quota cap : Nat)
    (hworkers : 0 < workers) (hwindow : 0 < window) :
    Weight.expectation (freshCollector law workers window quota cap) (fun p => p.started) ≤
      Weight.expectation (referenceRecord law cap quota) (fun r => r.2) + (window - 1 : Nat) := by
  rw [freshCollector_eq_scheduledPrefix law hlaw workers window quota cap hworkers hwindow]
  exact scheduledPrefix_expected_started law hlaw workers window quota cap hworkers hwindow

end
end RelOL.Prob.ParallelSampling

/-!
## Collect the batch, then select in launch order

This second concrete policy drains the entire proposal cap through the actual
fresh-launch event engine, then truncates the accepted launch-ordered population.
The drain's quota is `cap + 1`, which cannot be met with `cap` proposals. All
started work is therefore completed and committed before returning. This models
the collect-all/ordered-truncation pattern separately from early cancellation.
Its work is exactly the cap; the sliding-window early-return bound is not claimed.
-/

namespace RelOL.Prob.ParallelSampling

variable {α : Type}

def acceptedValues : List (Job α) → List α
  | [] => []
  | j :: js => if j.accepted then j.value :: acceptedValues js else acceptedValues js

def truncatePopulation (quota : Nat) (values : List α) : Result α :=
  if quota ≤ values.length then .success (values.take quota) else .exhausted values

theorem acceptedValues_length (jobs : List (Job α)) :
    (acceptedValues jobs).length ≤ jobs.length := by
  induction jobs with
  | nil => simp [acceptedValues]
  | cons j js ih => cases ha : j.accepted <;> simp [acceptedValues, ha] <;> omega

/-- Launch-ordered selection is exactly truncation of the accepted subsequence. -/
theorem select_eq_truncate (quota : Nat) (jobs : List (Job α)) :
    select quota jobs = truncatePopulation quota (acceptedValues jobs) := by
  induction jobs generalizing quota with
  | nil => cases quota <;> simp [select, truncatePopulation, acceptedValues]
  | cons j js ih =>
      cases quota with
      | zero => simp [select, truncatePopulation]
      | succ n =>
          cases ha : j.accepted with
          | false => simp [select, acceptedValues, ha, ih]
          | true =>
              simp only [select, acceptedValues, ha, ↓reduceIte, ih]
              simp only [truncatePopulation, List.length_cons, Nat.add_le_add_iff_right]
              split <;> simp_all [Result.prepend, List.take_succ_cons]

theorem select_all (quota : Nat) (jobs : List (Job α)) (h : jobs.length < quota) :
    select quota jobs = .exhausted (acceptedValues jobs) := by
  rw [select_eq_truncate, truncatePopulation, if_neg]
  have hlength := acceptedValues_length jobs
  omega

theorem used_all (quota : Nat) (jobs : List (Job α)) (h : jobs.length < quota) :
    used quota jobs = jobs.length := by
  induction jobs generalizing quota with
  | nil => cases quota <;> rfl
  | cons j js ih =>
      cases quota with
      | zero => simp at h
      | succ n =>
          have hn : js.length < n := by simpa using Nat.lt_of_succ_lt_succ h
          have hn' : js.length < n + 1 := by omega
          cases ha : j.accepted <;>
            simp [used, ha, ih n hn, ih (n + 1) hn', Nat.add_comm]

/-- Postprocessing leaves the drain's work and elapsed-time observations intact. -/
def batchFinish (quota : Nat) (r : PoolResult α) : PoolResult α :=
  { r with answer := truncatePopulation quota r.answer.population }

noncomputable section

/-- Jobs are actually sampled at launch, executed, and fully drained before
selection. Capacity controls concurrency, while all cap tickets remain eligible. -/
def batchCollector (law : Weight (Job α)) (workers quota cap : Nat) :
    Weight (PoolResult α) :=
  pushforward (batchFinish quota)
    (freshCollector law workers (cap + 1) (cap + 1) cap)

theorem batchFinish_pool_answer (workers quota cap : Nat) (hworkers : 0 < workers)
    (jobs : List (Job α)) (hjobs : jobs.length = cap) :
    (batchFinish quota (pool workers (cap + 1) (cap + 1) jobs)).answer = select quota jobs := by
  rw [batchFinish, pool_answer _ _ _ hworkers (by omega), select_all _ _ (by omega)]
  exact (select_eq_truncate quota jobs).symm

/-- The batch collector returns the same whole population law as both sequential
rejection sampling and the early-return ordered collector, including exhaustion. -/
theorem batchCollector_answer (law : Weight (Job α)) (hlaw : Weight.IsProbability law)
    (workers quota cap : Nat) (hworkers : 0 < workers) :
    pushforward PoolResult.answer (batchCollector law workers quota cap) =
      capped law cap quota := by
  rw [batchCollector, freshCollector_eq_scheduledPrefix law hlaw _ _ _ _ hworkers (by omega),
    scheduledPrefix, capped_eq_prefix law hlaw]
  simp only [pushforward, Weight.bind_assoc, Weight.pure_bind]
  apply Weight.bind_congr_on_support
  intro jobs hjobs
  exact congrArg Weight.pure
    (batchFinish_pool_answer workers quota cap hworkers jobs
      (draws_support_length law cap jobs hjobs))

theorem batchCollector_probability (law : Weight (Job α)) (hlaw : Weight.IsProbability law)
    (workers quota cap : Nat) (hworkers : 0 < workers) :
    Weight.IsProbability (batchCollector law workers quota cap) :=
  (freshCollector_probability law hlaw workers (cap + 1) (cap + 1) cap hworkers (by omega)).bind
    (fun _ => Weight.isProbability_pure _)

/-- A drained batch commits every launched ticket and discards none. -/
theorem batch_pool_accounting (workers cap : Nat) (hworkers : 0 < workers)
    (jobs : List (Job α)) (hjobs : jobs.length = cap) :
    (pool workers (cap + 1) (cap + 1) jobs).started = cap ∧
    (pool workers (cap + 1) (cap + 1) jobs).committed = cap ∧
    (pool workers (cap + 1) (cap + 1) jobs).discarded = 0 := by
  have hc := pool_committed workers (cap + 1) (cap + 1) hworkers (by omega) jobs
  rw [used_all _ _ (by omega), hjobs] at hc
  have hs := pool_started_eq workers (cap + 1) (cap + 1) hworkers (by omega) jobs
  rw [used_all _ _ (by omega), hjobs] at hs
  have hb := pool_started_le_length workers (cap + 1) (cap + 1) jobs
  rw [hjobs] at hb
  exact ⟨by omega, hc, by omega⟩

/-- The second policy has an exact work contract: cap proposals, no cancellation. -/
theorem batchCollector_accounting (law : Weight (Job α)) (hlaw : Weight.IsProbability law)
    (workers quota cap : Nat) (hworkers : 0 < workers) (r : PoolResult α)
    (hr : r ∈ Weight.support (batchCollector law workers quota cap)) :
    r.started = cap ∧ r.committed = cap ∧ r.discarded = 0 := by
  rw [batchCollector, freshCollector_eq_scheduledPrefix law hlaw _ _ _ _ hworkers (by omega),
    scheduledPrefix] at hr
  obtain ⟨p, hp, hr⟩ := (Weight.mem_support_bind_iff _ _ _).mp hr
  obtain ⟨jobs, hjobs, hp⟩ := (Weight.mem_support_bind_iff _ _ _).mp hp
  simp only [Weight.support_pure, Set.mem_singleton_iff] at hr hp
  subst r
  subst p
  exact batch_pool_accounting workers cap hworkers jobs (draws_support_length law cap jobs hjobs)

/-- Population equality and the batch policy's exact work appear in one relation. -/
def BatchContract (cap : Nat) (r : Result α) (p : PoolResult α) : Prop :=
  r = p.answer ∧ p.started = cap ∧ p.committed = cap ∧ p.discarded = 0

theorem batchCollector_coupled (law : Weight (Job α)) (hlaw : Weight.IsProbability law)
    (workers quota cap : Nat) (hworkers : 0 < workers) :
    Coupled (BatchContract cap) (capped law cap quota) (batchCollector law workers quota cap) := by
  have hd : Coupled (fun xs ys : List (Job α) => xs = ys ∧ xs.length = cap)
      (draws law cap) (draws law cap) := by
    refine ⟨diag (draws law cap), margL_diag _, margR_diag _, ?_⟩
    intro xs ys hxy
    have he := (isCoupling_diag (draws law cap)).supported xs ys hxy
    refine ⟨he, draws_support_length law cap xs ?_⟩
    simpa [diag, he] using hxy
  have h := hd.pushforward (S := BatchContract cap) (select quota)
    (fun js => batchFinish quota (pool workers (cap + 1) (cap + 1) js)) (by
      intro xs ys hxy
      rcases hxy with ⟨rfl, hlen⟩
      exact ⟨(batchFinish_pool_answer workers quota cap hworkers xs hlen).symm,
        batch_pool_accounting workers cap hworkers xs hlen⟩)
  rw [capped_eq_prefix law hlaw, batchCollector,
    freshCollector_eq_scheduledPrefix law hlaw _ _ _ _ hworkers (by omega), scheduledPrefix]
  simpa only [pushforward, Weight.bind_assoc, Weight.pure_bind] using h

/-- The complete normalized relational outcome contract for draining a batch. -/
theorem batchCollector_contract (law : Weight (Job α)) (hlaw : Weight.IsProbability law)
    (workers quota cap : Nat) (hworkers : 0 < workers) :
    Coupled (BatchContract cap) (capped law cap quota) (batchCollector law workers quota cap) ∧
      massEq 1 1 (capped law cap quota) (batchCollector law workers quota cap) :=
  ⟨batchCollector_coupled law hlaw workers quota cap hworkers,
    capped_probability law hlaw cap quota,
    batchCollector_probability law hlaw workers quota cap hworkers⟩

end
end RelOL.Prob.ParallelSampling
