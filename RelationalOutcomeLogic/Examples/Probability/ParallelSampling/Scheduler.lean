import RelationalOutcomeLogic.Examples.Probability.ParallelSampling.Model

/-!
# Scheduler proofs

Rule derivation for ordered scheduling, local invariants, capacity, and the ghost
interpreter correspondence.
-/

/-!
## Rule derivation for ordered scheduling

The kernel layer is the monadic lifting of `poolLayer`: deterministic updates
map over an arbitrary verified continuation. The recursion rule consumes its
local obligation, indexed by the remaining event potential. No whole-program
scheduler equality is a premise of the derivation.
-/

namespace RelOL.Prob.ParallelSampling

variable {α : Type}

structure PoolInput (α : Type) where
  quota : Nat
  slots : List (Slot α)
  jobs : List (Job α)

abbrev PoolObservation (α : Type) := Result α × Nat

def PoolInput.potential (s : PoolInput α) : Nat := poolPotential s.slots s.jobs

def PoolInput.expected (s : PoolInput α) : PoolObservation α :=
  (select s.quota (s.slots.map Slot.job ++ s.jobs),
    used s.quota (s.slots.map Slot.job ++ s.jobs))

def PoolResult.observe (r : PoolResult α) : PoolObservation α := (r.answer, r.committed)

def commitObservation (j : Job α) (o : PoolObservation α) : PoolObservation α :=
  (if j.accepted then o.1.prepend j.value else o.1, o.2 + 1)

noncomputable section

def poolKernelLayer (workers window : Nat)
    (resume : PoolInput α → Weight (PoolResult α)) (s : PoolInput α) :
    Weight (PoolResult α) :=
  match s.quota, s.slots, s.jobs with
  | 0, slots, _ => Weight.pure (poolStop 0 slots)
  | _ + 1, [], [] => Weight.pure (poolStop 1 [])
  | n + 1, slot :: slots, jobs =>
      if slot.remaining = 0 then
        pushforward (PoolResult.commit slot.job)
          (resume ⟨if slot.job.accepted then n else n + 1, slots, jobs⟩)
      else
        match jobs with
        | j :: rest =>
            if running (slot :: slots) < workers ∧ (slot :: slots).length < window then
              pushforward PoolResult.launch
                (resume ⟨n + 1, (slot :: slots) ++ [Slot.fresh j], rest⟩)
            else pushforward PoolResult.tick
              (resume ⟨n + 1, (slot :: slots).map Slot.tick, jobs⟩)
        | [] => pushforward PoolResult.tick
            (resume ⟨n + 1, (slot :: slots).map Slot.tick, []⟩)
  | n + 1, [], j :: jobs =>
      if 0 < workers ∧ 0 < window then
        pushforward PoolResult.launch (resume ⟨n + 1, [Slot.fresh j], jobs⟩)
      else Weight.pure (poolStop 1 [])

/-- The rule operates on the actual event interpreter's one-step unfolding. -/
theorem poolKernelLayer_pure (workers window : Nat)
    (resume : Nat → List (Slot α) → List (Job α) → PoolResult α) (s : PoolInput α) :
    poolKernelLayer workers window (fun s => Weight.pure (resume s.quota s.slots s.jobs)) s =
      Weight.pure (poolLayer workers window resume s.quota s.slots s.jobs) := by
  rcases s with ⟨quota, slots, jobs⟩
  cases quota with
  | zero => rfl
  | succ n =>
      cases slots with
      | nil =>
          cases jobs with
          | nil => rfl
          | cons j js =>
              by_cases h : 0 < workers ∧ 0 < window <;>
                simp [poolKernelLayer, poolLayer, h]
      | cons slot slots =>
          by_cases hs : slot.remaining = 0
          · simp [poolKernelLayer, poolLayer, hs]
          · cases jobs with
            | nil => simp [poolKernelLayer, poolLayer, hs]
            | cons j js =>
                by_cases hc : running (slot :: slots) < workers ∧ slots.length + 1 < window <;>
                  simp [poolKernelLayer, poolLayer, hs, hc]

private theorem observe_launch (μ : Weight (PoolResult α)) :
    pushforward PoolResult.observe (pushforward PoolResult.launch μ) =
      pushforward PoolResult.observe μ := by
  simp only [pushforward, Weight.bind_assoc, Weight.pure_bind,
    PoolResult.launch, PoolResult.observe]

private theorem observe_tick (μ : Weight (PoolResult α)) :
    pushforward PoolResult.observe (pushforward PoolResult.tick μ) =
      pushforward PoolResult.observe μ := by
  simp only [pushforward, Weight.bind_assoc, Weight.pure_bind,
    PoolResult.tick, PoolResult.observe]

private theorem observe_commit (j : Job α) (μ : Weight (PoolResult α)) :
    pushforward PoolResult.observe (pushforward (PoolResult.commit j) μ) =
      pushforward (commitObservation j) (pushforward PoolResult.observe μ) := by
  simp only [pushforward, Weight.bind_assoc, Weight.pure_bind,
    PoolResult.commit, PoolResult.observe, commitObservation]

/-- Local launch, completion and commitment contracts. The premise describes
arbitrary continuations; it does not refer to executing the recursive program. -/
theorem poolKernelLayer_contract (workers window : Nat) (hworkers : 0 < workers)
    (hwindow : 0 < window) (fuel : Nat) (resume : PoolInput α → Weight (PoolResult α))
    (hresume : ∀ s, s.potential ≤ fuel →
      pushforward PoolResult.observe (resume s) = Weight.pure s.expected)
    (s : PoolInput α) (hfuel : s.potential ≤ fuel + 1) :
    pushforward PoolResult.observe (poolKernelLayer workers window resume s) =
      Weight.pure s.expected := by
  rcases s with ⟨quota, slots, jobs⟩
  change poolPotential slots jobs ≤ fuel + 1 at hfuel
  cases quota with
  | zero => simp [poolKernelLayer, poolStop, PoolResult.observe, PoolInput.expected, select, used]
  | succ n =>
      cases slots with
      | nil =>
          cases jobs with
          | nil => simp [poolKernelLayer, poolStop, PoolResult.observe, PoolInput.expected,
              select, used]
          | cons j js =>
              have he := poolPotential_launch ([] : List (Slot α)) j js
              have hi := hresume ⟨n + 1, [Slot.fresh j], js⟩ (by
                change poolPotential [Slot.fresh j] js ≤ fuel
                simpa using (by omega : poolPotential ([] ++ [Slot.fresh j]) js ≤ fuel))
              simpa [poolKernelLayer, hworkers, hwindow, observe_launch,
                PoolInput.expected, Slot.fresh] using hi
      | cons slot slots =>
          by_cases hs : slot.remaining = 0
          · have he := poolPotential_commit slot slots jobs hs
            have hi := hresume ⟨if slot.job.accepted then n else n + 1, slots, jobs⟩
              (by change poolPotential slots jobs ≤ fuel; omega)
            simp only [poolKernelLayer, hs, ↓reduceIte, observe_commit, hi, pushforward_pure]
            congr 1
            cases ha : slot.job.accepted <;>
              simp [commitObservation, PoolInput.expected, select, used, ha, Nat.add_comm]
          · have he := poolPotential_tick_lt slot slots jobs hs
            cases jobs with
            | nil =>
                have hi := hresume ⟨n + 1, (slot :: slots).map Slot.tick, []⟩
                  (by change poolPotential ((slot :: slots).map Slot.tick) [] ≤ fuel; omega)
                simpa [poolKernelLayer, hs, observe_tick, PoolInput.expected,
                  Slot.tick, Function.comp_def] using hi
            | cons j js =>
                by_cases hc : running (slot :: slots) < workers ∧ slots.length + 1 < window
                · have he' := poolPotential_launch (slot :: slots) j js
                  have hi := hresume ⟨n + 1, (slot :: slots) ++ [Slot.fresh j], js⟩
                    (by change poolPotential ((slot :: slots) ++ [Slot.fresh j]) js ≤ fuel; omega)
                  simpa [poolKernelLayer, hs, hc, observe_launch, PoolInput.expected,
                    Slot.fresh] using hi
                · have hi := hresume ⟨n + 1, (slot :: slots).map Slot.tick, j :: js⟩
                    (by
                      change poolPotential ((slot :: slots).map Slot.tick) (j :: js) ≤ fuel
                      omega)
                  simpa [poolKernelLayer, hs, hc, observe_tick, PoolInput.expected,
                    Slot.tick, Function.comp_def] using hi

/-- The input family names the complete hidden tape and records available
potential. Exact input weights suffice here; probabilistic tape generation is
composed outside this deterministic scheduling derivation. -/
def poolPre (fuel : Nat) (s : PoolInput α) : Generic.RAssn Weight (PoolInput α) (PoolInput α) :=
  fun μ ν => μ = Weight.pure s ∧ ν = Weight.pure s ∧ s.potential ≤ fuel

def poolPost (s : PoolInput α) :
    Generic.RAssn Weight (PoolObservation α) (PoolResult α) :=
  fun μ ν => μ = Weight.pure s.expected ∧ pushforward PoolResult.observe ν = μ

def poolReference (_ : Nat) (s : PoolInput α) : Weight (PoolObservation α) :=
  Weight.pure s.expected

def poolKernel (workers window fuel : Nat) (s : PoolInput α) : Weight (PoolResult α) :=
  Weight.pure (poolFuel workers window fuel s.quota s.slots s.jobs)

/-- The complete event-loop contract is derived through the shared recursion
rule from the local continuation contract above. It proves the joint result and
stopping-ticket observation, including exhausted partial populations. -/
theorem poolFuel_quad (workers window : Nat) (hworkers : 0 < workers)
    (hwindow : 0 < window) (fuel : Nat) (s : PoolInput α) :
    Generic.quad (poolPre fuel s) (poolReference fuel) (poolKernel workers window fuel)
      (poolPost s) := by
  apply Generic.quad_recursion_family poolPre (fun _ => poolPost)
    poolReference (poolKernel workers window)
    (fun _ _ s => Weight.pure s.expected)
    (fun _ => poolKernelLayer workers window)
    (fun _ => rfl) ?_ ?_ ?_ fuel s
  · intro n
    funext s
    exact (poolKernelLayer_pure workers window (poolFuel workers window n) s).symm
  · intro s μ ν h
    rcases h with ⟨rfl, rfl, henergy⟩
    simp only [Weight.outcome_bind, Weight.pure_bind]
    constructor
    · rfl
    · rcases s with ⟨quota, slots, jobs⟩
      have hempty : slots = [] ∧ jobs = [] := by
        change poolPotential slots jobs ≤ 0 at henergy
        cases slots with
        | cons slot slots => simp [poolPotential] at henergy
        | nil =>
            constructor
            · rfl
            · cases jobs with
              | nil => rfl
              | cons j js => simp [poolPotential] at henergy
      rcases hempty with ⟨rfl, rfl⟩
      cases quota <;>
        simp [poolKernel, poolReference, poolFuel, poolStop, PoolResult.observe,
          PoolInput.expected, select, used]
  · intro n k l hkl s μ ν h
    rcases h with ⟨rfl, rfl, henergy⟩
    simp only [Weight.outcome_bind, Weight.pure_bind]
    constructor
    · rfl
    · apply poolKernelLayer_contract workers window hworkers hwindow n l ?_ s henergy
      intro next hnext
      have hc := hkl next (Weight.pure next) (Weight.pure next) ⟨rfl, rfl, hnext⟩
      simp only [Weight.outcome_bind, Weight.pure_bind, poolPost] at hc
      exact hc.2.trans hc.1

/-- Point-input consequence of the rule derivation, convenient for composing
with a probabilistic finite-tape sampler. -/
theorem poolFuel_observed (workers window : Nat) (hworkers : 0 < workers)
    (hwindow : 0 < window) (fuel : Nat) (s : PoolInput α)
    (hs : s.potential ≤ fuel) :
    pushforward PoolResult.observe (poolKernel workers window fuel s) =
      Weight.pure s.expected := by
  have h := poolFuel_quad workers window hworkers hwindow fuel s
    (Weight.pure s) (Weight.pure s) ⟨rfl, rfl, hs⟩
  simp only [Weight.outcome_bind, Weight.pure_bind, poolPost, poolReference] at h
  exact h.2

end
end RelOL.Prob.ParallelSampling

/-!
## Local scheduler invariants and the complete finite-tape contract

Launch and completion preserve the outstanding tape. Commitment removes exactly
its head, and acceptance decides whether to prepend that value. Thus the proof
tracks a launch prefix; it never assumes that unfinished results remain iid after
observing completion times. The counters satisfy an exact conservation law.
-/

namespace RelOL.Prob.ParallelSampling

variable {α : Type}

private theorem potential_zero (slots : List (Slot α)) (jobs : List (Job α))
    (h : poolPotential slots jobs = 0) : slots = [] ∧ jobs = [] := by
  cases slots with
  | cons s ss => simp [poolPotential] at h
  | nil =>
      constructor
      · rfl
      · cases jobs with
        | nil => rfl
        | cons j js => simp [poolPotential] at h

/-- All sufficiently fueled executions have the complete sequential result,
including the partial population and exhaustion flag. The second component
identifies the precise stopping ticket used by the work contract. -/
theorem poolFuel_correct (workers window : Nat) (hworkers : 0 < workers)
    (hwindow : 0 < window) (fuel quota : Nat)
    (slots : List (Slot α)) (jobs : List (Job α))
    (hfuel : poolPotential slots jobs ≤ fuel) :
    (poolFuel workers window fuel quota slots jobs).answer =
        select quota (slots.map Slot.job ++ jobs) ∧
    (poolFuel workers window fuel quota slots jobs).committed =
        used quota (slots.map Slot.job ++ jobs) := by
  have ho := poolFuel_observed workers window hworkers hwindow fuel
    (⟨quota, slots, jobs⟩ : PoolInput α) hfuel
  simp only [poolKernel, pushforward_pure, PoolResult.observe, PoolInput.expected] at ho
  have he : ((poolFuel workers window fuel quota slots jobs).answer,
      (poolFuel workers window fuel quota slots jobs).committed) =
        (select quota (slots.map Slot.job ++ jobs), used quota (slots.map Slot.job ++ jobs)) := by
    classical
    by_contra hne
    have hh := congrFun ho ((poolFuel workers window fuel quota slots jobs).answer,
      (poolFuel workers window fuel quota slots jobs).committed)
    simp [Weight.pure, hne] at hh
  exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩

/-- The public result agrees with sequential ordered selection for every tape,
so arbitrary dependencies between values, acceptance, and durations are allowed. -/
theorem pool_answer (workers window quota : Nat) (hworkers : 0 < workers)
    (hwindow : 0 < window) (jobs : List (Job α)) :
    (pool workers window quota jobs).answer = select quota jobs := by
  simpa [pool, poolPotential] using
    (poolFuel_correct workers window hworkers hwindow (waitingPotential jobs)
      quota [] jobs (by simp [poolPotential])).1

theorem pool_committed (workers window quota : Nat) (hworkers : 0 < workers)
    (hwindow : 0 < window) (jobs : List (Job α)) :
    (pool workers window quota jobs).committed = used quota jobs := by
  simpa [pool, poolPotential] using
    (poolFuel_correct workers window hworkers hwindow (waitingPotential jobs)
      quota [] jobs (by simp [poolPotential])).2

/-- Every launched ticket is either committed or discarded. Completed but
uncommitted slots still count as discarded work at an early successful return. -/
theorem poolFuel_accounting (workers window fuel quota : Nat)
    (slots : List (Slot α)) (jobs : List (Job α)) :
    (poolFuel workers window fuel quota slots jobs).started + slots.length =
      (poolFuel workers window fuel quota slots jobs).committed +
        (poolFuel workers window fuel quota slots jobs).discarded := by
  induction fuel generalizing quota slots jobs with
  | zero => simp [poolFuel, poolStop]
  | succ fuel ih =>
      cases quota with
      | zero => simp [poolFuel, poolLayer, poolStop]
      | succ n =>
          cases slots with
          | nil =>
              cases jobs with
              | nil => simp [poolFuel, poolLayer, poolStop]
              | cons j js =>
                  by_cases hp : 0 < workers ∧ 0 < window
                  · have hi := ih (n + 1) [Slot.fresh j] js
                    simp [poolFuel, poolLayer, hp, PoolResult.launch] at *
                    omega
                  · simp [poolFuel, poolLayer, hp, poolStop]
          | cons s ss =>
              by_cases hs : s.remaining = 0
              · have hi := ih (if s.job.accepted then n else n + 1) ss jobs
                simp [poolFuel, poolLayer, hs, PoolResult.commit]
                omega
              · cases jobs with
                | nil =>
                    have hi := ih (n + 1) ((s :: ss).map Slot.tick) []
                    simpa [poolFuel, poolLayer, hs, PoolResult.tick] using hi
                | cons j js =>
                    by_cases hc : running (s :: ss) < workers ∧ ss.length + 1 < window
                    · have hi := ih (n + 1) ((s :: ss) ++ [Slot.fresh j]) js
                      simp [poolFuel, poolLayer, hs, hc, PoolResult.launch] at *
                      omega
                    · have hi := ih (n + 1) ((s :: ss).map Slot.tick) (j :: js)
                      simpa [poolFuel, poolLayer, hs, hc, PoolResult.tick] using hi

/-- A nonempty request returns only after a commitment (or exhaustion), leaving
strictly fewer than `window` launched tickets outstanding. The extra zero-quota
premise records this strictness when reasoning inside a recursive continuation. -/
theorem poolFuel_discarded_lt (workers window : Nat) (hwindow : 0 < window)
    (fuel quota : Nat) (slots : List (Slot α)) (jobs : List (Job α))
    (hfuel : poolPotential slots jobs ≤ fuel) (hslots : slots.length ≤ window)
    (hzero : quota = 0 → slots.length < window) :
    (poolFuel workers window fuel quota slots jobs).discarded < window := by
  induction fuel generalizing quota slots jobs with
  | zero =>
      obtain ⟨rfl, rfl⟩ := potential_zero slots jobs (Nat.eq_zero_of_le_zero hfuel)
      simpa [poolFuel, poolStop] using hwindow
  | succ fuel ih =>
      cases quota with
      | zero => simpa [poolFuel, poolLayer, poolStop] using hzero rfl
      | succ n =>
          cases slots with
          | nil =>
              cases jobs with
              | nil => simpa [poolFuel, poolLayer, poolStop] using hwindow
              | cons j js =>
                  by_cases hp : 0 < workers ∧ 0 < window
                  · have he := poolPotential_launch ([] : List (Slot α)) j js
                    have hi := ih (n + 1) [Slot.fresh j] js
                      (by simpa using (by omega : poolPotential ([] ++ [Slot.fresh j]) js ≤ fuel))
                      (by simp; omega) (by omega)
                    simpa [poolFuel, poolLayer, hp, PoolResult.launch] using hi
                  · simpa [poolFuel, poolLayer, hp, poolStop] using hwindow
          | cons s ss =>
              simp only [List.length_cons] at hslots
              by_cases hs : s.remaining = 0
              · have he := poolPotential_commit s ss jobs hs
                have hi := ih (if s.job.accepted then n else n + 1) ss jobs
                  (by omega) (by omega) (by omega)
                simpa [poolFuel, poolLayer, hs, PoolResult.commit] using hi
              · have he := poolPotential_tick_lt s ss jobs hs
                cases jobs with
                | nil =>
                    have hi := ih (n + 1) ((s :: ss).map Slot.tick) [] (by omega)
                      (by simpa using hslots) (by omega)
                    simpa [poolFuel, poolLayer, hs, PoolResult.tick] using hi
                | cons j js =>
                    by_cases hc : running (s :: ss) < workers ∧ ss.length + 1 < window
                    · have he' := poolPotential_launch (s :: ss) j js
                      have hi := ih (n + 1) ((s :: ss) ++ [Slot.fresh j]) js
                        (by omega) (by simp; omega) (by omega)
                      simpa [poolFuel, poolLayer, hs, hc, PoolResult.launch] using hi
                    · have hi := ih (n + 1) ((s :: ss).map Slot.tick) (j :: js)
                        (by omega) (by simpa using hslots) (by omega)
                      simpa [poolFuel, poolLayer, hs, hc, PoolResult.tick] using hi

/-- Exact conservation, connected to the reference stopping ticket. -/
theorem pool_started_eq (workers window quota : Nat) (hworkers : 0 < workers)
    (hwindow : 0 < window) (jobs : List (Job α)) :
    (pool workers window quota jobs).started = used quota jobs +
      (pool workers window quota jobs).discarded := by
  have h := poolFuel_accounting workers window (waitingPotential jobs) quota [] jobs
  change (pool workers window quota jobs).started + 0 =
    (pool workers window quota jobs).committed + (pool workers window quota jobs).discarded at h
  simpa only [Nat.add_zero, pool_committed _ _ _ hworkers hwindow] using h

theorem pool_discarded_le (workers window quota : Nat) (hwindow : 0 < window)
    (jobs : List (Job α)) :
    (pool workers window quota jobs).discarded ≤ window - 1 := by
  have h := poolFuel_discarded_lt workers window hwindow (waitingPotential jobs)
    quota [] jobs (by simp [poolPotential]) (by simp) (by simpa using fun _ => hwindow)
  change (pool workers window quota jobs).discarded < window at h
  omega

/-- The sliding launch window, rather than worker count alone, bounds work. -/
theorem pool_started_le (workers window quota : Nat) (hworkers : 0 < workers)
    (hwindow : 0 < window) (jobs : List (Job α)) :
    (pool workers window quota jobs).started ≤ used quota jobs + window - 1 := by
  rw [pool_started_eq workers window quota hworkers hwindow]
  have h := pool_discarded_le workers window quota hwindow jobs
  omega

/-- A finite tape can launch each unlaunched ticket at most once. -/
theorem poolFuel_started_le (workers window fuel quota : Nat)
    (slots : List (Slot α)) (jobs : List (Job α)) :
    (poolFuel workers window fuel quota slots jobs).started ≤ jobs.length := by
  induction fuel generalizing quota slots jobs with
  | zero => simp [poolFuel, poolStop]
  | succ fuel ih =>
      cases quota with
      | zero => simp [poolFuel, poolLayer, poolStop]
      | succ n =>
          cases slots with
          | nil =>
              cases jobs with
              | nil => simp [poolFuel, poolLayer, poolStop]
              | cons j js =>
                  by_cases hp : 0 < workers ∧ 0 < window
                  · simpa [poolFuel, poolLayer, hp, PoolResult.launch] using
                      Nat.add_le_add_right (ih (n + 1) [Slot.fresh j] js) 1
                  · simp [poolFuel, poolLayer, hp, poolStop]
          | cons slot slots =>
              by_cases hs : slot.remaining = 0
              · simpa [poolFuel, poolLayer, hs, PoolResult.commit] using
                  ih (if slot.job.accepted then n else n + 1) slots jobs
              · cases jobs with
                | nil =>
                    simpa [poolFuel, poolLayer, hs, PoolResult.tick] using
                      ih (n + 1) ((slot :: slots).map Slot.tick) []
                | cons j js =>
                    by_cases hc : running (slot :: slots) < workers ∧ slots.length + 1 < window
                    · simpa [poolFuel, poolLayer, hs, hc, PoolResult.launch] using
                        Nat.add_le_add_right
                          (ih (n + 1) ((slot :: slots) ++ [Slot.fresh j]) js) 1
                    · simpa [poolFuel, poolLayer, hs, hc, PoolResult.tick] using
                        ih (n + 1) ((slot :: slots).map Slot.tick) (j :: js)

theorem pool_started_le_length (workers window quota : Nat) (jobs : List (Job α)) :
    (pool workers window quota jobs).started ≤ jobs.length :=
  poolFuel_started_le workers window (waitingPotential jobs) quota [] jobs

end RelOL.Prob.ParallelSampling

/-!
## Worker capacity and launch-window invariants

The worker bound counts only unfinished jobs; completed results occupy the
launch window until commitment. Both invariants hold for the actual fresh-launch
event loop, with and without a proposal cap.
-/

namespace RelOL.Prob.ParallelSampling

variable {α : Type}

@[simp] theorem running_nil : running ([] : List (Slot α)) = 0 := rfl

theorem running_cons (slot : Slot α) (slots : List (Slot α)) :
    running (slot :: slots) = (if 0 < slot.remaining then 1 else 0) + running slots := by
  by_cases h : 0 < slot.remaining <;> simp [running, h, Nat.add_comm]

@[simp] theorem running_launch (slots : List (Slot α)) (j : Job α) :
    running (slots ++ [Slot.fresh j]) = running slots + 1 := by
  simp [running, Slot.fresh]

theorem running_tick_le (slots : List (Slot α)) :
    running (slots.map Slot.tick) ≤ running slots := by
  induction slots with
  | nil => simp
  | cons slot slots ih =>
      simp only [List.map_cons, running_cons, Slot.tick]
      split_ifs <;> omega

/-- The number of simultaneous workers and the number of uncommitted tickets
have separate bounds. Their distinction matters for speculative-work bounds. -/
def CapacityInvariant (workers window : Nat) (s : EventState α) : Prop :=
  running s.slots ≤ workers ∧ s.slots.length ≤ window

theorem eventAction_launch_space (workers window : Nat) (limited : Bool)
    (s : EventState α) (h : eventAction workers window limited s = .launch) :
    running s.slots < workers ∧ s.slots.length < window := by
  unfold eventAction at h
  split at h
  · contradiction
  · split at h
    · split at h
      · simp_all [running]
      · contradiction
    · split at h
      · contradiction
      · split at h
        · simp_all
        · contradiction

theorem CapacityInvariant.launch {workers window : Nat} {s : EventState α}
    (hspace : running s.slots < workers ∧ s.slots.length < window) (j : Job α) :
    CapacityInvariant workers window (s.launch j) := by
  simp only [CapacityInvariant, EventState.launch, running_launch, List.length_append,
    List.length_singleton]
  omega

theorem CapacityInvariant.tick {workers window : Nat} {s : EventState α}
    (h : CapacityInvariant workers window s) : CapacityInvariant workers window s.tick := by
  exact ⟨(running_tick_le _).trans h.1, by simpa [EventState.tick] using h.2⟩

theorem CapacityInvariant.commit {workers window : Nat} {s : EventState α}
    (h : CapacityInvariant workers window s) : CapacityInvariant workers window s.commit := by
  cases hs : s.slots with
  | nil => simpa [EventState.commit, hs] using h
  | cons slot slots =>
      simp only [CapacityInvariant, EventState.commit, hs]
      simp only [CapacityInvariant, hs, running_cons, List.length_cons] at h
      constructor <;> omega

noncomputable section

/-- Each actual event preserves both bounds, including a random launch. -/
theorem eventStep_capacity (law : Weight (Job α)) (workers window : Nat) (limited : Bool)
    (s : EventState α) (hs : CapacityInvariant workers window s) (t : EventState α)
    (ht : t ∈ Weight.support (eventStep law workers window limited s)) :
    CapacityInvariant workers window t := by
  cases ha : eventAction workers window limited s with
  | stop =>
      simp only [eventStep, ha, Weight.support_pure, Set.mem_singleton_iff] at ht
      exact ht ▸ hs
  | launch =>
      simp only [eventStep, ha, pushforward] at ht
      obtain ⟨j, _, ht⟩ := (Weight.mem_support_bind_iff _ _ _).mp ht
      simp only [Weight.support_pure, Set.mem_singleton_iff] at ht
      subst t
      exact CapacityInvariant.launch (eventAction_launch_space workers window limited s ha) j
  | tick =>
      simp only [eventStep, ha, Weight.support_pure, Set.mem_singleton_iff] at ht
      exact ht ▸ hs.tick
  | commit =>
      simp only [eventStep, ha, Weight.support_pure, Set.mem_singleton_iff] at ht
      exact ht ▸ hs.commit

/-- No supported full-loop execution exceeds its worker or ticket capacity. -/
theorem eventRun_capacity (law : Weight (Job α)) (workers window : Nat) (limited : Bool)
    (s : EventState α) (hs : CapacityInvariant workers window s) (t : EventState α)
    (ht : t ∈ Weight.support (eventRun law workers window limited s)) :
    CapacityInvariant workers window t :=
  (loopSem_support_invariant (eventActive workers window limited)
    (eventStep law workers window limited) (CapacityInvariant workers window)
    (fun s hs _ t ht => eventStep_capacity law workers window limited s hs t ht) s hs t ht).1

theorem eventRun_initial_capacity (law : Weight (Job α)) (workers window quota cap : Nat)
    (limited : Bool) (t : EventState α)
    (ht : t ∈ Weight.support
      (eventRun law workers window limited (EventState.initial quota cap))) :
    CapacityInvariant workers window t :=
  eventRun_capacity law workers window limited _
    (by simp [CapacityInvariant, EventState.initial]) t ht

end
end RelOL.Prob.ParallelSampling

/-!
## Forward event-loop and continuation interpreter correspondence

The probabilistic implementation samples only at launch. Its reconstruction
proof introduces a finite ghost suffix. This part shows that executing that
ghost loop is exactly the deterministic event interpreter verified by the
recursion rule, including all work counters and elapsed completion ticks.
The induction uses a finite sampled tape's potential, not a global runtime bound.
-/

namespace RelOL.Prob.ParallelSampling

variable {α : Type}

def Result.prefix (xs : List α) : Result α → Result α
  | .success ys => .success (xs ++ ys)
  | .exhausted ys => .exhausted (xs ++ ys)

/-- Interpret a backward continuation result in a forward accumulated state. -/
def EventState.accumulate (s : EventState α) (r : PoolResult α) : PoolResult α :=
  ⟨r.answer.prefix s.values, s.started + r.started, s.committed + r.committed,
    r.discarded, s.elapsed + r.elapsed⟩

@[simp] theorem Result.prefix_nil (r : Result α) : r.prefix [] = r := by
  cases r <;> simp [Result.prefix]

@[simp] theorem accumulate_launch (s : EventState α) (j : Job α) (r : PoolResult α) :
    (s.launch j).accumulate r = s.accumulate r.launch := by
  simp [EventState.accumulate, EventState.launch, PoolResult.launch,
    Nat.add_comm, Nat.add_left_comm]

@[simp] theorem accumulate_tick (s : EventState α) (r : PoolResult α) :
    s.tick.accumulate r = s.accumulate r.tick := by
  simp [EventState.accumulate, EventState.tick, PoolResult.tick,
    Nat.add_comm, Nat.add_left_comm]

theorem accumulate_commit (n : Nat) (slot : Slot α) (slots : List (Slot α))
    (budget : Nat) (values : List α) (started committed elapsed : Nat) (r : PoolResult α) :
    (EventState.commit
      ⟨n + 1, slot :: slots, budget, values, started, committed, elapsed⟩).accumulate r =
      (⟨n + 1, slot :: slots, budget, values, started, committed, elapsed⟩ :
        EventState α).accumulate
        (r.commit slot.job) := by
  cases ha : slot.job.accepted <;> cases hr : r.answer <;>
    simp [EventState.commit, EventState.accumulate, PoolResult.commit, Result.prefix,
      Result.prepend, ha, hr, List.append_assoc, Nat.add_comm, Nat.add_left_comm]

@[simp] theorem accumulate_stop (s : EventState α) :
    s.accumulate (poolStop s.quota s.slots) = s.observe := by
  by_cases h : s.quota = 0 <;>
    simp [EventState.accumulate, poolStop, EventState.observe, Result.prefix, h]

noncomputable section

def ghostObserved (workers window : Nat) (s : EventState α) (jobs : List (Job α)) :
    Weight (PoolResult α) :=
  pushforward (fun p => p.1.observe)
    (loopSem (fun p => eventActive workers window true p.1) (ghostEventStep workers window)
      (s, jobs))

private theorem ghostObserved_stop (workers window : Nat) (s : EventState α)
    (jobs : List (Job α)) (h : eventAction workers window true s = .stop) :
    ghostObserved workers window s jobs = Weight.pure s.observe := by
  unfold ghostObserved
  rw [loopSem_neg (by simp [eventActive, h])]
  exact pushforward_pure _ _

private theorem ghostObserved_launch (workers window : Nat) (s : EventState α)
    (j : Job α) (jobs : List (Job α)) (h : eventAction workers window true s = .launch) :
    ghostObserved workers window s (j :: jobs) =
      ghostObserved workers window (s.launch j) jobs := by
  unfold ghostObserved
  rw [loopSem_pos (by simp [eventActive, h]), ghostEventStep, h]
  simp only [Weight.pure_bind]

private theorem ghostObserved_tick (workers window : Nat) (s : EventState α)
    (jobs : List (Job α)) (h : eventAction workers window true s = .tick) :
    ghostObserved workers window s jobs = ghostObserved workers window s.tick jobs := by
  unfold ghostObserved
  rw [loopSem_pos (by simp [eventActive, h]), ghostEventStep, h]
  simp only [Weight.pure_bind]

private theorem ghostObserved_commit (workers window : Nat) (s : EventState α)
    (jobs : List (Job α)) (h : eventAction workers window true s = .commit) :
    ghostObserved workers window s jobs = ghostObserved workers window s.commit jobs := by
  unfold ghostObserved
  rw [loopSem_pos (by simp [eventActive, h]), ghostEventStep, h]
  simp only [Weight.pure_bind]

/-- Full forward/backward interpreter equality. The budget equals the remaining
ghost suffix length; accumulated values and accounting are arbitrary. -/
theorem ghostObserved_poolFuel (workers window : Nat) (hworkers : 0 < workers)
    (hwindow : 0 < window) (fuel : Nat) (s : EventState α) (jobs : List (Job α))
    (hbudget : s.budget = jobs.length) (hfuel : poolPotential s.slots jobs ≤ fuel) :
    ghostObserved workers window s jobs =
      Weight.pure (s.accumulate (poolFuel workers window fuel s.quota s.slots jobs)) := by
  induction fuel generalizing s jobs with
  | zero =>
      have hempty : s.slots = [] ∧ jobs = [] := by
        cases hs : s.slots with
        | cons slot slots => simp [poolPotential, hs] at hfuel
        | nil =>
            constructor
            · rfl
            · cases jobs with
              | nil => rfl
              | cons j js => simp [poolPotential, hs] at hfuel
      obtain ⟨hs, rfl⟩ := hempty
      have ha : eventAction workers window true s = .stop := by
        simp [eventAction, hs, hbudget]
      rw [ghostObserved_stop workers window s [] ha]
      simp [poolFuel]
  | succ fuel ih =>
      rcases s with ⟨quota, slots, budget, values, started, committed, elapsed⟩
      dsimp only at hbudget hfuel ⊢
      subst budget
      cases quota with
      | zero =>
          rw [ghostObserved_stop workers window _ jobs (by simp [eventAction])]
          simp [poolFuel, poolLayer, EventState.observe, EventState.accumulate,
            poolStop, Result.prefix]
      | succ n =>
          cases slots with
          | nil =>
              cases jobs with
              | nil =>
                  rw [ghostObserved_stop workers window _ [] (by simp [eventAction])]
                  simp [poolFuel, poolLayer, EventState.observe, EventState.accumulate,
                    poolStop, Result.prefix]
              | cons j js =>
                  have ha : eventAction workers window true
                      ⟨n + 1, [], (j :: js).length, values, started, committed, elapsed⟩ =
                          .launch := by
                    simp [eventAction, hworkers, hwindow]
                  rw [ghostObserved_launch workers window _ j js ha]
                  have he := poolPotential_launch ([] : List (Slot α)) j js
                  have hi := ih
                    (EventState.launch
                      ⟨n + 1, [], (j :: js).length, values, started, committed, elapsed⟩ j)
                    js (by simp [EventState.launch]) (by
                      simp only [EventState.launch, List.nil_append]
                      simpa using (by omega : poolPotential ([] ++ [Slot.fresh j]) js ≤ fuel))
                  rw [hi, accumulate_launch]
                  simp [poolFuel, poolLayer, hworkers, hwindow, EventState.launch]
          | cons slot slots =>
              by_cases hs : slot.remaining = 0
              · have ha : eventAction workers window true
                    ⟨n + 1, slot :: slots, jobs.length, values, started, committed, elapsed⟩ =
                      .commit := by
                  simp [eventAction, hs]
                rw [ghostObserved_commit workers window _ jobs ha]
                have he := poolPotential_commit slot slots jobs hs
                have hi := ih
                  (EventState.commit
                    ⟨n + 1, slot :: slots, jobs.length, values, started, committed, elapsed⟩)
                  jobs (by simp [EventState.commit]) (by
                    change poolPotential slots jobs ≤ fuel
                    omega)
                rw [hi]
                simp only [EventState.commit, Nat.add_sub_cancel,
                  poolFuel, poolLayer, hs, ↓reduceIte]
                exact congrArg Weight.pure
                  (accumulate_commit n slot slots jobs.length values started committed elapsed
                    (poolFuel workers window fuel
                      (if slot.job.accepted then n else n + 1) slots jobs))
              · have he := poolPotential_tick_lt slot slots jobs hs
                cases jobs with
                | nil =>
                    have ha : eventAction workers window true
                        ⟨n + 1, slot :: slots, 0, values, started, committed, elapsed⟩ =
                              .tick := by
                      simp [eventAction, hs]
                    simp only [List.length_nil]
                    rw [ghostObserved_tick workers window _ [] ha]
                    have hi := ih
                      (EventState.tick
                        ⟨n + 1, slot :: slots, 0, values, started, committed, elapsed⟩)
                      [] (by rfl) (by
                        change poolPotential ((slot :: slots).map Slot.tick) [] ≤ fuel
                        omega)
                    rw [hi, accumulate_tick]
                    simp [poolFuel, poolLayer, hs, EventState.tick]
                | cons j js =>
                    by_cases hc : running (slot :: slots) < workers ∧ slots.length + 1 < window
                    · have ha : eventAction workers window true
                          ⟨n + 1, slot :: slots, (j :: js).length, values,
                            started, committed, elapsed⟩ =
                          .launch := by
                        simp [eventAction, hs, hc]
                      rw [ghostObserved_launch workers window _ j js ha]
                      have he' := poolPotential_launch (slot :: slots) j js
                      have hi := ih
                        (EventState.launch
                          ⟨n + 1, slot :: slots, (j :: js).length, values,
                            started, committed, elapsed⟩ j)
                        js (by simp [EventState.launch]) (by
                          change poolPotential ((slot :: slots) ++ [Slot.fresh j]) js ≤ fuel
                          omega)
                      rw [hi, accumulate_launch]
                      simp [poolFuel, poolLayer, hs, hc, EventState.launch]
                    · have ha : eventAction workers window true
                          ⟨n + 1, slot :: slots, (j :: js).length, values,
                            started, committed, elapsed⟩ =
                              .tick := by
                        simp [eventAction, hs, hc]
                      rw [ghostObserved_tick workers window _ (j :: js) ha]
                      have hi := ih
                        (EventState.tick
                          ⟨n + 1, slot :: slots, (j :: js).length, values,
                            started, committed, elapsed⟩)
                        (j :: js) (by rfl) (by
                          change poolPotential ((slot :: slots).map Slot.tick) (j :: js) ≤ fuel
                          omega)
                      rw [hi, accumulate_tick]
                      simp [poolFuel, poolLayer, hs, hc, EventState.tick]

/-- The finite ghost loop computes the complete work-accounted worker-pool run. -/
theorem ghostObserved_pool (workers window quota : Nat) (hworkers : 0 < workers)
    (hwindow : 0 < window) (jobs : List (Job α)) :
    ghostObserved workers window (EventState.initial quota jobs.length) jobs =
      Weight.pure (pool workers window quota jobs) := by
  have h := ghostObserved_poolFuel workers window hworkers hwindow (waitingPotential jobs)
    (EventState.initial quota jobs.length) jobs rfl (by simp [EventState.initial, poolPotential])
  simpa [pool, EventState.initial, EventState.accumulate] using h

/-- Extra interpreter fuel cannot change values, work counters, or elapsed ticks.
The public evaluator chooses one sufficient potential; this theorem justifies
eliminating fuel from the algorithm's observable interface. -/
theorem poolFuel_irrelevant (workers window : Nat) (hworkers : 0 < workers)
    (hwindow : 0 < window) (fuel fuel' quota : Nat) (slots : List (Slot α))
    (jobs : List (Job α)) (hfuel : poolPotential slots jobs ≤ fuel)
    (hfuel' : poolPotential slots jobs ≤ fuel') :
    poolFuel workers window fuel quota slots jobs =
      poolFuel workers window fuel' quota slots jobs := by
  let s : EventState α := ⟨quota, slots, jobs.length, [], 0, 0, 0⟩
  have h :=
    (ghostObserved_poolFuel workers window hworkers hwindow fuel s jobs rfl hfuel).symm.trans
    (ghostObserved_poolFuel workers window hworkers hwindow fuel' s jobs rfl hfuel')
  simp only [s, EventState.accumulate, Result.prefix_nil, Nat.zero_add] at h
  classical
  by_contra hne
  have he := congrFun h (poolFuel workers window fuel quota slots jobs)
  simp [Weight.pure, hne] at he

end
end RelOL.Prob.ParallelSampling
