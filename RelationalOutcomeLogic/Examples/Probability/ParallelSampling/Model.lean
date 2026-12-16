import RelationalOutcomeLogic.Prob.Language

/-!
# Jobs and the worker pool

Job laws, the event-driven worker pool, and its event loop with sampling at launch.
-/

/-!
## Jobs and observable populations

A job jointly samples its value, acceptance decision, and runtime. No independence
between these fields is assumed. `ticks + 1` is its positive, finite duration;
the law need not have a common runtime bound. Launches in one generation use a
fixed law, independently. Exhaustion remains observable in the capped interface.
-/

namespace RelOL.Prob.ParallelSampling

variable {α : Type}

structure Job (α : Type) where
  value : α
  accepted : Bool
  ticks : Nat
  deriving DecidableEq

def Job.duration (j : Job α) : Nat := j.ticks + 1

@[simp] theorem Job.duration_pos (j : Job α) : 0 < j.duration := Nat.zero_lt_succ _

inductive Result (α : Type) where
  | success (population : List α)
  | exhausted (population : List α)
  deriving DecidableEq

def Result.population : Result α → List α
  | .success xs | .exhausted xs => xs

def Result.prepend (a : α) : Result α → Result α
  | .success xs => .success (a :: xs)
  | .exhausted xs => .exhausted (a :: xs)

/-- Ordered selection, including the partial population on proposal exhaustion. -/
def select : Nat → List (Job α) → Result α
  | 0, _ => .success []
  | _ + 1, [] => .exhausted []
  | n + 1, j :: js =>
      if j.accepted then (select n js).prepend j.value else select (n + 1) js

/-- Number of prefix tickets required before success or proposal exhaustion. -/
def used : Nat → List (Job α) → Nat
  | 0, _ => 0
  | _ + 1, [] => 0
  | n + 1, j :: js => 1 + if j.accepted then used n js else used (n + 1) js

noncomputable section

/-- Finite ghost prefixes only: no distribution on an infinite random tape. -/
def draws (law : Weight (Job α)) : Nat → Weight (List (Job α))
  | 0 => Weight.pure []
  | m + 1 => Weight.bind law fun j =>
      Weight.bind (draws law m) fun js => Weight.pure (j :: js)

theorem draws_probability (law : Weight (Job α)) (hlaw : Weight.IsProbability law)
    (m : Nat) : Weight.IsProbability (draws law m) := by
  induction m with
  | zero => exact Weight.isProbability_pure _
  | succ m ih =>
      exact Weight.IsProbability.bind hlaw (fun _ =>
        Weight.IsProbability.bind ih (fun _ => Weight.isProbability_pure _))

/-- A finite ghost sampler produces exactly the requested number of tickets. -/
theorem draws_support_length (law : Weight (Job α)) (m : Nat) (jobs : List (Job α))
    (h : jobs ∈ Weight.support (draws law m)) : jobs.length = m := by
  induction m generalizing jobs with
  | zero =>
      simp only [draws, Weight.support_pure, Set.mem_singleton_iff] at h
      subst jobs
      rfl
  | succ m ih =>
      obtain ⟨j, _, hj⟩ := (Weight.mem_support_bind_iff _ _ _).mp h
      obtain ⟨js, hjs, hcons⟩ := (Weight.mem_support_bind_iff _ _ _).mp hj
      simp only [Weight.support_pure, Set.mem_singleton_iff] at hcons
      subst jobs
      simp [ih js hjs]

end
end RelOL.Prob.ParallelSampling

/-!
## An ordered, event-driven worker pool

The active list is in launch order. Its entries have ticket IDs `frontier + i`;
this representation makes duplicate IDs and reordering impossible. A zero
remaining duration is a completed result buffered until its predecessors commit.
Only positive remaining durations occupy worker slots. Launches respect both
worker capacity and a separate window of uncommitted tickets.

`poolFuel` executes actual launch, completion-tick, and commitment transitions.
The potential in `pool` supplies sufficient fuel for every finite input tape;
it is not an algorithmic runtime cutoff. The following invariant module proves
that the answer and accounting are independent of sufficient fuel.
-/

namespace RelOL.Prob.ParallelSampling

variable {α : Type}

structure Slot (α : Type) where
  job : Job α
  remaining : Nat
  deriving DecidableEq

def Slot.fresh (j : Job α) : Slot α := ⟨j, j.duration⟩
def Slot.tick (s : Slot α) : Slot α := { s with remaining := s.remaining - 1 }

/-- Each entry includes its eventual commitment transition. -/
def activePotential (slots : List (Slot α)) : Nat :=
  (slots.map fun s => s.remaining + 1).sum

/-- Unlaunched entries include launch, duration ticks, and commitment. -/
def waitingPotential (jobs : List (Job α)) : Nat :=
  (jobs.map fun j => j.duration + 2).sum

def poolPotential (slots : List (Slot α)) (jobs : List (Job α)) : Nat :=
  activePotential slots + waitingPotential jobs

def running (slots : List (Slot α)) : Nat :=
  (slots.filter fun s => 0 < s.remaining).length

/-- Observable answer and proposal accounting. `discarded` counts launched jobs
cancelled at success, including completed results that never committed. -/
structure PoolResult (α : Type) where
  answer : Result α
  started : Nat
  committed : Nat
  discarded : Nat
  elapsed : Nat
  deriving DecidableEq

def PoolResult.launch (r : PoolResult α) : PoolResult α :=
  { r with started := r.started + 1 }

def PoolResult.tick (r : PoolResult α) : PoolResult α :=
  { r with elapsed := r.elapsed + 1 }

def PoolResult.commit (j : Job α) (r : PoolResult α) : PoolResult α :=
  { r with answer := if j.accepted then r.answer.prepend j.value else r.answer
           committed := r.committed + 1 }

def poolStop (quota : Nat) (slots : List (Slot α)) : PoolResult α :=
  ⟨if quota = 0 then .success [] else .exhausted [], 0, 0, slots.length, 0⟩

/-- One local transition layer. `resume` receives the remaining quota, ordered
launched window, and unlaunched suffix. A commit takes priority over new launches;
otherwise the pool fills free capacity before advancing time. -/
def poolLayer (workers window : Nat)
    (resume : Nat → List (Slot α) → List (Job α) → PoolResult α)
    (quota : Nat) (slots : List (Slot α)) (jobs : List (Job α)) : PoolResult α :=
  match quota, slots, jobs with
  | 0, _, _ => poolStop 0 slots
  | _ + 1, [], [] => poolStop 1 []
  | n + 1, s :: ss, js =>
      if s.remaining = 0 then
        (resume (if s.job.accepted then n else n + 1) ss js).commit s.job
      else
        match js with
        | j :: rest =>
            if running (s :: ss) < workers ∧ (s :: ss).length < window then
              (resume (n + 1) ((s :: ss) ++ [Slot.fresh j]) rest).launch
            else (resume (n + 1) ((s :: ss).map Slot.tick) js).tick
        | [] => (resume (n + 1) ((s :: ss).map Slot.tick) []).tick
  | n + 1, [], j :: js =>
      -- The public interface requires positive capacity and window.
      if 0 < workers ∧ 0 < window then
        (resume (n + 1) [Slot.fresh j] js).launch
      else poolStop 1 []

def poolFuel (workers window : Nat) :
    Nat → Nat → List (Slot α) → List (Job α) → PoolResult α
  | 0, quota, slots, _ => poolStop quota slots
  | fuel + 1, quota, slots, jobs =>
      poolLayer workers window (poolFuel workers window fuel) quota slots jobs

/-- Finite-tape execution. Positive capacities are hypotheses of the contracts. -/
def pool (workers window quota : Nat) (jobs : List (Job α)) : PoolResult α :=
  poolFuel workers window (waitingPotential jobs) quota [] jobs

@[simp] theorem activePotential_nil : activePotential ([] : List (Slot α)) = 0 := rfl
@[simp] theorem waitingPotential_nil : waitingPotential ([] : List (Job α)) = 0 := rfl
@[simp] theorem activePotential_cons (s : Slot α) (ss : List (Slot α)) :
    activePotential (s :: ss) = s.remaining + 1 + activePotential ss := by
  simp [activePotential]
@[simp] theorem waitingPotential_cons (j : Job α) (js : List (Job α)) :
    waitingPotential (j :: js) = j.duration + 2 + waitingPotential js := by
  simp [waitingPotential]
@[simp] theorem activePotential_append (xs ys : List (Slot α)) :
    activePotential (xs ++ ys) = activePotential xs + activePotential ys := by
  simp [activePotential]
@[simp] theorem activePotential_fresh (j : Job α) :
    activePotential [Slot.fresh j] = j.duration + 1 := by
  simp [Slot.fresh]

/-- Launching consumes one unit of potential, even for unbounded job durations. -/
theorem poolPotential_launch (slots : List (Slot α)) (j : Job α) (js : List (Job α)) :
    poolPotential (slots ++ [Slot.fresh j]) js + 1 =
      poolPotential slots (j :: js) := by
  simp [poolPotential, Slot.fresh]
  omega

/-- Buffered commitment consumes one unit of potential. -/
theorem poolPotential_commit (s : Slot α) (ss : List (Slot α))
    (js : List (Job α)) (hs : s.remaining = 0) :
    poolPotential ss js + 1 = poolPotential (s :: ss) js := by
  simp [poolPotential, hs]
  omega

theorem activePotential_tick_le (slots : List (Slot α)) :
    activePotential (slots.map Slot.tick) ≤ activePotential slots := by
  induction slots with
  | nil => simp
  | cons s ss ih =>
      simp only [List.map_cons, activePotential_cons, Slot.tick]
      omega

/-- Every completion-tick branch has a running head, so it makes progress even
when later jobs finish first. There is no required common duration bound. -/
theorem poolPotential_tick_lt (s : Slot α) (ss : List (Slot α))
    (js : List (Job α)) (hs : s.remaining ≠ 0) :
    poolPotential ((s :: ss).map Slot.tick) js < poolPotential (s :: ss) js := by
  have ht := activePotential_tick_le ss
  simp only [poolPotential, List.map_cons, activePotential_cons, Slot.tick]
  omega

@[simp] theorem jobs_tick (slots : List (Slot α)) :
    (slots.map Slot.tick).map Slot.job = slots.map Slot.job := by
  simp [List.map_map, Function.comp_def, Slot.tick]

@[simp] theorem jobs_launch (slots : List (Slot α)) (j : Job α)
    (js : List (Job α)) :
    (slots ++ [Slot.fresh j]).map Slot.job ++ js =
      slots.map Slot.job ++ j :: js := by
  simp [Slot.fresh, List.append_assoc]

end RelOL.Prob.ParallelSampling

/-!
## Fresh sampling at launch in the worker-pool event loop

The executable semantics draws a job only on a launch transition. A finite ghost
suffix is introduced by a reconstruction rule, never by the implementation.
Tick and commit retain the already sampled jobs, including the dependence of
their values on observed completion information. The same transition function
also defines the uncapped loop by disabling the proposal-budget check.
-/

namespace RelOL.Prob.ParallelSampling

variable {α : Type}

structure EventState (α : Type) where
  quota : Nat
  slots : List (Slot α)
  budget : Nat
  values : List α
  started : Nat
  committed : Nat
  elapsed : Nat
  deriving DecidableEq

inductive PoolAction where
  | stop | launch | commit | tick
  deriving DecidableEq

def eventAction (workers window : Nat) (limited : Bool) (s : EventState α) : PoolAction :=
  if s.quota = 0 then .stop else
  match s.slots with
  | [] => if (0 < s.budget ∨ limited = false) ∧ 0 < workers ∧ 0 < window
      then .launch else .stop
  | head :: _ => if head.remaining = 0 then .commit else
      if (0 < s.budget ∨ limited = false) ∧
          running s.slots < workers ∧ s.slots.length < window
      then .launch else .tick

def EventState.launch (s : EventState α) (j : Job α) : EventState α :=
  { s with slots := s.slots ++ [Slot.fresh j], budget := s.budget - 1,
           started := s.started + 1 }

def EventState.tick (s : EventState α) : EventState α :=
  { s with slots := s.slots.map Slot.tick, elapsed := s.elapsed + 1 }

def EventState.commit (s : EventState α) : EventState α :=
  match s.slots with
  | [] => s
  | head :: tail =>
      { s with
        slots := tail
        quota := if head.job.accepted then s.quota - 1 else s.quota
        values := if head.job.accepted then s.values ++ [head.job.value] else s.values
        committed := s.committed + 1 }

def EventState.initial (quota cap : Nat) : EventState α := ⟨quota, [], cap, [], 0, 0, 0⟩

def EventState.observe (s : EventState α) : PoolResult α :=
  ⟨if s.quota = 0 then .success s.values else .exhausted s.values,
   s.started, s.committed, s.slots.length, s.elapsed⟩

noncomputable section

/-- The implementation's random draw occurs exactly at launch. -/
def eventStep (law : Weight (Job α)) (workers window : Nat) (limited : Bool)
    (s : EventState α) : Weight (EventState α) :=
  match eventAction workers window limited s with
  | .stop => Weight.pure s
  | .launch => pushforward s.launch law
  | .commit => Weight.pure s.commit
  | .tick => Weight.pure s.tick

def eventActive (workers window : Nat) (limited : Bool) (s : EventState α) : Prop :=
  eventAction workers window limited s ≠ .stop

def eventRun (law : Weight (Job α)) (workers window : Nat) (limited : Bool) :
    EventState α → Weight (EventState α) :=
  loopSem (eventActive workers window limited) (eventStep law workers window limited)

/-- Both finite and uncapped interfaces use the actual same worker-pool loop. -/
def freshCollector (law : Weight (Job α)) (workers window quota cap : Nat) :
    Weight (PoolResult α) :=
  pushforward EventState.observe (eventRun law workers window true (EventState.initial quota cap))

def uncappedCollector (law : Weight (Job α)) (workers window quota : Nat) :
    Weight (PoolResult α) :=
  pushforward EventState.observe (eventRun law workers window false (EventState.initial quota 0))

def eventReconstruction (law : Weight (Job α)) (s : EventState α) :
    Weight (EventState α × List (Job α)) :=
  pushforward (fun jobs => (s, jobs)) (draws law s.budget)

def ghostEventStep (workers window : Nat) (s : EventState α × List (Job α)) :
    Weight (EventState α × List (Job α)) :=
  match eventAction workers window true s.1 with
  | .stop => Weight.pure s
  | .launch => match s.2 with
    | [] => 0
    | j :: js => Weight.pure (s.1.launch j, js)
  | .commit => Weight.pure (s.1.commit, s.2)
  | .tick => Weight.pure (s.1.tick, s.2)

theorem eventAction_launch_budget (workers window : Nat) (s : EventState α)
    (h : eventAction workers window true s = .launch) : 0 < s.budget := by
  unfold eventAction at h
  split at h
  · contradiction
  · split at h
    · split at h
      · simp_all
      · contradiction
    · split at h
      · contradiction
      · split at h
        · simp_all
        · contradiction

@[simp] theorem EventState.commit_budget (s : EventState α) : s.commit.budget = s.budget := by
  cases hs : s.slots <;> simp [EventState.commit, hs]

/-- The one-event reconstruction square. No assertion of posterior independence
of the active slots is used: only the unlaunched suffix is fresh. -/
theorem event_reconstruction_step (law : Weight (Job α)) (workers window : Nat)
    (s : EventState α) :
    Weight.bind (eventReconstruction law s) (ghostEventStep workers window) =
      Weight.bind (eventStep law workers window true s) (eventReconstruction law) := by
  rw [eventReconstruction, bind_pushforward]
  cases ha : eventAction workers window true s with
  | stop => simp [ghostEventStep, eventStep, ha, eventReconstruction, pushforward]
  | tick => simp [ghostEventStep, eventStep, ha, eventReconstruction, EventState.tick,
      pushforward]
  | commit => simp [ghostEventStep, eventStep, ha, eventReconstruction, pushforward]
  | launch =>
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
      (Nat.ne_of_gt (eventAction_launch_budget workers window s ha))
    simp only [hm, draws, Weight.bind_assoc, Weight.pure_bind, ghostEventStep, ha,
      eventStep, eventReconstruction, EventState.launch,
      Nat.succ_sub_one, pushforward]

theorem event_reconstruction_quad (law : Weight (Job α)) (workers window : Nat) :
    Generic.quad (Generic.lifted (eventReconstruction law))
      (eventStep law workers window true) (ghostEventStep workers window)
      (Generic.lifted (eventReconstruction law)) :=
  Generic.quad_lifted (event_reconstruction_step law workers window)

/-- Local reconstruction and guard compatibility prove the complete lazy loop,
including all finite-runtime bookkeeping and any possible divergence. -/
theorem event_loop_quad (law : Weight (Job α)) (workers window : Nat) :
    Generic.quad (Generic.lifted (eventReconstruction law))
      (eventRun law workers window true)
      (loopSem (fun s => eventActive workers window true s.1) (ghostEventStep workers window))
      (Generic.lifted (eventReconstruction law)) := by
  apply quad_lifted_while
  · intro s t ht
    obtain ⟨jobs, _, hpair⟩ := (Weight.mem_support_bind_iff _ _ _).mp ht
    simp only [Weight.support_pure, Set.mem_singleton_iff] at hpair
    subst t
    rfl
  · exact event_reconstruction_quad law workers window

theorem eventReconstruction_observe (law : Weight (Job α))
    (hlaw : Weight.IsProbability law) (s : EventState α) :
    pushforward (fun p => p.1.observe) (eventReconstruction law s) =
      Weight.pure s.observe := by
  rw [eventReconstruction, pushforward, bind_pushforward]
  change Weight.bind (draws law s.budget) (fun _ => Weight.pure s.observe) = Weight.pure s.observe
  exact Weight.bind_const_of_isProbability _ (draws_probability law hlaw _) _

/-- Erasing the finite ghost suffix preserves the actual collector's observations. -/
theorem event_loop_observed (law : Weight (Job α)) (hlaw : Weight.IsProbability law)
    (workers window : Nat) (s : EventState α) :
    pushforward EventState.observe (eventRun law workers window true s) =
      Weight.bind (eventReconstruction law s) (fun t =>
        pushforward (fun p => p.1.observe)
          (loopSem (fun p => eventActive workers window true p.1)
            (ghostEventStep workers window) t)) := by
  have h := Generic.quad_lifted_iff.mp (event_loop_quad law workers window) s
  have ho := congrArg (pushforward (fun p => p.1.observe)) h
  simp only [Weight.outcome_bind, pushforward_bind,
    eventReconstruction_observe law hlaw] at ho
  exact ho.symm

end
end RelOL.Prob.ParallelSampling
