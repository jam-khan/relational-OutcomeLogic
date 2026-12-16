import RelationalOutcomeLogic.Prob.Reconstruction

/-!
# Parallel sampling: the programs

A population of `quota` accepted values is drawn by rejection sampling. The
reference proposes one job at a time. The collector launches jobs into a pool of
workers, lets each run for its sampled duration, and commits them in launch
order. It discards any jobs launched past the quota.

A job's value, acceptance and duration are sampled jointly, with no independence
between them. An optional budget caps the number of proposals. Without one,
a run can be arbitrarily long.
-/

namespace RelOL.Prob.ParallelSampling

variable {α : Type}

/-- One proposal. Its duration is `ticks + 1`. -/
structure Job (α : Type) where
  value : α
  accepted : Bool
  ticks : Nat

/-- The committed part of a run: quota still needed, accepted values, proposals used. -/
structure Tally (α : Type) where
  quota : Nat
  values : List α
  count : Nat

/-- Commit one proposal. -/
def Tally.add (t : Tally α) (j : Job α) : Tally α where
  quota := if j.accepted then t.quota - 1 else t.quota
  values := if j.accepted then t.values ++ [j.value] else t.values
  count := t.count + 1

/-- Nothing committed yet. -/
def Tally.init (quota : Nat) : Tally α := ⟨quota, [], 0⟩

/-! ## The reference: one proposal at a time -/

/-- Reference state. `budget = none` means proposals are not capped. -/
structure Ref (α : Type) where
  tally : Tally α
  budget : Option Nat

/-- The reference continues while the quota is unmet and the budget lasts. -/
def Ref.Active (r : Ref α) : Prop := r.tally.quota ≠ 0 ∧ r.budget ≠ some 0

instance (r : Ref α) : Decidable r.Active := inferInstanceAs (Decidable (_ ∧ _))

/-- Propose and commit one job. -/
def Ref.next (r : Ref α) (j : Job α) : Ref α := ⟨r.tally.add j, r.budget.map (· - 1)⟩

/-- The reference's initial state. -/
def Ref.init (quota : Nat) (cap : Option Nat) : Ref α := ⟨Tally.init quota, cap⟩

/-! ## The collector: a pool of workers, committing in launch order -/

/-- A launched job and the time it still needs. -/
structure Slot (α : Type) where
  job : Job α
  remaining : Nat

/-- A job as it is launched. -/
def Slot.fresh (j : Job α) : Slot α := ⟨j, j.ticks + 1⟩

/-- One unit of time passes. -/
def Slot.tick (s : Slot α) : Slot α := ⟨s.job, s.remaining - 1⟩

/-- Collector state. `slots` holds the launched, uncommitted jobs in launch order; a
slot with `remaining = 0` has finished and waits for its predecessors. -/
structure State (α : Type) where
  tally : Tally α
  budget : Option Nat
  slots : List (Slot α)
  started : Nat

/-- Jobs occupying a worker. -/
def running (slots : List (Slot α)) : Nat := (slots.filter fun s => s.remaining ≠ 0).length

/-- A launch needs budget, a free worker and room in the window of uncommitted jobs. -/
def State.CanLaunch (workers window : Nat) (s : State α) : Prop :=
  s.budget ≠ some 0 ∧ running s.slots < workers ∧ s.slots.length < window

instance (workers window : Nat) (s : State α) : Decidable (s.CanLaunch workers window) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Scheduler decisions. -/
inductive Action where
  | stop | launch | commit | tick
  deriving DecidableEq

/-- Commit the oldest job once it has finished; otherwise launch if allowed; otherwise
let time pass. Stop when the quota is met, or when nothing runs and nothing may start. -/
def State.action (workers window : Nat) (s : State α) : Action :=
  if s.tally.quota = 0 then .stop else
  match s.slots with
  | head :: _ =>
      if head.remaining = 0 then .commit
      else if s.CanLaunch workers window then .launch else .tick
  | [] => if s.CanLaunch workers window then .launch else .stop

/-- Launch a job. -/
def State.launch (s : State α) (j : Job α) : State α :=
  { s with budget := s.budget.map (· - 1), slots := s.slots ++ [Slot.fresh j],
           started := s.started + 1 }

/-- Time passes for every launched job. -/
def State.tick (s : State α) : State α := { s with slots := s.slots.map Slot.tick }

/-- Commit the oldest launched job. -/
def State.commit (s : State α) : State α :=
  match s.slots with
  | [] => s
  | head :: tail => { s with tally := s.tally.add head.job, slots := tail }

/-- The collector's initial state. -/
def State.init (quota : Nat) (cap : Option Nat) : State α := ⟨Tally.init quota, cap, [], 0⟩

/-- The collector runs until the scheduler stops. -/
def State.Active (workers window : Nat) (s : State α) : Prop :=
  s.action workers window ≠ .stop

noncomputable section

/-- Turn a population law into a program with unit input for use in a quadruple. -/
def sampler {β : Type} (law : Weight β) (μ : Weight Unit) : Weight β :=
  Weight.bind μ fun _ => law

/-- One reference iteration: sample a job and commit it. -/
def refStep (law : Weight (Job α)) (r : Ref α) : Weight (Ref α) := pushforward r.next law

/-- The sequential rejection sampler. -/
def reference (law : Weight (Job α)) : Ref α → Weight (Ref α) :=
  loopSem Ref.Active (refStep law)

/-- One scheduler event. The only random draw is the job sampled at launch. -/
def step (law : Weight (Job α)) (workers window : Nat) (s : State α) : Weight (State α) :=
  match s.action workers window with
  | .stop => Weight.pure s
  | .launch => pushforward s.launch law
  | .commit => Weight.pure s.commit
  | .tick => Weight.pure s.tick

/-- The event loop. -/
def run (law : Weight (Job α)) (workers window : Nat) : State α → Weight (State α) :=
  loopSem (State.Active workers window) (step law workers window)

/-- The reference's committed outcome. -/
def referenceTally (law : Weight (Job α)) (quota : Nat) (cap : Option Nat) :
    Weight (Tally α) :=
  pushforward Ref.tally (reference law (Ref.init quota cap))

/-- The collector's final states. -/
def collector (law : Weight (Job α)) (workers window quota : Nat) (cap : Option Nat) :
    Weight (State α) :=
  run law workers window (State.init quota cap)

end

end RelOL.Prob.ParallelSampling
