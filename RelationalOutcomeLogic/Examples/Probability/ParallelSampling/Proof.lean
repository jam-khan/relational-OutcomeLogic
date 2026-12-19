import RelationalOutcomeLogic.Examples.Probability.ParallelSampling.Spec
import RelationalOutcomeLogic.Tactics

/-!
# Parallel sampling: the proof

One ranked observation relates the collector to the reference. The view of a
collector state is the reference state reached by committing its launched jobs
in launch order, up to the quota. Then:

* a launch below the quota is one reference iteration;
* ticks, commits and launches past the quota leave the view unchanged, and
  decrease a rank: twice the time still owed to the jobs the reference proposes,
  plus the free room in the window.

`RankedObservation.sound` turns these local squares into equality of the final
views, divergence included. Termination, the population law and the expected
proposals then come from the reference (`Spec`), and the discarded work from a
support invariant of the collector.
-/

namespace RelOL.Prob.ParallelSampling

open scoped ENNReal

variable {α : Type}

/-! ## The view -/

/-- Commit jobs in order until the quota is met. -/
def Tally.addAll (t : Tally α) : List (Job α) → Tally α
  | [] => t
  | j :: js => if t.quota = 0 then t else (t.add j).addAll js

/-- The jobs left over once the quota is met. -/
def Tally.surplus (t : Tally α) : List (Job α) → Nat
  | [] => 0
  | j :: js => if t.quota = 0 then js.length + 1 else (t.add j).surplus js

/-- Time still owed to the slots that `addAll` commits, plus one unit each for the commit. -/
def Tally.owed (t : Tally α) : List (Slot α) → Nat
  | [] => 0
  | s :: ss => if t.quota = 0 then 0 else s.remaining + 1 + (t.add s.job).owed ss

/-- The jobs of the launched slots. -/
def State.jobs (s : State α) : List (Job α) := s.slots.map Slot.job

/-- The reference state a collector state stands for. Budget spent on surplus jobs is
given back: the reference never proposes them. -/
def State.view (s : State α) : Ref α :=
  ⟨s.tally.addAll s.jobs, s.budget.map (· + s.tally.surplus s.jobs)⟩

/-- The rank that silent events decrease. -/
def State.rank (window : Nat) (s : State α) : Nat :=
  2 * s.tally.owed s.slots + (window - s.slots.length)

section Lemmas

variable {t : Tally α}

theorem Tally.addAll_of_quota (h : t.quota = 0) (js : List (Job α)) : t.addAll js = t := by
  cases js <;> simp [Tally.addAll, h]

theorem Tally.surplus_of_quota (h : t.quota = 0) (js : List (Job α)) :
    t.surplus js = js.length := by
  cases js <;> simp [Tally.surplus, h]

theorem Tally.addAll_append (t : Tally α) (js : List (Job α)) (j : Job α) :
    t.addAll (js ++ [j]) =
      if (t.addAll js).quota = 0 then t.addAll js else (t.addAll js).add j := by
  induction js generalizing t with
  | nil => by_cases h : t.quota = 0 <;> simp [Tally.addAll, h]
  | cons j' js ih =>
    by_cases h : t.quota = 0
    · simp [Tally.addAll, h]
    · simp only [List.cons_append, Tally.addAll, h, ite_false, ih]

theorem Tally.surplus_append (t : Tally α) (js : List (Job α)) (j : Job α) :
    t.surplus (js ++ [j]) = t.surplus js + if (t.addAll js).quota = 0 then 1 else 0 := by
  induction js generalizing t with
  | nil => by_cases h : t.quota = 0 <;> simp [Tally.surplus, Tally.addAll, h]
  | cons j' js ih =>
    by_cases h : t.quota = 0
    · simp [Tally.surplus, Tally.addAll, h]
    · simp only [List.cons_append, Tally.surplus, Tally.addAll, h, ite_false, ih]

theorem Tally.surplus_of_addAll (t : Tally α) (js : List (Job α))
    (h : (t.addAll js).quota ≠ 0) : t.surplus js = 0 := by
  induction js generalizing t with
  | nil => rfl
  | cons j js ih =>
    by_cases ht : t.quota = 0
    · simp [Tally.addAll, ht] at h
    · simp only [Tally.addAll, ht, ite_false] at h
      simp only [Tally.surplus, ht, ite_false, ih _ h]

theorem Tally.owed_append (t : Tally α) (ss : List (Slot α)) (x : Slot α)
    (h : (t.addAll (ss.map Slot.job)).quota = 0) : t.owed (ss ++ [x]) = t.owed ss := by
  induction ss generalizing t with
  | nil => simp_all [Tally.owed, Tally.addAll]
  | cons s ss ih =>
    by_cases ht : t.quota = 0
    · simp [Tally.owed, ht]
    · simp only [List.map_cons, Tally.addAll, ht, ite_false] at h
      simp only [List.cons_append, Tally.owed, ht, ite_false, ih _ h]

theorem Tally.owed_tick_le (t : Tally α) (ss : List (Slot α)) :
    t.owed (ss.map Slot.tick) ≤ t.owed ss := by
  induction ss generalizing t with
  | nil => simp [Tally.owed]
  | cons s ss ih =>
    by_cases ht : t.quota = 0
    · simp [Tally.owed, ht]
    · simp only [List.map_cons, Tally.owed, ht, ite_false, Slot.tick]
      have := ih (t.add s.job)
      omega

theorem Tally.owed_tick_lt (t : Tally α) (s : Slot α) (ss : List (Slot α))
    (ht : t.quota ≠ 0) (hs : s.remaining ≠ 0) :
    t.owed ((s :: ss).map Slot.tick) < t.owed (s :: ss) := by
  simp only [List.map_cons, Tally.owed, ht, ite_false, Slot.tick]
  have := Tally.owed_tick_le (t.add s.job) ss
  omega

@[simp] theorem jobs_tick (ss : List (Slot α)) :
    (ss.map Slot.tick).map Slot.job = ss.map Slot.job := by
  simp [List.map_map, Function.comp_def, Slot.tick]

end Lemmas

/-! ## The local squares -/

section Squares

variable {workers window : Nat} {s : State α}

@[simp] theorem State.launch_tally (s : State α) (j : Job α) : (s.launch j).tally = s.tally :=
  rfl

@[simp] theorem State.launch_budget (s : State α) (j : Job α) :
    (s.launch j).budget = s.budget.map (· - 1) := rfl

@[simp] theorem State.launch_jobs (s : State α) (j : Job α) :
    (s.launch j).jobs = s.jobs ++ [j] := by
  simp [State.launch, State.jobs, Slot.fresh]

theorem State.view_tick (s : State α) : s.tick.view = s.view := by
  simp [State.view, State.tick, State.jobs, Function.comp_def, Slot.tick]

theorem State.view_commit (h : s.tally.quota ≠ 0) : s.commit.view = s.view := by
  rcases hs : s.slots with _ | ⟨head, tail⟩
  · simp [State.commit, hs]
  · simp [State.commit, State.view, State.jobs, hs, Tally.addAll, Tally.surplus, h]

theorem State.view_launch_surplus (h : (s.tally.addAll s.jobs).quota = 0)
    (hb : s.budget ≠ some 0) (j : Job α) : (s.launch j).view = s.view := by
  simp only [State.view, State.launch_tally, State.launch_budget, State.launch_jobs,
    Tally.addAll_append, Tally.surplus_append, h, ite_true, Ref.mk.injEq, true_and]
  rcases hbud : s.budget with _ | b
  · rfl
  · have : b ≠ 0 := fun hb0 => hb (by rw [hbud, hb0])
    simp only [Option.map_some, Option.some.injEq]
    omega

theorem State.view_launch_visible (h : (s.tally.addAll s.jobs).quota ≠ 0) (j : Job α) :
    (s.launch j).view = s.view.next j := by
  have hs0 := Tally.surplus_of_addAll _ _ h
  simp only [State.view, State.launch_tally, State.launch_budget, State.launch_jobs,
    Tally.addAll_append, h, ite_false, Tally.surplus_append, hs0, Ref.next, Ref.mk.injEq,
    true_and]
  rcases s.budget with _ | b <;> simp

/-- The progress and accounting proofs use the same scheduler decisions. -/
private theorem State.action_spec (s : State α) (workers window : Nat) :
    match s.action workers window with
    | .stop => True
    | .launch => s.CanLaunch workers window
    | .commit => ∃ head tail, s.slots = head :: tail ∧ head.remaining = 0
    | .tick => ∃ head tail, s.slots = head :: tail ∧ head.remaining ≠ 0 := by
  by_cases hq : s.tally.quota = 0
  · simp [State.action, hq]
  cases hs : s.slots with
  | nil => by_cases can : s.CanLaunch workers window <;> simp [State.action, hq, hs, can]
  | cons head tail =>
    by_cases done : head.remaining = 0
    · simp [State.action, hq, hs, done]
    by_cases can : s.CanLaunch workers window <;> simp [State.action, hq, hs, done, can]

/-- When the scheduler stops, the quota is met or nothing may start. -/
theorem State.stop_cases (hw : 0 < workers) (hv : 0 < window)
    (h : s.action workers window = .stop) :
    s.tally.quota = 0 ∨ (s.slots = [] ∧ s.budget = some 0) := by
  unfold State.action at h
  by_cases hq : s.tally.quota = 0
  · exact Or.inl hq
  · simp only [hq, ite_false] at h
    right
    rcases hs : s.slots with _ | ⟨head, tail⟩
    · simp only [hs] at h
      split at h
      · contradiction
      · rename_i hl
        refine ⟨rfl, ?_⟩
        by_contra hb
        exact hl ⟨hb, by simp [running, hs, hw], by simp [hs, hv]⟩
    · simp only [hs] at h
      split at h
      · contradiction
      · split at h <;> contradiction

theorem State.view_tally_of_stop (hw : 0 < workers) (hv : 0 < window)
    (h : ¬ s.Active workers window) : s.view.tally = s.tally := by
  rcases State.stop_cases hw hv (not_not.mp h) with hq | ⟨hs, _⟩
  · exact Tally.addAll_of_quota hq _
  · simp [State.view, State.jobs, hs, Tally.addAll]

theorem State.view_stopped (hw : 0 < workers) (hv : 0 < window)
    (h : ¬ s.Active workers window) : ¬ s.view.Active := by
  rcases State.stop_cases hw hv (not_not.mp h) with hq | ⟨hs, hb⟩
  · intro ha
    exact ha.1 (by simp [State.view, Tally.addAll_of_quota hq, hq])
  · intro ha
    exact ha.2 (by simp [State.view, State.jobs, hs, hb, Tally.surplus])

end Squares

noncomputable section

/-- The ranked observation: launches below the quota are visible reference iterations,
every other event is a silent step that decreases `State.rank`. -/
def observation {law : Weight (Job α)} (hlaw : Weight.IsProbability law)
    {workers window : Nat} (hw : 0 < workers) (hv : 0 < window) :
    RankedObservation (fun s : State α => Weight.pure s.view) (fun _ => True)
      (State.Active workers window) (step law workers window) Ref.Active (refStep law) where
  rank := State.rank window
  done s _ hs r hr := by
    rw [Algebra.Weighted.eq_of_mem_support_pure hr]
    exact State.view_stopped hw hv hs
  step s _ hs := by
    have hq : s.tally.quota ≠ 0 := fun hq => hs (by simp [State.action, hq])
    have decision := s.action_spec workers window
    generalize ha : s.action workers window = a at decision
    cases a
    · exact absurd ha hs
    · -- launch
      have hcan : s.CanLaunch workers window := decision
      by_cases hsur : (s.tally.addAll s.jobs).quota = 0
      · right
        refine ⟨?_, ?_⟩
        · simp only [step, ha, bind_pushforward,
            State.view_launch_surplus hsur hcan.1]
          exact Weight.bind_const_of_isProbability _ hlaw _
        · intro t ht
          simp only [step, ha] at ht
          obtain ⟨j, _, hj⟩ := (Weight.mem_support_bind_iff _ _ _).mp ht
          rw [Algebra.Weighted.eq_of_mem_support_pure hj]
          have hown : (s.launch j).tally.owed (s.launch j).slots = s.tally.owed s.slots :=
            Tally.owed_append _ _ _ hsur
          simp only [State.rank, hown]
          simp only [State.launch, List.length_append, List.length_singleton]
          have := hcan.2.2
          omega
      · left
        refine ⟨?_, ?_⟩
        · intro r hr
          rw [Algebra.Weighted.eq_of_mem_support_pure hr]
          refine ⟨hsur, ?_⟩
          simp only [State.view, Tally.surplus_of_addAll _ _ hsur, add_zero, Option.map_id']
          exact hcan.1
        · simp only [step, ha, bind_pushforward, Weight.pure_bind, refStep,
            State.view_launch_visible hsur]
          rfl
    · -- commit
      right
      obtain ⟨head, tail, hs', hrem⟩ := decision
      refine ⟨?_, ?_⟩
      · simp only [step, ha, Weight.pure_bind, State.view_commit hq]
      · intro t ht
        simp only [step, ha] at ht
        rw [Algebra.Weighted.eq_of_mem_support_pure ht]
        simp only [State.rank, State.commit, hs', Tally.owed, hq, ite_false, hrem,
          List.length_cons]
        omega
    · -- tick
      right
      obtain ⟨head, tail, hs', hrem⟩ := decision
      refine ⟨?_, ?_⟩
      · simp only [step, ha, Weight.pure_bind, State.view_tick]
      · intro t ht
        simp only [step, ha] at ht
        rw [Algebra.Weighted.eq_of_mem_support_pure ht]
        have hlt := Tally.owed_tick_lt s.tally head tail hq hrem
        simp only [State.rank, State.tick, hs', List.length_map] at hlt ⊢
        omega

/-- The event loop preserves the reconstruction of the reference from the collector. -/
theorem run_quad {law : Weight (Job α)} (hlaw : Weight.IsProbability law)
    {workers window : Nat} (hw : 0 < workers) (hv : 0 < window) :
    quad (lifted fun s : State α => Weight.pure s.view) (run law workers window)
      (reference law) (lifted fun s : State α => Weight.pure s.view) := by
  rol_vcg
  intro s
  simpa only [Weight.pure_bind, run, reference] using
    ((observation hlaw hw hv).sound (fun _ _ _ _ _ => trivial) s trivial).symm

/-- The collector's final view has exactly the reference's law, divergence included. -/
theorem run_view {law : Weight (Job α)} (hlaw : Weight.IsProbability law)
    {workers window : Nat} (hw : 0 < workers) (hv : 0 < window) (s : State α) :
    pushforward State.view (run law workers window s) = reference law s.view := by
  simpa only [Weight.outcome_bind, Weight.pure_bind, pushforward] using
    (quad_lifted_iff.mp (run_quad hlaw hw hv) s).symm

/-! ## Consequences for the collector -/

/-- Work accounting, preserved by every event. -/
def Accounting (window : Nat) (s : State α) : Prop :=
  s.started = s.tally.count + s.slots.length ∧ s.slots.length ≤ window ∧
    (s.tally.quota = 0 → s.slots.length < window)

theorem accounting_step (law : Weight (Job α)) (workers window : Nat) (s : State α)
    (hs : Accounting window s) (ha : s.Active workers window) :
    ∀ t ∈ Weight.support (step law workers window s), Accounting window t := by
  have hq : s.tally.quota ≠ 0 := fun hq => ha (by simp [State.action, hq])
  obtain ⟨hstart, hlen, _⟩ := hs
  intro t ht
  have decision := s.action_spec workers window
  generalize hact : s.action workers window = a at decision
  cases a
  · exact absurd hact ha
  · simp only [step, hact] at ht
    obtain ⟨j, _, hj⟩ := (Weight.mem_support_bind_iff _ _ _).mp ht
    rw [Algebra.Weighted.eq_of_mem_support_pure hj]
    have hroom : s.slots.length < window := decision.2.2
    simp only [Accounting, State.launch, List.length_append, List.length_singleton]
    refine ⟨by omega, by omega, fun h => absurd h hq⟩
  · simp only [step, hact] at ht
    rw [Algebra.Weighted.eq_of_mem_support_pure ht]
    obtain ⟨head, tail, hs', _⟩ := decision
    simp only [hs', List.length_cons] at hstart hlen
    simp only [Accounting, State.commit, hs', Tally.add]
    refine ⟨by omega, by omega, fun _ => by omega⟩
  · simp only [step, hact] at ht
    rw [Algebra.Weighted.eq_of_mem_support_pure ht]
    simp only [Accounting, State.tick, List.length_map]
    exact ⟨hstart, hlen, fun h => absurd h hq⟩

/-- The two loops can stop at different times. Each output is stopped and
the collector has preserved its accounting invariant at every event. -/
theorem accounting_derivation (law : Weight (Job α)) (workers window : Nat) :
    Generic.Derives (Generic.onSupport (fun _ => True) (Accounting window))
      (.while Ref.Active (.act (refStep law)))
      (.while (State.Active workers window) (.act (step law workers window)))
      (Generic.onSupport (fun r => True ∧ ¬ r.Active)
        (fun s => Accounting window s ∧ ¬ s.Active workers window)) := by
  rol_vcg
  intro s hs
  exact (supportedIn_iff _ _).mpr (accounting_step law workers window s hs.1 hs.2)

theorem accounting_init (window quota : Nat) (cap : Option Nat) (hv : 0 < window) :
    Accounting window (State.init quota cap : State α) :=
  ⟨rfl, Nat.zero_le _, fun _ => hv⟩

theorem State.init_view (quota : Nat) (cap : Option Nat) :
    (State.init quota cap : State α).view = Ref.init quota cap := by
  simp [State.view, State.init, State.jobs, Tally.addAll, Tally.surplus, Ref.init]

variable {law : Weight (Job α)} {workers window quota : Nat} {cap : Option Nat}

/-- Every final state is stopped and keeps the accounting invariant. -/
theorem collector_support (hv : 0 < window) :
    ∀ t ∈ Weight.support (collector law workers window quota cap),
      Accounting window t ∧ ¬ t.Active workers window := by
  have result := (accounting_derivation law workers window).sound_at
    (a := Ref.init quota cap) (b := State.init quota cap) (by
      rol_support
      exact accounting_init window quota cap hv)
  exact (supportedIn_iff _ _).mp result.2

/-- Counters agree and at most `window - 1` launched jobs are discarded. -/
theorem collector_work (hw : 0 < workers) (hv : 0 < window) :
    ∀ t ∈ Weight.support (collector law workers window quota cap),
      t.started = t.tally.count + t.slots.length ∧ t.slots.length ≤ window - 1 := by
  intro t ht
  obtain ⟨⟨hstart, _, hzero⟩, hstop⟩ := collector_support hv t ht
  refine ⟨hstart, ?_⟩
  rcases State.stop_cases hw hv (not_not.mp hstop) with hq | ⟨hs, _⟩
  · have := hzero hq
    omega
  · simp [hs]

/-- The final view couples the tally and the work counters, even at zero acceptance. -/
theorem collector_coupled (hlaw : Weight.IsProbability law) (hw : 0 < workers)
    (hv : 0 < window) :
    Coupled (Matches window) (reference law (Ref.init quota cap))
      (collector law workers window quota cap) := by
  apply Coupled.of_pushforward State.view
  · rw [collector, run_view hlaw hw hv, State.init_view]
  · intro s hs
    exact ⟨State.view_tally_of_stop hw hv (collector_support hv s hs).2, collector_work hw hv s hs⟩

/-- The collector commits exactly the reference's tally law. -/
theorem collector_tally (hlaw : Weight.IsProbability law) (hw : 0 < workers)
    (hv : 0 < window) :
    pushforward State.tally (collector law workers window quota cap) =
      referenceTally law quota cap :=
  (coupled_eq_iff.mp ((collector_coupled hlaw hw hv).pushforward
    Ref.tally State.tally (fun _ _ h => h.1))).symm

/-- With positive acceptance, the collector terminates almost surely, even uncapped. -/
theorem collector_probability (hlaw : Weight.IsProbability law)
    (ha : 0 < acceptance law) (hw : 0 < workers) (hv : 0 < window) :
    Weight.IsProbability (collector law workers window quota cap) :=
  (collector_coupled hlaw hw hv).mass_eq.symm.trans (reference_probability hlaw ha _)

/-- Without a cap, the expected number of committed jobs is independent of the
worker count and window size. This includes rejected proposals. -/
theorem collector_expected_committed (hlaw : Weight.IsProbability law)
    (ha : 0 < acceptance law) (hw : 0 < workers) (hv : 0 < window) :
    Weight.expectation (collector law workers window quota none) (fun s => s.tally.count) =
      quota / acceptance law := by
  have h := collector_coupled (quota := quota) (cap := none) hlaw hw hv
  rw [h.swap.expectation_eq (fun s => s.tally.count) (fun r => r.tally.count)
    (fun s r hr => by rw [hr.1]), reference_expected_count_uncapped hlaw ha _ rfl]
  simp [Ref.init, Tally.init, div_eq_mul_inv]

/-- The expected number of launches exceeds the reference bound by at most `window - 1`. -/
theorem collector_expected_started (hlaw : Weight.IsProbability law)
    (ha : 0 < acceptance law) (hw : 0 < workers) (hv : 0 < window) :
    Weight.expectation (collector law workers window quota cap) (fun s => s.started) ≤
      quota * (acceptance law)⁻¹ + (window - 1 : Nat) := by
  have h := collector_coupled (quota := quota) (cap := cap) hlaw hw hv
  refine (h.swap.expectation_le (fun s => s.started)
    (fun r => (r.tally.count : ℝ≥0∞) + (window - 1 : Nat)) ?_).trans ?_
  · rintro s r ⟨htally, hstarted, hlen⟩
    rw [htally, hstarted]
    exact_mod_cast Nat.add_le_add_left hlen _
  · rw [Weight.expectation_add_cost, Weight.expectation_const,
      reference_probability hlaw ha, one_mul]
    exact add_le_add_left (by simpa [Ref.init, Tally.init] using
      reference_expected_count hlaw ha (Ref.init quota cap)) _

/-- Uncapped, the collected population is `quota` independent accepted draws. -/
theorem collector_values (hlaw : Weight.IsProbability law) (ha : 0 < acceptance law)
    (hw : 0 < workers) (hv : 0 < window) :
    pushforward (fun s => s.tally.values) (collector law workers window quota none) =
      iid (conditional law) quota := by
  have hv' : pushforward (fun r' : Ref α => r'.tally.values)
      (reference law (Ref.init quota none)) = iid (conditional law) quota := by
    simpa [Ref.init, Tally.init, pushforward, Weight.bind_pure] using
      reference_values hlaw ha (Ref.init quota none) rfl
  have h := congrArg (pushforward fun t : Tally α => t.values)
    (collector_tally (quota := quota) (cap := none) hlaw hw hv)
  rw [← hv']
  simpa only [referenceTally, pushforward, Weight.bind_assoc, Weight.pure_bind] using h

end

end RelOL.Prob.ParallelSampling
