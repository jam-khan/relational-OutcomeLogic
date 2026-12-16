import RelationalOutcomeLogic.Examples.Probability.ParallelSampling.Correctness

/-!
# The uncapped collector

The uncapped reference and event loop as limits of finite executions, the sliding
window, and population correctness of the uncapped collector.
-/

/-!
## Successful finite prefixes and the uncapped population law

Explicit exhausted results do not form an increasing approximation. Erasing just
those results gives a monotone sequence. Its limit is proved equal to the actual
reference population of unbounded retry loops, rather than defined to be that law.
-/

namespace RelOL.Prob.ParallelSampling
open scoped ENNReal
variable {α β : Type}
noncomputable section

def successValues : Result α → Weight (List α)
  | .success xs => Weight.pure xs
  | .exhausted _ => 0

def successful (law : Weight (Job α)) : Nat → Nat → Weight (List α)
  | _, 0 => Weight.pure []
  | 0, _ + 1 => 0
  | m + 1, n + 1 => Weight.bind law fun j =>
      if j.accepted then pushforward (List.cons j.value) (successful law m n)
      else successful law m (n + 1)

theorem successful_eq_capped (law : Weight (Job α)) (m n : Nat) :
    successful law m n = Weight.bind (capped law m n) successValues := by
  induction m generalizing n with
  | zero => cases n <;> simp [successful, capped, successValues]
  | succ m ih =>
    cases n with
    | zero => simp [successful, capped, successValues]
    | succ n =>
      simp only [successful, capped, Weight.bind_assoc]
      congr 1
      funext j
      cases hj : j.accepted
      · simp only [Bool.false_eq_true, ↓reduceIte, ih]
      · simp only [↓reduceIte, pushforward, Weight.bind_assoc,
          Weight.pure_bind, ih]
        congr 1
        funext r
        cases r <;> simp [Result.prepend, successValues]

theorem successful_mono_succ (law : Weight (Job α)) (m n : Nat) :
    successful law m n ≤ successful law (m + 1) n := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => exact le_rfl
    | succ n => exact bot_le
  | succ m ih =>
    cases n with
    | zero => exact le_rfl
    | succ n =>
      apply Weight.bind_mono_right
      intro j
      cases hj : j.accepted
      · simpa only [hj, Bool.false_eq_true, ↓reduceIte] using ih (n + 1)
      · simpa only [hj, ↓reduceIte, pushforward] using
          Weight.bind_mono_left (ih n) (fun xs => Weight.pure (j.value :: xs))

theorem successful_monotone (law : Weight (Job α)) (n : Nat) :
    Monotone (fun m => successful law m n) :=
  monotone_nat_of_le_succ (fun m => successful_mono_succ law m n)

def successfulLimit (law : Weight (Job α)) (n : Nat) : Weight (List α) :=
  ⨆ m, successful law m n

theorem successful_subprob (law : Weight (Job α)) (hlaw : Weight.IsProbability law)
    (m n : Nat) : Weight.IsSubprob (successful law m n) := by
  rw [successful_eq_capped]
  apply (capped_probability law hlaw m n).isSubprob.bind
  intro r
  cases r <;> simp [successValues]

theorem successfulLimit_subprob (law : Weight (Job α)) (hlaw : Weight.IsProbability law)
    (n : Nat) : Weight.IsSubprob (successfulLimit law n) :=
  Weight.IsSubprob.iSup (successful_monotone law n) (fun m => successful_subprob law hlaw m n)

/-- The primitive accept/retry split, reused at every population size. -/
theorem proposal_split (law : Weight (Job α)) (k : α → Weight β) (retry : Weight β) :
    Weight.bind law (fun j => if j.accepted then k j.value else retry) =
      rejection law • retry + Weight.bind (acceptedWeight law) k := by
  have h := congrArg (fun μ => Weight.bind μ (fun o => match o with
    | none => retry
    | some a => k a)) (trial_decomposition law)
  simp only [trial, Weight.bind_assoc, Weight.pure_bind, Weight.add_bind,
    Weight.smul_bind] at h
  rw [← h]
  congr 1
  funext j
  cases j.accepted <;> rfl

theorem successfulLimit_succ (law : Weight (Job α)) (n : Nat) :
    successfulLimit law (n + 1) =
      rejection law • successfulLimit law (n + 1) +
      Weight.bind (acceptedWeight law) (fun a =>
        pushforward (List.cons a) (successfulLimit law n)) := by
  have hshift : successfulLimit law (n + 1) = ⨆ m, successful law (m + 1) (n + 1) := by
    apply le_antisymm
    · exact iSup_le (fun m => le_iSup_of_le m (successful_mono_succ law m (n + 1)))
    · exact iSup_le (fun m => le_iSup (fun i => successful law i (n + 1)) (m + 1))
  conv_lhs => rw [hshift]
  simp only [successful]
  have hm : Monotone (fun (m : Nat) (j : Job α) => if j.accepted then
      pushforward (List.cons j.value) (successful law m n) else successful law m (n + 1)) := by
    intro i j hij x
    cases hx : x.accepted
    · simpa only [hx, Bool.false_eq_true, ↓reduceIte] using successful_monotone law (n + 1) hij
    · simpa only [hx, ↓reduceIte, pushforward] using Weight.bind_mono_left
        (successful_monotone law n hij) (fun xs => Weight.pure (x.value :: xs))
  rw [← Weight.bind_iSup_right _ _ hm]
  have hi : (⨆ m, fun j : Job α => if j.accepted then
      pushforward (List.cons j.value) (successful law m n) else successful law m (n + 1)) =
      (fun j => if j.accepted then pushforward (List.cons j.value) (successfulLimit law n)
        else successfulLimit law (n + 1)) := by
    funext j
    cases hj : j.accepted
    · simp [hj, successfulLimit]
    · simp only [hj, ↓reduceIte, iSup_apply]
      exact (pushforward_iSup _ _ (successful_monotone law n)).symm
  rw [hi]
  exact proposal_split law (fun a => pushforward (List.cons a) (successfulLimit law n))
    (successfulLimit law (n + 1))

/-- The normalized conditional law follows from a fixed-point equation and a
finite mass bound; infinite fixed points are excluded by that bound. -/
theorem solve_accept_retry (law : Weight (Job α)) (hlaw : Weight.IsProbability law)
    (ha : 0 < acceptance law) (x z : ℝ≥0∞) (hx : x ≠ ∞)
    (heq : x = rejection law * x + z) : x = (acceptance law)⁻¹ * z := by
  have hr : rejection law ≠ ∞ := ne_of_lt ((rejection_le_one law hlaw).trans_lt ENNReal.one_lt_top)
  have hp := congrArg (fun t => t * x) ((acceptance_add_rejection law).trans hlaw)
  rw [add_mul, one_mul] at hp
  have hc : acceptance law * x = z := by
    apply (ENNReal.add_right_inj (ENNReal.mul_ne_top hr hx)).mp
    calc
      rejection law * x + acceptance law * x = x := by rw [add_comm, hp]
      _ = _ := heq
  have h := congrArg (fun t => (acceptance law)⁻¹ * t) hc
  rw [← mul_assoc, ENNReal.inv_mul_cancel ha.ne'
    (ne_of_lt ((acceptance_le_one law hlaw).trans_lt ENNReal.one_lt_top)), one_mul] at h
  exact h

theorem successfulLimit_eq_population (law : Weight (Job α))
    (hlaw : Weight.IsProbability law) (ha : 0 < acceptance law) (n : Nat) :
    successfulLimit law n = population law n := by
  induction n with
  | zero => simp [successfulLimit, successful, population]
  | succ n ih =>
    have hrec : successfulLimit law (n + 1) =
        Weight.bind (conditional law) (fun a => pushforward (List.cons a)
          (successfulLimit law n)) := by
      funext xs
      have hx : successfulLimit law (n + 1) xs ≠ ∞ :=
        ne_of_lt ((ENNReal.le_tsum xs).trans_lt
          ((successfulLimit_subprob law hlaw (n + 1)).trans_lt ENNReal.one_lt_top))
      have h := solve_accept_retry law hlaw ha _ _ hx (congrFun (successfulLimit_succ law n) xs)
      simpa only [conditional, Weight.smul_bind, Pi.smul_apply, smul_eq_mul] using h
    rw [hrec, ih, population, sample_eq_conditional law hlaw ha]
    rfl

end
end RelOL.Prob.ParallelSampling

/-!
## A sliding window and its distributional loop invariant

The protocol retains `w` pending jobs and launches one fresh job before each
commit, so the launch window is `W = w + 1`. It commits the oldest launch ID.
This part abstracts the finite wait until that ticket completes; the event
scheduler separately realizes ordered commitment. Runtime and value can be
arbitrarily dependent within each job.

The proof uses a local queue-rotation square, `quad_lifted`, and the library's
full-loop reconstruction rule. It never assumes equality of complete runs.
-/
namespace RelOL.Prob.ParallelSampling

variable {α σ : Type}
noncomputable section

/-- Sampling an iid finite prefix and appending one fresh draw gives the next prefix. -/
lemma draws_append_one (law : Weight (Job α)) (w : Nat)
    {γ : Type} (f : List (Job α) → Weight γ) :
    Weight.bind (draws law w) (fun js => Weight.bind law (fun j => f (js ++ [j]))) =
      Weight.bind (draws law (w + 1)) f := by
  induction w generalizing f with
  | zero => simp [draws, Weight.bind_assoc]
  | succ w ih =>
      simp only [draws, Weight.bind_assoc, Weight.pure_bind, List.cons_append]
      congr 1
      funext j
      simpa only [draws, Weight.bind_assoc, Weight.pure_bind] using ih (fun js => f (j :: js))

/-- Hidden pending jobs are reconstructed from fresh iid draws. -/
def pending (law : Weight (Job α)) (w : Nat) (s : σ) : Weight (σ × List (Job α)) :=
  Weight.bind (draws law w) fun js => Weight.pure (s, js)

def consume (update : σ → Job α → σ) (s : σ) : List (Job α) → σ × List (Job α)
  | [] => (s, [])
  | j :: js => (update s j, js)

/-- One fresh proposal on the sequential side. -/
def proposalStep (law : Weight (Job α)) (update : σ → Job α → σ) (s : σ) : Weight σ :=
  Weight.bind law (fun j => Weight.pure (update s j))

/-- Replenish the window and commit its oldest ticket, keeping the suffix hidden. -/
def windowStep (law : Weight (Job α)) (update : σ → Job α → σ)
    (s : σ × List (Job α)) : Weight (σ × List (Job α)) :=
  Weight.bind law fun j => Weight.pure (consume update s.1 (s.2 ++ [j]))

/-- The crucial local square: the retained suffix remains iid jointly with the committed state. -/
lemma window_square (law : Weight (Job α)) (w : Nat) (update : σ → Job α → σ) (s : σ) :
    Weight.bind (pending law w s) (windowStep law update) =
      Weight.bind (proposalStep law update s) (pending law w) := by
  simp only [pending, proposalStep, Weight.bind_assoc, Weight.pure_bind]
  change Weight.bind (draws law w) (fun js => Weight.bind law
    (fun j => Weight.pure (consume update s (js ++ [j])))) = _
  rw [draws_append_one law w (fun js => Weight.pure (consume update s js))]
  simp only [draws, Weight.bind_assoc, Weight.pure_bind, consume]

/-- A local judgment, suitable for both bounded and unbounded sequencing rules. -/
theorem window_step_quad (law : Weight (Job α)) (w : Nat) (update : σ → Job α → σ) :
    Generic.quad (Generic.lifted (pending law w)) (proposalStep law update)
      (windowStep law update) (Generic.lifted (pending law w)) :=
  Generic.quad_lifted (window_square law w update)

lemma pending_support (law : Weight (Job α)) (w : Nat) (s : σ)
    (t : σ × List (Job α)) (ht : t ∈ Weight.support (pending law w s)) : t.1 = s := by
  obtain ⟨js, _, hjs⟩ := (Weight.mem_support_bind_iff _ _ _).mp ht
  rw [Weight.support_pure, Set.mem_singleton_iff] at hjs
  exact congrArg Prod.fst hjs

/-- The local judgment is lifted by the full-loop rule; divergent mass is preserved too. -/
theorem window_loop_quad (law : Weight (Job α)) (w : Nat)
    (update : σ → Job α → σ) (guard : σ → Prop) :
    Generic.quad (Generic.lifted (pending law w))
      (loopSem guard (proposalStep law update))
      (loopSem (fun s => guard s.1) (windowStep law update))
      (Generic.lifted (pending law w)) := by
  apply quad_lifted_while
  · intro s t ht
    rw [pending_support law w s t ht]
  · exact window_step_quad law w update

lemma pending_probability (law : Weight (Job α)) (hlaw : Weight.IsProbability law)
    (w : Nat) (s : σ) : Weight.IsProbability (pending law w s) :=
  (draws_probability law hlaw w).bind (fun _ => Weight.isProbability_pure _)

lemma pending_observe (law : Weight (Job α)) (hlaw : Weight.IsProbability law)
    (w : Nat) (s : σ) : pushforward Prod.fst (pending law w s) = Weight.pure s := by
  simp only [pending, pushforward_bind, pushforward_pure]
  exact Weight.bind_const_of_isProbability _ (draws_probability law hlaw w) _

/-- Erase the initial prefetch and hidden suffix after the rule-derived loop. -/
theorem window_loop_observe (law : Weight (Job α)) (hlaw : Weight.IsProbability law)
    (w : Nat) (update : σ → Job α → σ) (guard : σ → Prop) (s : σ) :
    pushforward Prod.fst
      (Weight.bind (pending law w s)
        (loopSem (fun t => guard t.1) (windowStep law update))) =
      loopSem guard (proposalStep law update) s := by
  have h := window_loop_quad law w update guard (Weight.pure s) (pending law w s)
    (Generic.lifted_pure (pending law w) s)
  change Weight.bind (pending law w s) (loopSem (fun t => guard t.1) (windowStep law update)) =
    Weight.bind (Weight.bind (Weight.pure s) (loopSem guard (proposalStep law update)))
      (pending law w) at h
  rw [Weight.pure_bind] at h
  rw [h, pushforward_bind]
  simp only [pending_observe law hlaw, Weight.bind_pure]

end
end RelOL.Prob.ParallelSampling

/-!
## The whole-population proposal loop

A single least-fixed-point loop samples proposals until the accepted-population
quota is reached. Its counters and accumulated population are operational state.
The complete population law agrees with the independently specified sequence of
uncapped retries; no finite proposal or runtime bound is assumed.
-/
namespace RelOL.Prob.ParallelSampling

open scoped ENNReal
variable {α : Type}
noncomputable section

structure PopulationState (α : Type) where
  remaining : Nat
  values : List α
  proposals : Nat
  deriving DecidableEq

def populationUpdate (s : PopulationState α) (j : Job α) : PopulationState α :=
  { remaining := if j.accepted then s.remaining - 1 else s.remaining
    values := if j.accepted then s.values ++ [j.value] else s.values
    proposals := s.proposals + 1 }

def populationGuard (s : PopulationState α) : Prop := s.remaining ≠ 0

def proposalLoop (law : Weight (Job α)) : PopulationState α → Weight (PopulationState α) :=
  loopSem populationGuard (proposalStep law populationUpdate)

def valueUpdate (s : Nat × List α) (j : Job α) : Nat × List α :=
  if j.accepted then (s.1 - 1, s.2 ++ [j.value]) else s

def valueLoop (law : Weight (Job α)) : (Nat × List α) → Weight (Nat × List α) :=
  loopSem (fun s => s.1 ≠ 0) (proposalStep law valueUpdate)

@[simp] lemma valueLoop_zero (law : Weight (Job α)) (xs : List α) :
    valueLoop law (0, xs) = Weight.pure (0, xs) := loopSem_neg (by simp) _

lemma valueLoop_unfold (law : Weight (Job α)) (n : Nat) (xs : List α) :
    valueLoop law (n + 1, xs) = rejection law • valueLoop law (n + 1, xs) +
      Weight.bind (acceptedWeight law) (fun a => valueLoop law (n, xs ++ [a])) := by
  calc
    valueLoop law (n + 1, xs) =
        Weight.bind (proposalStep law valueUpdate (n + 1, xs)) (valueLoop law) :=
      loopSem_pos (g := fun s : Nat × List α => s.1 ≠ 0) (by simp) _
    _ = Weight.bind law (fun j => if j.accepted then valueLoop law (n, xs ++ [j.value])
        else valueLoop law (n + 1, xs)) := by
      simp only [proposalStep, Weight.bind_assoc, Weight.pure_bind]
      congr 1
      funext j
      cases hj : j.accepted <;> simp [valueUpdate, hj]
    _ = _ := proposal_split law (fun a => valueLoop law (n, xs ++ [a]))
      (valueLoop law (n + 1, xs))

lemma valueLoop_subprob (law : Weight (Job α)) (hlaw : Weight.IsProbability law)
    (s : Nat × List α) : Weight.IsSubprob (valueLoop law s) :=
  loopSem_isSubprob _ _ (fun _ =>
    (hlaw.bind (fun _ => Weight.isProbability_pure _)).isSubprob) s

/-- The full joint population law of a single proposal loop. -/
theorem valueLoop_eq_population (law : Weight (Job α)) (hlaw : Weight.IsProbability law)
    (ha : 0 < acceptance law) (n : Nat) (xs : List α) :
    valueLoop law (n, xs) =
      pushforward (fun ys => (0, xs ++ ys)) (population law n) := by
  induction n generalizing xs with
  | zero => simp [population]
  | succ n ih =>
      have hrec : valueLoop law (n + 1, xs) = Weight.bind (conditional law)
          (fun a => valueLoop law (n, xs ++ [a])) := by
        funext t
        have hx : valueLoop law (n + 1, xs) t ≠ ∞ :=
          ne_of_lt ((ENNReal.le_tsum t).trans_lt
            ((valueLoop_subprob law hlaw _).trans_lt ENNReal.one_lt_top))
        have h := solve_accept_retry law hlaw ha _ _ hx
          (congrFun (valueLoop_unfold law n xs) t)
        simpa only [conditional, Weight.smul_bind, Pi.smul_apply, smul_eq_mul] using h
      rw [hrec]
      simp only [ih, population, sample_eq_conditional law hlaw ha,
        pushforward, Weight.bind_assoc, Weight.pure_bind]
      congr 1
      funext a
      congr 1
      funext ys
      simp

def observePopulationState (s : PopulationState α) : Nat × List α :=
  (s.remaining, s.values)

/-- Erasing the proposal counter commutes with each local draw. -/
lemma population_projection_square (law : Weight (Job α)) (s : PopulationState α) :
    pushforward observePopulationState (proposalStep law populationUpdate s) =
      proposalStep law valueUpdate (observePopulationState s) := by
  simp only [proposalStep, pushforward_bind, pushforward_pure]
  congr 1
  funext j
  cases hj : j.accepted <;> simp [observePopulationState, populationUpdate, valueUpdate, hj]

theorem proposalLoop_observe (law : Weight (Job α)) (s : PopulationState α) :
    pushforward observePopulationState (proposalLoop law s) =
      valueLoop law (observePopulationState s) := by
  have h := bind_loopSem_reconstruction
    (fun s => Weight.pure (observePopulationState s)) populationGuard (fun s => s.1 ≠ 0)
    (proposalStep law populationUpdate) (proposalStep law valueUpdate)
    (fun a b hb => by
      rw [Weight.support_pure, Set.mem_singleton_iff] at hb
      subst b
      rfl)
    (fun a _ => by
      rw [Weight.pure_bind]
      exact (population_projection_square law a).symm) s
  simpa only [Weight.pure_bind, pushforward, proposalLoop, valueLoop] using h.symm

/-- The real counter-bearing loop terminates almost surely and returns the complete iid law. -/
theorem proposalLoop_population (law : Weight (Job α)) (hlaw : Weight.IsProbability law)
    (ha : 0 < acceptance law) (s : PopulationState α) :
    pushforward observePopulationState (proposalLoop law s) =
      pushforward (fun ys => (0, s.values ++ ys)) (population law s.remaining) := by
  rw [proposalLoop_observe]
  exact valueLoop_eq_population law hlaw ha _ _

theorem proposalLoop_probability (law : Weight (Job α)) (hlaw : Weight.IsProbability law)
    (ha : 0 < acceptance law) (s : PopulationState α) :
    Weight.IsProbability (proposalLoop law s) := by
  have h := congrArg Weight.mass (proposalLoop_population law hlaw ha s)
  simp only [mass_pushforward] at h
  exact h.trans (population_probability law hlaw ha s.remaining)

/-- The sliding-window collector is also a real unbounded loop on its pending state. -/
def windowPopulation (law : Weight (Job α)) (w : Nat) (n : Nat) :
    Weight (PopulationState α × List (Job α)) :=
  Weight.bind (pending law w ⟨n, [], 0⟩)
    (loopSem (fun s => populationGuard s.1) (windowStep law populationUpdate))

theorem windowPopulation_reference (law : Weight (Job α)) (hlaw : Weight.IsProbability law)
    (w n : Nat) :
    pushforward Prod.fst (windowPopulation law w n) = proposalLoop law ⟨n, [], 0⟩ :=
  window_loop_observe law hlaw w populationUpdate populationGuard _

theorem windowPopulation_probability (law : Weight (Job α)) (hlaw : Weight.IsProbability law)
    (ha : 0 < acceptance law) (w n : Nat) : Weight.IsProbability (windowPopulation law w n) := by
  have h := congrArg Weight.mass (windowPopulation_reference law hlaw w n)
  rw [mass_pushforward] at h
  exact h.trans (proposalLoop_probability law hlaw ha _)

/-- The whole accepted-population law, with positive acceptance supplying mass one. -/
theorem windowPopulation_values (law : Weight (Job α)) (hlaw : Weight.IsProbability law)
    (ha : 0 < acceptance law) (w n : Nat) :
    pushforward (fun s => s.1.values) (windowPopulation law w n) =
      iid (conditional law) n := by
  calc
    _ = pushforward (fun s : PopulationState α => s.values)
        (pushforward Prod.fst (windowPopulation law w n)) := by
      simp only [pushforward, Weight.bind_assoc, Weight.pure_bind]
    _ = pushforward (fun s : PopulationState α => s.values)
        (proposalLoop law ⟨n, [], 0⟩) := by rw [windowPopulation_reference law hlaw]
    _ = pushforward Prod.snd
        (pushforward observePopulationState (proposalLoop law ⟨n, [], 0⟩)) := by
      simp only [pushforward, Weight.bind_assoc, Weight.pure_bind, observePopulationState]
    _ = population law n := by
      rw [proposalLoop_population law hlaw ha]
      simp only [pushforward, Weight.bind_assoc, Weight.pure_bind, List.nil_append,
        Weight.bind_pure]
    _ = iid (conditional law) n := population_eq_iid law hlaw ha n

end
end RelOL.Prob.ParallelSampling

/-!
## Exact proposal accounting for the sliding window

The reference's flat proposal loop agrees with the counted sequence of retries.
The window launches one new job at each commit and retains exactly `W - 1`
pending jobs. Thus work is coupled to the same stopping-time counter, rather
than estimated from a separate surrogate law.
-/
namespace RelOL.Prob.ParallelSampling

open scoped ENNReal
variable {α σ : Type}
noncomputable section

private def countedSpecification (law : Weight (Job α)) (s : PopulationState α) :
    Weight (PopulationState α) :=
  Weight.bind (countedPopulation law s.remaining) fun p =>
    Weight.pure ⟨0, s.values ++ p.2, s.proposals + p.1⟩

private lemma bind_waiting_split (law : Weight (Job α)) {β : Type}
    (f : Nat × α → Weight β) :
    Weight.bind (waiting law) f =
      Weight.bind (acceptedWeight law) (fun a => f (0, a)) +
      rejection law • Weight.bind (waiting law) (fun p => f (p.1 + 1, p.2)) := by
  conv_lhs => rw [waiting_recursion]
  rw [Weight.add_bind, Weight.smul_bind, bind_pushforward, Weight.bind_assoc]
  simp only [Weight.pure_bind]

private lemma countedSpecification_zero (law : Weight (Job α)) (xs : List α) (c : Nat) :
    countedSpecification law ⟨0, xs, c⟩ = Weight.pure ⟨0, xs, c⟩ := by
  simp [countedSpecification, countedPopulation]

private lemma countedSpecification_succ (law : Weight (Job α))
    (n c : Nat) (xs : List α) :
    countedSpecification law ⟨n + 1, xs, c⟩ =
      rejection law • countedSpecification law ⟨n + 1, xs, c + 1⟩ +
      Weight.bind (acceptedWeight law) (fun a =>
        countedSpecification law ⟨n, xs ++ [a], c + 1⟩) := by
  unfold countedSpecification
  simp only [countedPopulation, Weight.bind_assoc, Weight.pure_bind]
  rw [bind_waiting_split]
  rw [add_comm]
  congr 1
  · congr 1
    congr 1
    funext p
    congr 1
    funext rest
    simp [Nat.add_left_comm, Nat.add_comm]
  · congr 1
    funext a
    congr 1
    funext rest
    simp [Nat.add_assoc]

private lemma countedSpecification_fixed (law : Weight (Job α)) :
    loopHom populationGuard (proposalStep law populationUpdate)
      (countedSpecification law) ≤ countedSpecification law := by
  intro s
  rcases s with ⟨n, xs, c⟩
  cases n with
  | zero => simp [loopHom_apply, populationGuard, countedSpecification_zero]
  | succ n =>
      rw [loopHom_apply, if_pos (by simp [populationGuard])]
      simp only [proposalStep, Weight.outcome_bind, Weight.bind_assoc, Weight.pure_bind]
      have h : (fun j : Job α => countedSpecification law
          (populationUpdate ⟨n + 1, xs, c⟩ j)) =
          (fun j => if j.accepted then countedSpecification law ⟨n, xs ++ [j.value], c + 1⟩
            else countedSpecification law ⟨n + 1, xs, c + 1⟩) := by
        funext j
        cases hj : j.accepted <;> simp [populationUpdate, hj]
      rw [h, proposal_split law
        (fun a => countedSpecification law ⟨n, xs ++ [a], c + 1⟩)
        (countedSpecification law ⟨n + 1, xs, c + 1⟩),
        ← countedSpecification_succ]

private lemma probability_eq_of_le {β : Type} {μ ν : Weight β}
    (hμ : Weight.IsProbability μ) (hν : Weight.IsProbability ν) (hle : μ ≤ ν) : μ = ν := by
  funext b
  apply le_antisymm (hle b)
  by_contra h
  have hstrict : μ b < ν b := lt_of_not_ge h
  have hfinite : (∑' b, μ b) ≠ ∞ := by
    change Weight.mass μ ≠ ∞
    rw [hμ]
    exact ENNReal.one_ne_top
  have ht := ENNReal.tsum_lt_tsum hfinite hle hstrict
  change Weight.mass μ < Weight.mass ν at ht
  rw [hμ, hν] at ht
  exact (lt_irrefl _ ht)

/-- Exact joint population and stopping-time law for the single operational loop. -/
theorem proposalLoop_counted (law : Weight (Job α)) (hlaw : Weight.IsProbability law)
    (ha : 0 < acceptance law) (s : PopulationState α) :
    proposalLoop law s = Weight.bind (countedPopulation law s.remaining) fun p =>
      Weight.pure (⟨0, s.values ++ p.2, s.proposals + p.1⟩ : PopulationState α) := by
  apply probability_eq_of_le (proposalLoop_probability law hlaw ha s)
    ((countedPopulation_probability law hlaw ha s.remaining).bind
      (fun _ => Weight.isProbability_pure _))
  exact loopSem_le _ _ (countedSpecification law) (countedSpecification_fixed law) s

/-- Actual flat-loop proposal work has expectation initialCount + n/a. -/
theorem proposalLoop_expected_proposals (law : Weight (Job α))
    (hlaw : Weight.IsProbability law) (ha : 0 < acceptance law) (s : PopulationState α) :
    Weight.expectation (proposalLoop law s) (fun t => t.proposals) =
      s.proposals + s.remaining / acceptance law := by
  rw [proposalLoop_counted law hlaw ha, Weight.expectation_bind]
  simp only [Weight.expectation_pure, Nat.cast_add]
  rw [Weight.expectation_add_cost, Weight.expectation_const,
    show Weight.mass (countedPopulation law s.remaining) = 1 from
      countedPopulation_probability law hlaw ha s.remaining,
    one_mul, countedPopulation_expected_proposals law hlaw ha]

private lemma consume_length (update : σ → Job α → σ) (s : σ)
    (js : List (Job α)) (j : Job α) : (consume update s (js ++ [j])).2.length = js.length := by
  cases js <;> simp [consume]

/-- Every committed step preserves the fixed number of pending tickets. -/
lemma windowStep_length (law : Weight (Job α)) (update : σ → Job α → σ)
    (s t : σ × List (Job α)) (ht : t ∈ Weight.support (windowStep law update s)) :
    t.2.length = s.2.length := by
  obtain ⟨j, _, hj⟩ := (Weight.mem_support_bind_iff _ _ _).mp ht
  rw [Weight.support_pure, Set.mem_singleton_iff] at hj
  subst t
  exact consume_length _ _ _ _

/-- At termination the W−1 pending jobs are the entire canceled suffix. -/
theorem windowPopulation_discarded (law : Weight (Job α)) (w n : Nat)
    (t : PopulationState α × List (Job α))
    (ht : t ∈ Weight.support (windowPopulation law w n)) : t.2.length = w := by
  obtain ⟨s, hs, hst⟩ := (Weight.mem_support_bind_iff _ _ _).mp ht
  obtain ⟨js, hjs, hs⟩ := (Weight.mem_support_bind_iff _ _ _).mp hs
  rw [Weight.support_pure, Set.mem_singleton_iff] at hs
  subst s
  apply (loopSem_support_invariant _ _ (fun t => t.2.length = w) ?_
    _ (draws_support_length law w js hjs) t hst).1
  intro s hs _ t ht
  exact (windowStep_length law populationUpdate s t ht).trans hs

/-- Initial prefetch plus one launch per committed proposal. -/
def windowStarted (w : Nat) (s : PopulationState α × List (Job α)) : Nat :=
  w + s.1.proposals

/-- The stopping-time law and the speculation bound hold under the same reconstruction. -/
theorem windowPopulation_expected_started (law : Weight (Job α))
    (hlaw : Weight.IsProbability law) (ha : 0 < acceptance law) (w n : Nat) :
    Weight.expectation (windowPopulation law w n) (fun t => windowStarted w t) =
      n / acceptance law + w := by
  have hc := congrArg (fun μ => Weight.expectation μ (fun s : PopulationState α =>
    (w : ℝ≥0∞) + s.proposals)) (windowPopulation_reference law hlaw w n)
  simp only [pushforward, Weight.expectation_bind, Weight.expectation_pure] at hc
  simp only [windowStarted, Nat.cast_add]
  rw [hc, Weight.expectation_add_cost, Weight.expectation_const,
    show Weight.mass (proposalLoop law (⟨n, [], 0⟩ : PopulationState α)) = 1 from
      proposalLoop_probability law hlaw ha _, one_mul,
    proposalLoop_expected_proposals law hlaw ha]
  simp [add_comm]

end
end RelOL.Prob.ParallelSampling

/-!
## The uncapped event loop as an increasing limit of finite executions

Successful capped laws are not monotone when work counters are observable:
changing the cap may change the number of speculative launches. We retain only
successful runs that leave at least one proposal unused (`started < cap`). The
cap cannot influence these executions. Their complete result-and-work laws form
an increasing sequence whose supremum is the actual uncapped event loop.
-/

namespace RelOL.Prob.ParallelSampling

variable {α : Type}
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Successful outcomes that did not reach the proposal cap. -/
def interiorSuccess (cap : Nat) (r : PoolResult α) : Weight (PoolResult α) :=
  match r.answer with
  | .success _ => if r.started < cap then Weight.pure r else 0
  | .exhausted _ => 0

def interiorCollector (law : Weight (Job α)) (workers window quota cap : Nat) :
    Weight (PoolResult α) :=
  Weight.bind (freshCollector law workers window quota cap) (interiorSuccess cap)

private def observeInterior (cap : Nat) (s : EventState α) : Weight (PoolResult α) :=
  if s.quota = 0 ∧ s.started < cap then Weight.pure s.observe else 0

private theorem interior_observe (cap : Nat) (s : EventState α) :
    interiorSuccess cap s.observe = observeInterior cap s := by
  by_cases hq : s.quota = 0 <;>
    simp [interiorSuccess, EventState.observe, observeInterior, hq]

private def withBudget (cap : Nat) (s : EventState α) : EventState α :=
  { s with budget := cap - s.started }

private theorem withBudget_launch (cap : Nat) (s : EventState α) (j : Job α) :
    (withBudget cap s).launch j = withBudget cap (s.launch j) := by
  simp only [withBudget, EventState.launch, Nat.sub_sub]

private theorem withBudget_tick (cap : Nat) (s : EventState α) :
    (withBudget cap s).tick = withBudget cap s.tick := rfl

private theorem withBudget_commit (cap : Nat) (s : EventState α) :
    (withBudget cap s).commit = withBudget cap s.commit := by
  cases hs : s.slots <;> simp [withBudget, EventState.commit, hs]

private theorem withBudget_action (workers window cap : Nat) (s : EventState α)
    (hc : s.started < cap) :
    eventAction workers window true (withBudget cap s) =
      eventAction workers window false s := by
  have hb : 0 < cap - s.started := Nat.sub_pos_of_lt hc
  simp only [eventAction, withBudget, hb, true_or, or_true]

private theorem eventAction_unlimited_stop_iff (workers window : Nat)
    (hw : 0 < workers) (hwindow : 0 < window) (s : EventState α) :
    eventAction workers window false s = .stop ↔ s.quota = 0 := by
  unfold eventAction
  by_cases hq : s.quota = 0
  · simp [hq]
  · simp only [hq, ↓reduceIte]
    cases hs : s.slots with
    | nil => simp [hw, hwindow]
    | cons head tail =>
        by_cases hr : head.remaining = 0 <;> simp [hr]
        split <;> simp

private theorem eventStep_started (law : Weight (Job α)) (workers window : Nat)
    (limited : Bool) (s t : EventState α)
    (ht : t ∈ Weight.support (eventStep law workers window limited s)) :
    s.started ≤ t.started := by
  cases ha : eventAction workers window limited s with
  | stop =>
      simp only [eventStep, ha, Weight.support_pure, Set.mem_singleton_iff] at ht
      subst t
      exact le_rfl
  | launch =>
      simp only [eventStep, ha, pushforward] at ht
      obtain ⟨j, _, hj⟩ := (Weight.mem_support_bind_iff _ _ _).mp ht
      simp only [Weight.support_pure, Set.mem_singleton_iff] at hj
      subst t
      exact Nat.le_succ _
  | tick =>
      simp only [eventStep, ha, Weight.support_pure, Set.mem_singleton_iff] at ht
      subst t
      exact le_rfl
  | commit =>
      simp only [eventStep, ha, Weight.support_pure, Set.mem_singleton_iff] at ht
      subst t
      cases hs : s.slots <;> simp [EventState.commit, hs]

private theorem interior_after_cap (law : Weight (Job α)) (workers window : Nat)
    (limited : Bool) (cap fuel : Nat) (s : EventState α) (hc : cap ≤ s.started) :
    Weight.bind (loopIter (eventActive workers window limited)
      (eventStep law workers window limited) fuel s) (observeInterior cap) = 0 := by
  rw [← Weight.bind_zero (loopIter (eventActive workers window limited)
    (eventStep law workers window limited) fuel s)]
  apply Weight.bind_congr_on_support
  intro t ht
  have h := (loopIter_support_invariant (eventActive workers window limited)
    (eventStep law workers window limited) (fun t => cap ≤ t.started)
    (fun a ha _ b hb => ha.trans (eventStep_started law workers window limited a b hb))
    fuel s hc t ht).1
  simp [observeInterior, Nat.not_lt.mpr h]

private theorem interior_loopIter (law : Weight (Job α)) (workers window cap fuel : Nat)
    (s : EventState α) :
    Weight.bind (loopIter (eventActive workers window true)
      (eventStep law workers window true) fuel (withBudget cap s)) (observeInterior cap) =
    Weight.bind (loopIter (eventActive workers window false)
      (eventStep law workers window false) fuel s) (observeInterior cap) := by
  induction fuel generalizing s with
  | zero => simp
  | succ fuel ih =>
      by_cases hc : s.started < cap
      · have hb := withBudget_action workers window cap s hc
        cases ha : eventAction workers window false s with
        | stop =>
            simp only [loopIter, Weight.outcome_pure, eventActive, hb, ha, ne_eq,
              not_true_eq_false, ↓reduceIte, Weight.pure_bind]
            rfl
        | launch =>
            simp only [loopIter, Weight.outcome_bind, eventActive, hb, ha, ne_eq,
              reduceCtorEq, not_false_eq_true, ↓reduceIte, eventStep, Weight.bind_assoc,
              bind_pushforward]
            apply congrArg (Weight.bind law)
            funext j
            rw [withBudget_launch]
            exact ih _
        | commit =>
            simp only [loopIter, Weight.outcome_bind, eventActive, hb, ha, ne_eq,
              reduceCtorEq, not_false_eq_true, ↓reduceIte, eventStep, Weight.pure_bind]
            rw [withBudget_commit]
            exact ih _
        | tick =>
            simp only [loopIter, Weight.outcome_bind, eventActive, hb, ha, ne_eq,
              reduceCtorEq, not_false_eq_true, ↓reduceIte, eventStep, Weight.pure_bind]
            rw [withBudget_tick]
            exact ih _
      · rw [interior_after_cap law workers window true cap (fuel + 1)
          (withBudget cap s) (Nat.le_of_not_gt hc),
          interior_after_cap law workers window false cap (fuel + 1) s
            (Nat.le_of_not_gt hc)]

private theorem interior_loopSem (law : Weight (Job α)) (workers window cap : Nat)
    (s : EventState α) :
    Weight.bind (eventRun law workers window true (withBudget cap s)) (observeInterior cap) =
    Weight.bind (eventRun law workers window false s) (observeInterior cap) := by
  simp only [eventRun, loopSem]
  rw [Weight.bind_iSup_left _ (fun i j hij => loopIter_monotone _ _ hij _),
    Weight.bind_iSup_left _ (fun i j hij => loopIter_monotone _ _ hij _)]
  simp only [interior_loopIter]

/-- Every retained capped execution is exactly an execution of the actual uncapped
loop, including the work and elapsed-time fields. -/
theorem interiorCollector_eq_filtered_uncapped (law : Weight (Job α))
    (workers window quota cap : Nat) :
    interiorCollector law workers window quota cap =
      Weight.bind (uncappedCollector law workers window quota) (interiorSuccess cap) := by
  simp only [interiorCollector, freshCollector, uncappedCollector, bind_pushforward,
    interior_observe]
  have hi : (EventState.initial quota cap : EventState α) =
      withBudget cap (EventState.initial quota 0) := by simp [EventState.initial, withBudget]
  rw [hi, interior_loopSem]

theorem interiorSuccess_monotone : Monotone (interiorSuccess (α := α)) := by
  intro m n hmn r
  cases hr : r.answer with
  | exhausted xs => simp [interiorSuccess, hr]
  | success xs =>
      by_cases hm : r.started < m
      · simp [interiorSuccess, hr, hm, hm.trans_le hmn]
      · simp only [interiorSuccess, hr, if_neg hm]
        exact bot_le

theorem interiorSuccess_le_pure (cap : Nat) (r : PoolResult α) :
    interiorSuccess cap r ≤ Weight.pure r := by
  cases hr : r.answer with
  | exhausted xs => simp only [interiorSuccess, hr]; exact bot_le
  | success xs =>
      simp only [interiorSuccess, hr]
      split
      · exact le_rfl
      · exact bot_le

theorem interiorCollector_le_freshCollector (law : Weight (Job α))
    (workers window quota cap : Nat) :
    interiorCollector law workers window quota cap ≤
      freshCollector law workers window quota cap := by
  have h := Weight.bind_mono_right (freshCollector law workers window quota cap)
    (interiorSuccess_le_pure cap)
  simpa only [interiorCollector, Weight.bind_pure] using h

theorem interiorCollector_le_uncapped (law : Weight (Job α))
    (workers window quota cap : Nat) :
    interiorCollector law workers window quota cap ≤
      uncappedCollector law workers window quota := by
  rw [interiorCollector_eq_filtered_uncapped]
  have h := Weight.bind_mono_right (uncappedCollector law workers window quota)
    (interiorSuccess_le_pure cap)
  simpa only [Weight.bind_pure] using h

theorem interiorCollector_monotone (law : Weight (Job α)) (workers window quota : Nat) :
    Monotone (interiorCollector law workers window quota) := by
  intro m n hmn
  simp only [interiorCollector_eq_filtered_uncapped]
  exact Weight.bind_mono_right _ (interiorSuccess_monotone hmn)

private theorem success_observe_of_exit (workers window : Nat) (hw : 0 < workers)
    (hwindow : 0 < window) (s : EventState α)
    (hs : ¬ eventActive workers window false s) : s.quota = 0 := by
  apply (eventAction_unlimited_stop_iff workers window hw hwindow s).1
  simpa only [eventActive, not_not] using hs

private theorem interiorSuccess_iSup (r : PoolResult α)
    (hr : ∃ xs, r.answer = .success xs) :
    (⨆ cap, interiorSuccess cap r) = Weight.pure r := by
  obtain ⟨xs, hr⟩ := hr
  apply le_antisymm
  · apply iSup_le
    intro cap
    simp only [interiorSuccess, hr]
    split
    · exact le_rfl
    · exact bot_le
  · apply le_iSup_of_le (r.started + 1)
    simp [interiorSuccess, hr]

/-- No acceptance or normalization hypothesis is needed for the limit identity.
Positive capacity and window ensure every uncapped exit is a success. -/
theorem uncappedCollector_eq_iSup_interior (law : Weight (Job α))
    (workers window quota : Nat) (hw : 0 < workers) (hwindow : 0 < window) :
    uncappedCollector law workers window quota =
      ⨆ cap, interiorCollector law workers window quota cap := by
  simp only [interiorCollector_eq_filtered_uncapped]
  rw [← Weight.bind_iSup_right _ _ interiorSuccess_monotone]
  conv_lhs => rw [← Weight.bind_pure (uncappedCollector law workers window quota)]
  apply Weight.bind_congr_on_support
  intro r hr
  have hstate : ∃ s ∈ Weight.support
      (eventRun law workers window false (EventState.initial quota 0)), s.observe = r := by
    obtain ⟨s, hs, ho⟩ := (Weight.mem_support_bind_iff _ _ _).mp hr
    simp only [Weight.support_pure, Set.mem_singleton_iff] at ho
    exact ⟨s, hs, ho.symm⟩
  obtain ⟨s, hs, rfl⟩ := hstate
  have hexit := (loopSem_support_invariant (eventActive workers window false)
    (eventStep law workers window false) (fun _ => True)
    (fun _ _ _ _ _ => trivial) _ trivial s hs).2
  have hq := success_observe_of_exit workers window hw hwindow s hexit
  simpa only [iSup_apply] using
    (interiorSuccess_iSup s.observe ⟨s.values, by simp [EventState.observe, hq]⟩).symm

end
end RelOL.Prob.ParallelSampling

/-!
## Population correctness and termination of the actual uncapped collector

A successful prefix of length `m` stays successful after appending fresh jobs.
The window bound ensures its run at cap `m + window` is strictly inside that cap.
This supplies the missing lower bound between reference success approximations
and the increasing interior approximations of the actual event loop.
-/

namespace RelOL.Prob.ParallelSampling
variable {α : Type}
noncomputable section

def PoolResult.population (r : PoolResult α) : List α := r.answer.population

private theorem used_le_length (quota : Nat) (jobs : List (Job α)) :
    used quota jobs ≤ jobs.length := by
  induction jobs generalizing quota with
  | nil => cases quota <;> simp [used]
  | cons j jobs ih =>
      cases quota with
      | zero => simp [used]
      | succ n =>
          cases hj : j.accepted <;> simp only [used, hj, Bool.false_eq_true,
            ↓reduceIte, List.length_cons]
          · have := ih (n + 1); omega
          · have := ih n; omega

private theorem successful_prefix_stable (quota : Nat) (xs ys : List (Job α))
    (hs : (select quota xs).succeeded) :
    select quota (xs ++ ys) = select quota xs ∧
      used quota (xs ++ ys) = used quota xs := by
  induction xs generalizing quota with
  | nil =>
      cases quota with
      | zero => simp [select, used]
      | succ n => simp [select, Result.succeeded] at hs
  | cons j xs ih =>
      cases quota with
      | zero => simp [select, used]
      | succ n =>
          cases hj : j.accepted with
          | false =>
              simpa [select, used, hj] using ih (n + 1) (by simpa [select, hj] using hs)
          | true =>
              have htail : (select n xs).succeeded := by
                cases hsel : select n xs <;>
                  simp_all [select, Result.prepend, Result.succeeded]
              obtain ⟨hsel, hused⟩ := ih n htail
              simp [select, used, hj, hsel, hused]

private theorem draws_append (law : Weight (Job α)) (m n : Nat) :
    draws law (m + n) = Weight.bind (draws law m) fun xs =>
      pushforward (fun ys => xs ++ ys) (draws law n) := by
  induction m with
  | zero => simp [draws, pushforward, Weight.bind_pure]
  | succ m ih =>
      rw [Nat.succ_add, draws, ih]
      simp only [draws, pushforward, Weight.bind_assoc, Weight.pure_bind, List.cons_append]

private theorem bind_mono_support {σ τ : Type} (μ : Weight σ)
    {k l : σ → Weight τ} (h : ∀ s ∈ Weight.support μ, k s ≤ l s) :
    Weight.bind μ k ≤ Weight.bind μ l := by
  intro t
  apply ENNReal.tsum_le_tsum
  intro s
  by_cases hs : μ s = 0
  · simp [hs]
  · exact mul_le_mul' le_rfl (h s hs t)

private theorem prefix_below_interior (workers window quota m : Nat)
    (hw : 0 < workers) (hwindow : 0 < window) (xs ys : List (Job α))
    (hlen : xs.length = m) :
    successValues (select quota xs) ≤
      pushforward PoolResult.population
        (interiorSuccess (m + window) (pool workers window quota (xs ++ ys))) := by
  cases hs : select quota xs with
  | exhausted zs => simp only [successValues]; exact bot_le
  | success zs =>
      have hp := successful_prefix_stable quota xs ys (by simp [hs, Result.succeeded])
      have hu := used_le_length quota xs
      have hstarted := pool_started_le workers window quota hw hwindow (xs ++ ys)
      have hb : (pool workers window quota (xs ++ ys)).started < m + window := by
        rw [hp.2] at hstarted
        omega
      have ha : (pool workers window quota (xs ++ ys)).answer = .success zs :=
        (pool_answer workers window quota hw hwindow _).trans (hp.1.trans hs)
      simp [successValues, interiorSuccess, ha, hb, PoolResult.population,
        Result.population]

/-- Every reference success observed within `m` proposals occurs among the
strictly interior collector executions at cap `m + window`. -/
theorem successful_le_interiorPopulation (law : Weight (Job α))
    (hlaw : Weight.IsProbability law) (workers window quota m : Nat)
    (hw : 0 < workers) (hwindow : 0 < window) :
    successful law m quota ≤ pushforward PoolResult.population
      (interiorCollector law workers window quota (m + window)) := by
  rw [successful_eq_capped, capped_eq_prefix law hlaw, bind_pushforward,
    interiorCollector, freshCollector_eq_scheduledPrefix law hlaw workers window quota
      (m + window) hw hwindow]
  simp only [scheduledPrefix, bind_pushforward, pushforward_bind]
  rw [draws_append, Weight.bind_assoc]
  simp only [bind_pushforward]
  apply bind_mono_support
  intro xs hxs
  have hlen := draws_support_length law m xs hxs
  rw [← Weight.bind_const_of_isProbability (draws law window)
    (draws_probability law hlaw window) (successValues (select quota xs))]
  apply Weight.bind_mono_right
  intro ys
  exact prefix_below_interior workers window quota m hw hwindow xs ys hlen

private theorem interior_population_le_success (cap : Nat) (r : PoolResult α) :
    pushforward PoolResult.population (interiorSuccess cap r) ≤ successValues r.answer := by
  cases ha : r.answer with
  | exhausted xs => simp [interiorSuccess, ha, successValues]
  | success xs =>
      by_cases hc : r.started < cap
      · simp [interiorSuccess, ha, hc, successValues, PoolResult.population, Result.population]
      · simp only [interiorSuccess, ha, if_neg hc, pushforward_zero]; exact bot_le

theorem interiorPopulation_le_successful (law : Weight (Job α))
    (hlaw : Weight.IsProbability law) (workers window quota cap : Nat)
    (hw : 0 < workers) (hwindow : 0 < window) :
    pushforward PoolResult.population (interiorCollector law workers window quota cap) ≤
      successful law cap quota := by
  rw [successful_eq_capped, ← freshCollector_answer law hlaw workers window quota cap hw hwindow,
    bind_pushforward, interiorCollector, pushforward_bind]
  exact Weight.bind_mono_right _ (interior_population_le_success cap)

/-- Complete joint population law of the real uncapped worker-pool loop. This
identity includes subprobability when the acceptance probability is zero. -/
theorem uncappedCollector_population_limit (law : Weight (Job α))
    (hlaw : Weight.IsProbability law) (workers window quota : Nat)
    (hw : 0 < workers) (hwindow : 0 < window) :
    pushforward PoolResult.population (uncappedCollector law workers window quota) =
      successfulLimit law quota := by
  apply le_antisymm
  · rw [uncappedCollector_eq_iSup_interior law workers window quota hw hwindow,
      pushforward_iSup _ _ (interiorCollector_monotone law workers window quota)]
    apply iSup_le
    intro cap
    exact (interiorPopulation_le_successful law hlaw workers window quota cap hw hwindow).trans
      (le_iSup (fun m => successful law m quota) cap)
  · apply iSup_le
    intro m
    exact (successful_le_interiorPopulation law hlaw workers window quota m hw hwindow).trans
      (Weight.bind_mono_left (interiorCollector_le_uncapped law workers window quota (m + window))
        (fun r => Weight.pure r.population))

/-- Positive acceptance gives the same iid accepted conditional population as
sequential rejection sampling, with arbitrary value-dependent finite runtimes. -/
theorem uncappedCollector_population (law : Weight (Job α))
    (hlaw : Weight.IsProbability law) (ha : 0 < acceptance law)
    (workers window quota : Nat) (hw : 0 < workers) (hwindow : 0 < window) :
    pushforward PoolResult.population (uncappedCollector law workers window quota) =
      population law quota := by
  rw [uncappedCollector_population_limit law hlaw workers window quota hw hwindow,
    successfulLimit_eq_population law hlaw ha]

private theorem interiorCollector_success (law : Weight (Job α))
    (workers window quota cap : Nat) (r : PoolResult α)
    (hr : r ∈ Weight.support (interiorCollector law workers window quota cap)) :
    r.answer.succeeded := by
  obtain ⟨p, _, hp⟩ := (Weight.mem_support_bind_iff _ _ _).mp hr
  cases ha : p.answer with
  | exhausted xs => simp [interiorSuccess, ha] at hp
  | success xs =>
      by_cases hc : p.started < cap
      · simp only [interiorSuccess, ha, if_pos hc, Weight.support_pure,
          Set.mem_singleton_iff] at hp
        subst r
        simp [ha, Result.succeeded]
      · simp [interiorSuccess, ha, hc] at hp

/-- Every terminating uncapped output is successful, even if total termination
mass is below one. Exhaustion is specific to the finite-cap interface. -/
theorem uncappedCollector_success (law : Weight (Job α)) (workers window quota : Nat)
    (hw : 0 < workers) (hwindow : 0 < window) (r : PoolResult α)
    (hr : r ∈ Weight.support (uncappedCollector law workers window quota)) :
    r.answer.succeeded := by
  have hp : 0 < (⨆ cap, interiorCollector law workers window quota cap) r := by
    rw [← uncappedCollector_eq_iSup_interior law workers window quota hw hwindow]
    exact pos_iff_ne_zero.mpr hr
  simp only [iSup_apply] at hp
  obtain ⟨cap, hcap⟩ := lt_iSup_iff.mp hp
  exact interiorCollector_success law workers window quota cap r hcap.ne'

/-- The success tag and entire ordered population agree with the reference. -/
theorem uncappedCollector_answer (law : Weight (Job α))
    (hlaw : Weight.IsProbability law) (ha : 0 < acceptance law)
    (workers window quota : Nat) (hw : 0 < workers) (hwindow : 0 < window) :
    pushforward PoolResult.answer (uncappedCollector law workers window quota) =
      pushforward Result.success (population law quota) := by
  have htag : pushforward PoolResult.answer (uncappedCollector law workers window quota) =
      pushforward (fun r => Result.success r.population)
        (uncappedCollector law workers window quota) := by
    apply Weight.bind_congr_on_support
    intro r hr
    have hs := uncappedCollector_success law workers window quota hw hwindow r hr
    cases he : r.answer with
    | exhausted xs => simp [he, Result.succeeded] at hs
    | success xs => simp [he, PoolResult.population, Result.population]
  rw [htag]
  have h := congrArg (pushforward Result.success)
    (uncappedCollector_population law hlaw ha workers window quota hw hwindow)
  simpa only [pushforward, Weight.bind_assoc, Weight.pure_bind] using h

private theorem population_support_length (law : Weight (Job α)) (quota : Nat)
    (xs : List α) (hx : xs ∈ Weight.support (population law quota)) : xs.length = quota := by
  induction quota generalizing xs with
  | zero =>
      simp only [population, Weight.support_pure, Set.mem_singleton_iff] at hx
      subst xs
      rfl
  | succ n ih =>
      obtain ⟨a, _, ha⟩ := (Weight.mem_support_bind_iff _ _ _).mp hx
      obtain ⟨ys, hy, hys⟩ := (Weight.mem_support_bind_iff _ _ _).mp ha
      simp only [Weight.support_pure, Set.mem_singleton_iff] at hys
      subst xs
      simp only [List.length_cons, ih ys hy]

theorem uncappedCollector_population_length (law : Weight (Job α))
    (hlaw : Weight.IsProbability law) (ha : 0 < acceptance law)
    (workers window quota : Nat) (hw : 0 < workers) (hwindow : 0 < window)
    (r : PoolResult α) (hr : r ∈ Weight.support (uncappedCollector law workers window quota)) :
    r.population.length = quota := by
  have hp : r.population ∈ Weight.support
      (pushforward PoolResult.population (uncappedCollector law workers window quota)) := by
    apply (Weight.mem_support_bind_iff _ _ _).mpr
    exact ⟨r, hr, by simp only [Weight.support_pure, Set.mem_singleton_iff]⟩
  rw [uncappedCollector_population law hlaw ha workers window quota hw hwindow] at hp
  exact population_support_length law quota _ hp

/-- An empty requested population terminates immediately, without any assumption
on acceptance, worker capacity, or the job law. -/
theorem uncappedCollector_zero (law : Weight (Job α)) (workers window : Nat) :
    uncappedCollector law workers window 0 =
      Weight.pure ⟨.success [], 0, 0, 0, 0⟩ := by
  have hstop : ¬eventActive workers window false (EventState.initial (α := α) 0 0) := by
    simp [eventActive, eventAction, EventState.initial]
  simp only [uncappedCollector, eventRun, loopSem_neg hstop, pushforward_pure]
  rfl

/-- The actual loop terminates almost surely; this is not a fuel assumption. -/
theorem uncappedCollector_probability (law : Weight (Job α))
    (hlaw : Weight.IsProbability law) (ha : 0 < acceptance law)
    (workers window quota : Nat) (hw : 0 < workers) (hwindow : 0 < window) :
    Weight.IsProbability (uncappedCollector law workers window quota) := by
  have h := congrArg Weight.mass
    (uncappedCollector_population law hlaw ha workers window quota hw hwindow)
  rw [mass_pushforward, population_probability law hlaw ha quota] at h
  exact h

end
end RelOL.Prob.ParallelSampling

/-!
## The actual worker pool's joint population and stopping-ticket law

Strictly interior executions refine finite successful proposal prefixes. These
prefixes lie below the flat reference loop. Both uncapped programs have mass
one, so domination gives equality of the full population-and-count law. The
stopping ticket used in the speculation contract is therefore the actual
negative-binomial proposal count, jointly with the returned population.
-/
namespace RelOL.Prob.ParallelSampling

variable {α : Type}
noncomputable section

private def successState (s : PopulationState α) (jobs : List (Job α)) :
    Weight (PopulationState α) :=
  match select s.remaining jobs with
  | .success ys => Weight.pure ⟨0, s.values ++ ys, s.proposals + used s.remaining jobs⟩
  | .exhausted _ => 0

private def successfulState (law : Weight (Job α)) (cap : Nat) (s : PopulationState α) :
    Weight (PopulationState α) := Weight.bind (draws law cap) (successState s)

private lemma successfulState_zero_quota (law : Weight (Job α))
    (hlaw : Weight.IsProbability law) (cap c : Nat) (xs : List α) :
    successfulState law cap ⟨0, xs, c⟩ = Weight.pure ⟨0, xs, c⟩ := by
  change Weight.bind (draws law cap) (fun jobs => successState ⟨0, xs, c⟩ jobs) = _
  simp only [successState, select, used, List.append_nil, Nat.add_zero]
  exact Weight.bind_const_of_isProbability _ (draws_probability law hlaw cap) _

private lemma successState_cons (n c : Nat) (xs : List α) (j : Job α)
    (js : List (Job α)) :
    successState ⟨n + 1, xs, c⟩ (j :: js) =
      successState (populationUpdate ⟨n + 1, xs, c⟩ j) js := by
  cases hj : j.accepted with
  | false =>
      cases hs : select (n + 1) js <;>
        simp [successState, select, used, populationUpdate, hj, hs, Nat.add_assoc]
  | true =>
      cases hs : select n js <;>
        simp [successState, select, used, populationUpdate, hj, hs,
          Result.prepend, Nat.add_assoc]

private lemma successfulState_succ (law : Weight (Job α)) (cap n c : Nat) (xs : List α) :
    successfulState law (cap + 1) ⟨n + 1, xs, c⟩ =
      Weight.bind law (fun j => successfulState law cap
        (populationUpdate ⟨n + 1, xs, c⟩ j)) := by
  simp only [successfulState, draws, Weight.bind_assoc, Weight.pure_bind,
    successState_cons]

/-- Every successful finite prefix is a genuine prefix of the flat proposal loop. -/
private lemma successfulState_le_proposalLoop (law : Weight (Job α))
    (hlaw : Weight.IsProbability law) (cap : Nat) (s : PopulationState α) :
    successfulState law cap s ≤ proposalLoop law s := by
  induction cap generalizing s with
  | zero =>
      rcases s with ⟨n, xs, c⟩
      cases n with
      | zero => simp [successfulState, successState, draws, select, used, proposalLoop,
          populationGuard]
      | succ n => simp only [successfulState, draws, Weight.pure_bind, successState,
          select]; exact bot_le
  | succ cap ih =>
      rcases s with ⟨n, xs, c⟩
      cases n with
      | zero =>
          rw [successfulState_zero_quota law hlaw]
          simp [proposalLoop, populationGuard]
      | succ n =>
          rw [successfulState_succ]
          have hstep : proposalLoop law (⟨n + 1, xs, c⟩ : PopulationState α) =
              Weight.bind law (fun j => proposalLoop law
                (populationUpdate ⟨n + 1, xs, c⟩ j)) := by
            change loopSem _ _ _ = _
            rw [loopSem_pos (g := populationGuard) (by simp [populationGuard])]
            simp only [proposalStep, Weight.bind_assoc, Weight.pure_bind]
            rfl
          rw [hstep]
          exact Weight.bind_mono_right _ fun j => ih _

private def populationRecord (s : PopulationState α) : Nat × List α :=
  (s.proposals, s.values)

/-- The public observer retains the stopping ticket and the complete population. -/
def PoolResult.record (p : PoolResult α) : Nat × List α := (p.committed, p.population)

private lemma interior_record_le_prefix (workers window quota cap : Nat)
    (hw : 0 < workers) (hwindow : 0 < window) (jobs : List (Job α)) :
    pushforward PoolResult.record (interiorSuccess cap (pool workers window quota jobs)) ≤
      pushforward populationRecord (successState (⟨quota, [], 0⟩ : PopulationState α) jobs) := by
  have hp := pool_answer workers window quota hw hwindow jobs
  have hc := pool_committed workers window quota hw hwindow jobs
  cases hs : select quota jobs with
  | exhausted xs => simp [interiorSuccess, hp, hs, successState]
  | success xs =>
      by_cases hb : (pool workers window quota jobs).started < cap
      · simp [interiorSuccess, hp, hs, hb, successState, populationRecord,
          PoolResult.record, PoolResult.population, hc, Result.population]
      · simp only [interiorSuccess, hp, hs, if_neg hb, pushforward_zero]
        exact bot_le

private lemma interiorRecord_le_proposalLoop (law : Weight (Job α))
    (hlaw : Weight.IsProbability law) (workers window quota cap : Nat)
    (hw : 0 < workers) (hwindow : 0 < window) :
    pushforward PoolResult.record (interiorCollector law workers window quota cap) ≤
      pushforward populationRecord (proposalLoop law ⟨quota, [], 0⟩) := by
  rw [interiorCollector, freshCollector_eq_scheduledPrefix law hlaw workers window quota
    cap hw hwindow]
  simp only [scheduledPrefix, bind_pushforward, pushforward_bind]
  calc
    _ ≤ Weight.bind (draws law cap) (fun jobs => pushforward populationRecord
        (successState (⟨quota, [], 0⟩ : PopulationState α) jobs)) :=
      Weight.bind_mono_right _ (interior_record_le_prefix workers window quota cap hw hwindow)
    _ = pushforward populationRecord (successfulState law cap ⟨quota, [], 0⟩) :=
      (pushforward_bind _ _ _).symm
    _ ≤ _ := Weight.bind_mono_left (successfulState_le_proposalLoop law hlaw cap _)
      (fun s => Weight.pure (populationRecord s))

private lemma proposalLoop_record (law : Weight (Job α)) (hlaw : Weight.IsProbability law)
    (ha : 0 < acceptance law) (quota : Nat) :
    pushforward populationRecord (proposalLoop law ⟨quota, [], 0⟩) =
      countedPopulation law quota := by
  rw [proposalLoop_counted law hlaw ha, pushforward_bind]
  simp only [pushforward_pure, populationRecord, List.nil_append, Nat.zero_add]
  exact Weight.bind_pure _

/-- The exact joint law of output population and proposals through its final acceptance. -/
theorem uncappedCollector_record (law : Weight (Job α)) (hlaw : Weight.IsProbability law)
    (ha : 0 < acceptance law) (workers window quota : Nat)
    (hw : 0 < workers) (hwindow : 0 < window) :
    pushforward PoolResult.record (uncappedCollector law workers window quota) =
      countedPopulation law quota := by
  have hle : pushforward PoolResult.record (uncappedCollector law workers window quota) ≤
      countedPopulation law quota := by
    rw [uncappedCollector_eq_iSup_interior law workers window quota hw hwindow,
      pushforward_iSup _ _ (interiorCollector_monotone law workers window quota)]
    apply iSup_le
    intro cap
    rw [← proposalLoop_record law hlaw ha quota]
    exact interiorRecord_le_proposalLoop law hlaw workers window quota cap hw hwindow
  have hm : Weight.mass (pushforward PoolResult.record
      (uncappedCollector law workers window quota)) = 1 := by
    rw [mass_pushforward]
    exact uncappedCollector_probability law hlaw ha workers window quota hw hwindow
  have hn : Weight.mass (countedPopulation law quota) = 1 :=
    countedPopulation_probability law hlaw ha quota
  funext r
  apply le_antisymm (hle r)
  by_contra h
  have hfinite : (∑' r, pushforward PoolResult.record
      (uncappedCollector law workers window quota) r) ≠ ⊤ := by
    change Weight.mass _ ≠ ⊤
    rw [hm]
    exact ENNReal.one_ne_top
  have ht := ENNReal.tsum_lt_tsum hfinite hle (lt_of_not_ge h)
  change Weight.mass _ < Weight.mass _ at ht
  rw [hm, hn] at ht
  exact (lt_irrefl _ ht)

/-- The actual worker-pool stopping ticket has expectation n/a. -/
theorem uncappedCollector_expected_committed (law : Weight (Job α))
    (hlaw : Weight.IsProbability law) (ha : 0 < acceptance law)
    (workers window quota : Nat) (hw : 0 < workers) (hwindow : 0 < window) :
    Weight.expectation (uncappedCollector law workers window quota) (fun r => r.committed) =
      quota / acceptance law := by
  have h := congrArg (fun μ => Weight.expectation μ (fun r : Nat × List α => r.1))
    (uncappedCollector_record law hlaw ha workers window quota hw hwindow)
  simpa only [pushforward, Weight.expectation_bind, Weight.expectation_pure,
    PoolResult.record, countedPopulation_expected_proposals law hlaw ha] using h

end
end RelOL.Prob.ParallelSampling
