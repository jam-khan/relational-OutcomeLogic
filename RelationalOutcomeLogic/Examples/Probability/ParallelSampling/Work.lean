import RelationalOutcomeLogic.Prob.Cost
import RelationalOutcomeLogic.Examples.Probability.ParallelSampling.Uncapped

/-!
# Work bounds

Proposal work before a cap, for the uncapped collector, and from local potentials.
-/

/-! ## Proposal work before a cap

The reference bound is uniform in the cap. Combined with the coupling's
pathwise accounting it bounds actual launched proposals, including discarded
speculation. No claim about makespan is made.
-/

namespace RelOL.Prob.ParallelSampling
open scoped ENNReal
variable {α : Type}
noncomputable section

def prefixWork (law : Weight (Job α)) (cap quota : Nat) : ℝ≥0∞ :=
  Weight.expectation (draws law cap) (fun js => used quota js)

theorem expectation_acceptance_split (law : Weight (Job α)) (x y : ℝ≥0∞) :
    Weight.expectation law (fun j => if j.accepted then x else y) =
      acceptance law * x + rejection law * y := by
  rw [Weight.expectation, acceptance_eq, rejection,
    ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_add]
  apply tsum_congr
  intro j
  cases j.accepted <;> simp

theorem prefixWork_zero_quota (law : Weight (Job α)) (cap : Nat) :
    prefixWork law cap 0 = 0 := by simp [prefixWork, used, Weight.expectation]

theorem prefixWork_succ (law : Weight (Job α)) (hlaw : Weight.IsProbability law)
    (cap quota : Nat) :
    prefixWork law (cap + 1) (quota + 1) =
      1 + acceptance law * prefixWork law cap quota +
        rejection law * prefixWork law cap (quota + 1) := by
  have hm : Weight.mass (draws law cap) = 1 := draws_probability law hlaw cap
  have hi (j : Job α) :
      Weight.expectation (draws law cap) (fun js =>
        (1 + if j.accepted then used quota js else used (quota + 1) js : Nat)) =
      1 + if j.accepted then prefixWork law cap quota else prefixWork law cap (quota + 1) := by
    cases hj : j.accepted <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one,
        Weight.expectation_add_cost, Weight.expectation_const, hm, one_mul, prefixWork]
  simp only [prefixWork, draws, Weight.expectation_bind, Weight.expectation_pure,
    used]
  change Weight.expectation law (fun j => Weight.expectation (draws law cap)
    (fun js => (1 + if j.accepted then used quota js else used (quota + 1) js : Nat))) = _
  simp_rw [hi]
  rw [Weight.expectation_add_cost, Weight.expectation_const, hlaw, one_mul,
    expectation_acceptance_split]
  exact (add_assoc _ _ _).symm

theorem prefixWork_le (law : Weight (Job α)) (hlaw : Weight.IsProbability law)
    (ha : 0 < acceptance law) (cap quota : Nat) :
    prefixWork law cap quota ≤ quota / acceptance law := by
  have hc : acceptance law * (acceptance law)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel ha.ne'
      (ne_of_lt ((acceptance_le_one law hlaw).trans_lt ENNReal.one_lt_top))
  have hp : acceptance law + rejection law = 1 := (acceptance_add_rejection law).trans hlaw
  induction cap generalizing quota with
  | zero => cases quota <;> simp [prefixWork, draws, used]
  | succ cap ih =>
    cases quota with
    | zero => rw [prefixWork_zero_quota]; exact bot_le
    | succ n =>
      rw [prefixWork_succ law hlaw]
      calc
        1 + acceptance law * prefixWork law cap n +
            rejection law * prefixWork law cap (n + 1) ≤
            1 + acceptance law * (n / acceptance law) +
              rejection law * ((n + 1 : Nat) / acceptance law) := by
          exact add_le_add (add_le_add_right (mul_le_mul_right (ih n) _) _)
            (mul_le_mul_right (ih (n + 1)) _)
        _ = (acceptance law + rejection law) * ((n + 1 : Nat) / acceptance law) := by
          simp only [div_eq_mul_inv, Nat.cast_add, Nat.cast_one]
          calc
            1 + acceptance law * (n * (acceptance law)⁻¹) +
                rejection law * ((n + 1) * (acceptance law)⁻¹) =
                acceptance law * (acceptance law)⁻¹ +
                  acceptance law * (n * (acceptance law)⁻¹) +
                    rejection law * ((n + 1) * (acceptance law)⁻¹) := by rw [hc]
            _ = _ := by ring
        _ = _ := by rw [hp, one_mul]

theorem referenceRecord_expected_proposals (law : Weight (Job α)) (cap quota : Nat) :
    Weight.expectation (referenceRecord law cap quota) (fun r => r.2) =
      prefixWork law cap quota := by
  simp [referenceRecord, pushforward, Weight.expectation_bind, prefixWork]

theorem scheduledPrefix_expected_started_le (law : Weight (Job α))
    (hlaw : Weight.IsProbability law) (ha : 0 < acceptance law)
    (workers window quota cap : Nat) (hworkers : 0 < workers) (hwindow : 0 < window) :
    Weight.expectation (scheduledPrefix law workers window quota cap) (fun p => p.started) ≤
      quota / acceptance law + (window - 1 : Nat) := by
  apply (scheduledPrefix_expected_started law hlaw workers window quota cap hworkers hwindow).trans
  rw [referenceRecord_expected_proposals]
  exact add_le_add_left (prefixWork_le law hlaw ha cap quota) _

end
end RelOL.Prob.ParallelSampling

/-! ## Work bounds for the actual uncapped collector

Strict-interior finite executions retain the exact launched-work counters and
increase to the uncapped execution law. Monotone convergence transports the
uniform cap bound. The worker count and runtime distribution do not enter this
proposal bound; the launch window is essential.
-/

namespace RelOL.Prob.ParallelSampling
open scoped ENNReal
variable {α : Type}
noncomputable section

theorem freshCollector_expected_started_le (law : Weight (Job α))
    (hlaw : Weight.IsProbability law) (ha : 0 < acceptance law)
    (workers window quota cap : Nat) (hworkers : 0 < workers) (hwindow : 0 < window) :
    Weight.expectation (freshCollector law workers window quota cap) (fun p => p.started) ≤
      quota / acceptance law + (window - 1 : Nat) := by
  rw [freshCollector_eq_scheduledPrefix law hlaw workers window quota cap hworkers hwindow]
  exact scheduledPrefix_expected_started_le law hlaw ha workers window quota cap hworkers hwindow

/-- Expected launched proposals, including unused speculative work, for the
real continuous worker pool with no proposal cap or loop-fuel hypothesis. -/
theorem uncappedCollector_expected_started_le (law : Weight (Job α))
    (hlaw : Weight.IsProbability law) (ha : 0 < acceptance law)
    (workers window quota : Nat) (hworkers : 0 < workers) (hwindow : 0 < window) :
    Weight.expectation (uncappedCollector law workers window quota) (fun p => p.started) ≤
      quota / acceptance law + (window - 1 : Nat) := by
  rw [uncappedCollector_eq_iSup_interior law workers window quota hworkers hwindow,
    Weight.expectation_iSup _ (interiorCollector_monotone law workers window quota)]
  apply iSup_le
  intro cap
  exact (Weight.expectation_mono_weight
    (interiorCollector_le_freshCollector law workers window quota cap) _).trans
      (freshCollector_expected_started_le law hlaw ha workers window quota cap hworkers hwindow)

theorem freshCollector_support_work (law : Weight (Job α))
    (hlaw : Weight.IsProbability law) (workers window quota cap : Nat)
    (hworkers : 0 < workers) (hwindow : 0 < window)
    (p : PoolResult α) (hp : p ∈ Weight.support (freshCollector law workers window quota cap)) :
    p.started = p.committed + p.discarded ∧ p.discarded ≤ window - 1 := by
  rw [freshCollector_eq_scheduledPrefix law hlaw workers window quota cap hworkers hwindow] at hp
  obtain ⟨js, _, hp⟩ := (Weight.mem_support_bind_iff _ _ _).mp hp
  simp only [Weight.support_pure, Set.mem_singleton_iff] at hp
  subst p
  rw [pool_started_eq _ _ _ hworkers hwindow, pool_committed _ _ _ hworkers hwindow]
  exact ⟨rfl, pool_discarded_le _ _ _ hwindow _⟩

/-- Pathwise accounting survives the limit, independently of acceptance rate. -/
theorem uncappedCollector_support_work (law : Weight (Job α))
    (hlaw : Weight.IsProbability law) (workers window quota : Nat)
    (hworkers : 0 < workers) (hwindow : 0 < window)
    (p : PoolResult α) (hp : p ∈ Weight.support (uncappedCollector law workers window quota)) :
    p.started = p.committed + p.discarded ∧ p.discarded ≤ window - 1 := by
  have hpos : 0 < ⨆ cap, interiorCollector law workers window quota cap p := by
    simpa only [uncappedCollector_eq_iSup_interior law workers window quota hworkers hwindow,
      iSup_apply] using pos_iff_ne_zero.mpr hp
  obtain ⟨cap, hcap⟩ := lt_iSup_iff.mp hpos
  have hf : 0 < freshCollector law workers window quota cap p :=
    hcap.trans_le (interiorCollector_le_freshCollector law workers window quota cap p)
  exact freshCollector_support_work law hlaw workers window quota cap hworkers hwindow p hf.ne'

end
end RelOL.Prob.ParallelSampling

/-!
## Local potential proofs of proposal budgets

The actual flat proposal loop pays one unit per fresh proposal. Its remaining
quota divided by acceptance probability is a local potential: one step pays its
unit cost and preserves the remaining budget in expectation. The library's
potential rules give a bound on all execution prefixes and almost-sure
termination directly from this local calculation.

A counter-aware potential independently bounds the returned proposal count.
The worker pool inherits that bound through its existing record correspondence
and pathwise speculative-work bound. No geometric first-moment identity or
previous whole-program expected-work theorem is used in these derivations.
-/

namespace RelOL.Prob.ParallelSampling

open scoped ENNReal
variable {α : Type}
noncomputable section

/-- Remaining proposal budget at constant acceptance probability. -/
def proposalPotential (law : Weight (Job α)) (s : PopulationState α) : ℝ≥0∞ :=
  s.remaining / acceptance law

/-- Already committed proposals plus the remaining expected budget. -/
def proposalCounterPotential (law : Weight (Job α)) (s : PopulationState α) : ℝ≥0∞ :=
  s.proposals + proposalPotential law s

/-- Each draw pays one unit and preserves the rest of the proposal budget. -/
theorem proposalPotential_step (law : Weight (Job α)) (hlaw : Weight.IsProbability law)
    (ha : 0 < acceptance law) (s : PopulationState α) (hs : populationGuard s) :
    1 + Weight.expectation (proposalStep law populationUpdate s) (proposalPotential law) =
      proposalPotential law s := by
  have hn : s.remaining ≠ 0 := hs
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hcancel : acceptance law * (acceptance law)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel ha.ne'
      (ne_of_lt ((acceptance_le_one law hlaw).trans_lt ENNReal.one_lt_top))
  have hstep : Weight.expectation (proposalStep law populationUpdate s)
      (proposalPotential law) =
      acceptance law * ((n : ℝ≥0∞) / acceptance law) +
        rejection law * ((n + 1 : ℕ) / acceptance law) := by
    rw [proposalStep, Weight.expectation_bind]
    simp only [Weight.expectation_pure]
    have heq : (fun j => proposalPotential law (populationUpdate s j)) =
        (fun j => if j.accepted then (n : ℝ≥0∞) / acceptance law
          else (n + 1 : ℕ) / acceptance law) := by
      funext j
      cases hj : j.accepted <;> simp [proposalPotential, populationUpdate, hj, hn]
    rw [heq, expectation_acceptance_split]
  rw [hstep, proposalPotential, hn]
  calc
    1 + (acceptance law * ((n : ℝ≥0∞) / acceptance law) +
        rejection law * ((n + 1 : ℕ) / acceptance law)) =
        ((acceptance law + rejection law) * (n + 1 : ℕ)) * (acceptance law)⁻¹ := by
      simp only [Nat.cast_add, Nat.cast_one, div_eq_mul_inv,
        mul_add, add_mul, mul_one, mul_assoc]
      rw [hcancel]
      simp only [one_mul, add_assoc, add_comm, add_left_comm]
    _ = (n + 1 : ℕ) / acceptance law := by
      rw [(acceptance_add_rejection law).trans hlaw, one_mul, div_eq_mul_inv]

lemma proposalPotential_ne_top (law : Weight (Job α)) (ha : 0 < acceptance law)
    (s : PopulationState α) : proposalPotential law s ≠ ⊤ :=
  (ENNReal.div_lt_top (ENNReal.natCast_ne_top _) ha.ne').ne

/-- The loop's operational expected proposal cost is bounded by remaining/a;
the bound counts prefixes that have not yet returned. -/
theorem proposalLoop_cost_le_of_potential (law : Weight (Job α))
    (hlaw : Weight.IsProbability law) (ha : 0 < acceptance law) (s : PopulationState α) :
    costSem populationGuard (proposalStep law populationUpdate)
      (fun _ => 1) (fun _ => 0) s ≤ s.remaining / acceptance law := by
  exact costSem_le_of_potential _ _ _ _ (proposalPotential law)
    (fun t ht => (proposalPotential_step law hlaw ha t ht).le)
    (fun _ _ => zero_le) s

/-- Almost-sure termination follows from the same local potential calculation,
without first identifying the complete output law or a geometric waiting law. -/
theorem proposalLoop_probability_of_potential (law : Weight (Job α))
    (hlaw : Weight.IsProbability law) (ha : 0 < acceptance law) (s : PopulationState α) :
    Weight.IsProbability (proposalLoop law s) := by
  apply loopSem_probability_of_potential _ _
    (fun _ => hlaw.bind (fun _ => Weight.isProbability_pure _)) (proposalPotential law)
    (fun t ht => (proposalPotential_step law hlaw ha t ht).le) s
  exact proposalPotential_ne_top law ha s

/-- Incrementing the committed counter consumes exactly the local potential drop. -/
theorem proposalCounterPotential_step (law : Weight (Job α))
    (hlaw : Weight.IsProbability law) (ha : 0 < acceptance law)
    (s : PopulationState α) (hs : populationGuard s) :
    Weight.expectation (proposalStep law populationUpdate s) (proposalCounterPotential law) =
      proposalCounterPotential law s := by
  have hcounter : Weight.expectation (proposalStep law populationUpdate s)
      (fun t => (t.proposals : ℝ≥0∞)) = s.proposals + 1 := by
    rw [proposalStep, Weight.expectation_bind]
    simp only [Weight.expectation_pure, populationUpdate, Nat.cast_add, Nat.cast_one]
    rw [Weight.expectation_const, hlaw, one_mul]
  change Weight.expectation (proposalStep law populationUpdate s)
    (fun t => (t.proposals : ℝ≥0∞) + proposalPotential law t) =
    s.proposals + proposalPotential law s
  rw [Weight.expectation_add_cost, hcounter, add_assoc,
    proposalPotential_step law hlaw ha s hs]

/-- A terminal-counter guarantee derived by the generic potential rule. This
proof does not use the separately established exact geometric expectation. -/
theorem proposalLoop_expected_proposals_le_of_potential (law : Weight (Job α))
    (hlaw : Weight.IsProbability law) (ha : 0 < acceptance law) (s : PopulationState α) :
    Weight.expectation (proposalLoop law s) (fun t => t.proposals) ≤
      s.proposals + s.remaining / acceptance law := by
  have h := costSem_le_of_potential populationGuard (proposalStep law populationUpdate)
    (fun _ => 0) (fun t => t.proposals) (proposalCounterPotential law)
    (fun t ht => by
      rw [zero_add, proposalCounterPotential_step law hlaw ha t ht])
    (fun _ _ => le_self_add) s
  rw [costSem_zero_cost] at h
  exact h

/-- Transport the locally derived proposal budget across the exact operational
record correspondence. The geometric expectation formula is not a premise. -/
theorem countedPopulation_expected_proposals_le_of_potential (law : Weight (Job α))
    (hlaw : Weight.IsProbability law) (ha : 0 < acceptance law) (quota : Nat) :
    Weight.expectation (countedPopulation law quota) (fun p => p.1) ≤
      quota / acceptance law := by
  have h := proposalLoop_expected_proposals_le_of_potential law hlaw ha ⟨quota, [], 0⟩
  rw [proposalLoop_counted law hlaw ha, Weight.expectation_bind] at h
  simpa only [Weight.expectation_pure, Nat.zero_add, Nat.cast_zero, zero_add] using h

/-- The collector's stopping ticket inherits the locally derived flat-loop budget. -/
theorem uncappedCollector_expected_committed_le_of_potential (law : Weight (Job α))
    (hlaw : Weight.IsProbability law) (ha : 0 < acceptance law)
    (workers window quota : Nat) (hw : 0 < workers) (hwindow : 0 < window) :
    Weight.expectation (uncappedCollector law workers window quota) (fun r => r.committed) ≤
      quota / acceptance law := by
  have hrecord := congrArg (fun μ => Weight.expectation μ (fun r : Nat × List α => r.1))
    (uncappedCollector_record law hlaw ha workers window quota hw hwindow)
  simp only [pushforward, Weight.expectation_bind, Weight.expectation_pure,
    PoolResult.record] at hrecord
  rw [hrecord]
  exact countedPopulation_expected_proposals_le_of_potential law hlaw ha quota

/-- Proposal budget for the real worker pool: local drift accounts for committed
work, while the pathwise launch-window invariant accounts for speculative waste.
No previous whole-program expected-work bound is invoked. -/
theorem uncappedCollector_expected_started_le_of_potential (law : Weight (Job α))
    (hlaw : Weight.IsProbability law) (ha : 0 < acceptance law)
    (workers window quota : Nat) (hw : 0 < workers) (hwindow : 0 < window) :
    Weight.expectation (uncappedCollector law workers window quota) (fun r => r.started) ≤
      quota / acceptance law + (window - 1 : Nat) := by
  calc
    _ ≤ Weight.expectation (uncappedCollector law workers window quota)
        (fun r => (r.committed : ℝ≥0∞) + (window - 1 : Nat)) := by
      apply Weight.expectation_mono_on_support
      intro r hr
      obtain ⟨hcount, hdiscard⟩ :=
        uncappedCollector_support_work law hlaw workers window quota hw hwindow r hr
      rw [hcount, Nat.cast_add]
      exact add_le_add le_rfl (Nat.cast_le.mpr hdiscard)
    _ = Weight.expectation (uncappedCollector law workers window quota)
        (fun r => r.committed) + (window - 1 : Nat) := by
      rw [Weight.expectation_add_cost, Weight.expectation_const,
        uncappedCollector_probability law hlaw ha workers window quota hw hwindow, one_mul]
    _ ≤ _ := add_le_add
      (uncappedCollector_expected_committed_le_of_potential
        law hlaw ha workers window quota hw hwindow) le_rfl

end
end RelOL.Prob.ParallelSampling
