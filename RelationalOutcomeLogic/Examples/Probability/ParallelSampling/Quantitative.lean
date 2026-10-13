import RelationalOutcomeLogic.Examples.Probability.ParallelSampling.UncappedRecord
import RelationalOutcomeLogic.Examples.Probability.ParallelSampling.Work
import RelationalOutcomeLogic.Prob.Semantics.ExpectedTermination

/-!
# Local potential proofs of proposal budgets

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
universe u
variable {α : Type u}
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
