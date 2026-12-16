import RelationalOutcomeLogic.Examples.Probability.ParallelSampling.Programs

/-!
# Parallel sampling: the specification

The reference sampler is the specification. A potential proves almost-sure
termination for positive acceptance. Each proposal costs one and decreases the
potential by one in expectation. Without a cap, the remaining quota is zero on
exit, so the expected proposal count is exactly `quota / acceptance`. With a
cap, the same expression bounds the count from above. A harmonic observer gives
the law of the uncapped population as independent draws from the accepted law.

The collector's contract asks for the reference's tally law, termination, and a
bound on the work spent on discarded jobs.
-/

namespace RelOL.Prob.ParallelSampling

open scoped ENNReal

variable {α : Type}

noncomputable section

/-! ## Proposal laws -/

/-- Subdistribution of accepted values in one proposal. -/
def acceptedWeight (law : Weight (Job α)) : Weight α :=
  Weight.bind law fun j => if j.accepted then Weight.pure j.value else 0

/-- Probability that a proposal is accepted. -/
def acceptance (law : Weight (Job α)) : ℝ≥0∞ := Weight.mass (acceptedWeight law)

/-- Probability that a proposal is rejected. -/
def rejection (law : Weight (Job α)) : ℝ≥0∞ := ∑' j, if j.accepted then 0 else law j

/-- The law of an accepted value. -/
def conditional (law : Weight (Job α)) : Weight α := (acceptance law)⁻¹ • acceptedWeight law

/-- `n` independent draws from `μ`. -/
def iid (μ : Weight α) : Nat → Weight (List α)
  | 0 => Weight.pure []
  | n + 1 => Weight.bind μ fun a => pushforward (a :: ·) (iid μ n)

theorem acceptance_eq (law : Weight (Job α)) :
    acceptance law = ∑' j, if j.accepted then law j else 0 := by
  rw [acceptance, acceptedWeight, Weight.mass_bind]
  exact tsum_congr fun j => by cases j.accepted <;> simp

theorem acceptance_add_rejection (law : Weight (Job α)) :
    acceptance law + rejection law = Weight.mass law := by
  rw [acceptance_eq, rejection, ← ENNReal.tsum_add]
  exact tsum_congr fun j => by cases j.accepted <;> simp

theorem acceptance_le_one {law : Weight (Job α)} (hlaw : Weight.IsProbability law) :
    acceptance law ≤ 1 :=
  le_self_add.trans ((acceptance_add_rejection law).trans hlaw).le

theorem conditional_probability {law : Weight (Job α)} (hlaw : Weight.IsProbability law)
    (ha : 0 < acceptance law) : Weight.IsProbability (conditional law) := by
  rw [Weight.IsProbability, conditional, Weight.mass_smul]
  exact ENNReal.inv_mul_cancel ha.ne' (acceptance_le_one hlaw |>.trans_lt ENNReal.one_lt_top).ne

theorem iid_probability {μ : Weight α} (hμ : Weight.IsProbability μ) (n : Nat) :
    Weight.IsProbability (iid μ n) := by
  induction n with
  | zero => exact Weight.isProbability_pure _
  | succ n ih =>
    exact hμ.bind fun _ => by simpa only [Weight.IsProbability, mass_pushforward] using ih

/-- Split a proposal on its acceptance decision. -/
theorem bind_accept_split {β : Type} (law : Weight (Job α)) (g : α → Weight β)
    (ν : Weight β) :
    Weight.bind law (fun j => if j.accepted then g j.value else ν) =
      rejection law • ν + Weight.bind (acceptedWeight law) g := by
  have hg : Weight.bind (acceptedWeight law) g =
      Weight.bind law fun j => if j.accepted then g j.value else 0 := by
    rw [acceptedWeight, Weight.bind_assoc]
    congr 1
    funext j
    cases j.accepted <;> simp
  rw [hg]
  funext b
  simp only [Weight.bind_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, rejection,
    ← ENNReal.tsum_mul_right, ← ENNReal.tsum_add]
  exact tsum_congr fun j => by cases j.accepted <;> simp

/-- A rejected proposal costs `c` in expectation with weight `rejection law`. -/
theorem expectation_rejected (law : Weight (Job α)) (c : ℝ≥0∞) :
    Weight.expectation law (fun j => if j.accepted then 0 else c) = rejection law * c := by
  rw [Weight.expectation, rejection, ← ENNReal.tsum_mul_right]
  exact tsum_congr fun j => by cases j.accepted <;> simp

/-! ## The reference sampler -/

theorem expectation_refStep (law : Weight (Job α)) (r : Ref α) (f : Ref α → ℝ≥0∞) :
    Weight.expectation (refStep law r) f = Weight.expectation law (fun j => f (r.next j)) := by
  rw [refStep, pushforward, Weight.expectation_bind]
  simp only [Weight.expectation_pure]

theorem refStep_probability {law : Weight (Job α)} (hlaw : Weight.IsProbability law)
    (r : Ref α) : Weight.IsProbability (refStep law r) := by
  simpa only [Weight.IsProbability, refStep, mass_pushforward] using hlaw

private theorem refStep_budget {law : Weight (Job α)} {r t : Ref α}
    (ht : t ∈ Weight.support (refStep law r)) : t.budget = r.budget.map (· - 1) := by
  obtain ⟨j, _, hj⟩ := (Weight.mem_support_bind_iff _ _ _).mp ht
  rw [Algebra.Weighted.eq_of_mem_support_pure hj]
  rfl

/-- Every proposal consumes a unit of a finite cap, even at zero acceptance. -/
theorem reference_capped_probability {law : Weight (Job α)} (hlaw : Weight.IsProbability law)
    (quota cap : Nat) : Weight.IsProbability (reference law (Ref.init quota (some cap))) := by
  refine loopSem_probability_of_rank (fun r => ∃ n, r.budget = some n) Ref.Active (refStep law)
    (fun r => r.budget.getD 0) ?_ (fun r _ _ => refStep_probability hlaw r) ?_
    (Ref.init quota (some cap)) ⟨cap, rfl⟩
  · rintro r ⟨n, hn⟩ _ t ht
    exact ⟨n - 1, by rw [refStep_budget ht, hn]; rfl⟩
  · rintro r ⟨n, hn⟩ hg t ht
    have hn0 : n ≠ 0 := fun h => hg.2 (hn.trans (congrArg some h))
    rw [refStep_budget ht, hn]
    change n - 1 < n
    omega

/-- The potential `quota / acceptance` pays for one proposal. -/
theorem quota_potential {law : Weight (Job α)} (hlaw : Weight.IsProbability law)
    (ha : 0 < acceptance law) (r : Ref α) (hq : r.tally.quota ≠ 0) :
    1 + Weight.expectation (refStep law r)
        (fun r' => r'.tally.quota * (acceptance law)⁻¹) =
      r.tally.quota * (acceptance law)⁻¹ := by
  set c := (acceptance law)⁻¹
  obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hq
  have hsplit (j : Job α) : ((r.next j).tally.quota : ℝ≥0∞) * c =
      q * c + if j.accepted then 0 else c := by
    cases hj : j.accepted <;> simp [Ref.next, Tally.add, hq, hj, add_mul]
  have hc : 1 + rejection law * c = c := by
    have ha' : acceptance law ≠ ⊤ := (acceptance_le_one hlaw |>.trans_lt ENNReal.one_lt_top).ne
    calc 1 + rejection law * c = acceptance law * c + rejection law * c := by
          rw [ENNReal.mul_inv_cancel ha.ne' ha']
      _ = c := by rw [← add_mul, acceptance_add_rejection, hlaw, one_mul]
  have hm : Weight.mass law = 1 := hlaw
  rw [expectation_refStep]
  simp only [hsplit, Weight.expectation_add_cost, Weight.expectation_const, hm, one_mul,
    expectation_rejected, hq]
  rw [add_comm, add_assoc, add_comm (rejection law * c), hc]
  push_cast
  ring

/-- With positive acceptance the reference terminates almost surely, budget or not. -/
theorem reference_probability {law : Weight (Job α)} (hlaw : Weight.IsProbability law)
    (ha : 0 < acceptance law) (r : Ref α) : Weight.IsProbability (reference law r) :=
  loopSem_probability_of_potential _ _ (refStep_probability hlaw)
    (fun r' => r'.tally.quota * (acceptance law)⁻¹)
    (fun r' hr => (quota_potential hlaw ha r' hr.1).le) r
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.inv_ne_top.mpr ha.ne'))

/-- The count plus the expected cost of filling the remaining quota is conserved
in expectation, even if a budget forces the sampler to stop early. -/
theorem reference_expected_total {law : Weight (Job α)} (hlaw : Weight.IsProbability law)
    (ha : 0 < acceptance law) (r : Ref α) :
    Weight.expectation (reference law r)
        (fun t => t.tally.count + t.tally.quota * (acceptance law)⁻¹) =
      r.tally.count + r.tally.quota * (acceptance law)⁻¹ := by
  refine expectation_loopSem_add_potential Ref.Active (refStep law)
    (fun t => t.tally.count) (fun t => t.tally.quota * (acceptance law)⁻¹)
    (reference_probability hlaw ha) ?_ ?_ r
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.inv_ne_top.mpr ha.ne'))
  · intro s _ t ht
    obtain ⟨j, _, hj⟩ := (Weight.mem_support_bind_iff _ _ _).mp ht
    rw [Algebra.Weighted.eq_of_mem_support_pure hj]
    refine ⟨Nat.cast_le.mpr (Nat.le_succ _), mul_le_mul_left (Nat.cast_le.mpr ?_) _⟩
    simp only [Ref.next, Tally.add]
    split <;> omega
  · intro r' hr
    have hcount : Weight.expectation (refStep law r') (fun r'' => r''.tally.count) =
        r'.tally.count + 1 := by
      rw [expectation_refStep]
      simp only [Ref.next, Tally.add, Nat.cast_add, Nat.cast_one]
      rw [Weight.expectation_add_cost, Weight.expectation_const, Weight.expectation_const,
        show Weight.mass law = 1 from hlaw, one_mul, one_mul]
    rw [Weight.expectation_add_cost, hcount, add_assoc, quota_potential hlaw ha r' hr.1]

/-- A cap can only reduce the expected number of further proposals. -/
theorem reference_expected_count {law : Weight (Job α)} (hlaw : Weight.IsProbability law)
    (ha : 0 < acceptance law) (r : Ref α) :
    Weight.expectation (reference law r) (fun r' => r'.tally.count) ≤
      r.tally.count + r.tally.quota * (acceptance law)⁻¹ := by
  rw [← reference_expected_total hlaw ha r]
  exact Weight.expectation_mono_on_support _ (fun _ _ => le_self_add)

private theorem uncapped_step (law : Weight (Job α)) (r : Ref α) (hr : r.budget = none)
    (t : Ref α) (ht : t ∈ Weight.support (refStep law r)) : t.budget = none := by
  rw [refStep_budget ht, hr, Option.map_none]

private theorem uncapped_exit {law : Weight (Job α)} {r t : Ref α} (hr : r.budget = none)
    (ht : t ∈ Weight.support (reference law r)) : t.tally.quota = 0 := by
  obtain ⟨hb, hstop⟩ := loopSem_support_invariant Ref.Active (refStep law)
    (fun s => s.budget = none) (fun s hs _ => uncapped_step law s hs) r hr t ht
  by_contra hq
  exact hstop ⟨hq, by simp [hb]⟩

/-- An uncapped sampler spends the entire remaining potential in expectation. -/
theorem reference_expected_count_uncapped {law : Weight (Job α)} (hlaw : Weight.IsProbability law)
    (ha : 0 < acceptance law) (r : Ref α) (hr : r.budget = none) :
    Weight.expectation (reference law r) (fun t => t.tally.count) =
      r.tally.count + r.tally.quota * (acceptance law)⁻¹ := by
  rw [← reference_expected_total hlaw ha r]
  apply Weight.expectation_congr_on_support
  intro t ht
  simp [uncapped_exit hr ht]

/-- Without a budget, the accepted values are `quota` independent accepted draws. -/
theorem reference_values {law : Weight (Job α)} (hlaw : Weight.IsProbability law)
    (ha : 0 < acceptance law) (r : Ref α) (hr : r.budget = none) :
    pushforward (fun r' => r'.tally.values) (reference law r) =
      pushforward (r.tally.values ++ ·) (iid (conditional law) r.tally.quota) := by
  set C : Ref α → Weight (List α) := fun r' =>
    pushforward (r'.tally.values ++ ·) (iid (conditional law) r'.tally.quota)
  have hstep : ∀ r' : Ref α, r'.budget = none → r'.Active →
      Weight.bind (refStep law r') C = C r' := by
    intro r' _ hr'
    obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hr'.1
    let g : α → Weight (List α) := fun a =>
      pushforward ((r'.tally.values ++ [a]) ++ ·) (iid (conditional law) q)
    have hnext : (fun j => C (r'.next j)) = fun j => if j.accepted then g j.value else C r' := by
      funext j
      cases hj : j.accepted <;> simp [C, g, Ref.next, Tally.add, hq, hj]
    have hcond : Weight.bind (conditional law) g = C r' := by
      simp only [C, hq, iid, g, pushforward, Weight.bind_assoc,
        Weight.pure_bind, List.append_assoc, List.singleton_append]
    have ha' : acceptance law ≠ ⊤ := (acceptance_le_one hlaw |>.trans_lt ENNReal.one_lt_top).ne
    rw [refStep, bind_pushforward, hnext, bind_accept_split]
    have hw : acceptedWeight law = acceptance law • conditional law := by
      rw [conditional, smul_smul, ENNReal.mul_inv_cancel ha.ne' ha', one_smul]
    rw [hw, Weight.smul_bind, hcond, ← add_smul, add_comm, acceptance_add_rejection,
      show Weight.mass law = 1 from hlaw, one_smul]
  have h := bind_silent_loopSem_eq C (fun r' => r'.budget = none) Ref.Active (refStep law)
    (fun s hs _ => uncapped_step law s hs) hstep
    (fun r' _ => by
      simp only [C, Weight.IsProbability, mass_pushforward]
      exact iid_probability (conditional_probability hlaw ha) _)
    (fun r' _ => reference_probability hlaw ha r') r hr
  refine Eq.trans ?_ (h.trans rfl)
  apply Weight.bind_congr_on_support
  intro t ht
  simp [C, uncapped_exit hr ht, iid]

/-! ## Collector contracts -/

/-- A matched pair agrees on every committed proposal counter and on the
accepted values. The uncommitted slots account for all extra work. -/
def Matches (window : Nat) (r : Ref α) (s : State α) : Prop :=
  r.tally = s.tally ∧ s.started = s.tally.count + s.slots.length ∧ s.slots.length ≤ window - 1

/-- One part of the population law with its exact reference mass. -/
def quotaBranch (window : Nat) (P : Nat → Prop) (μ : Weight (Ref α)) : RAssn (Ref α) (State α) :=
  let m := Weight.mass (Weight.restrict μ (fun r => P r.tally.quota))
  fun μ' ν' => couple (fun r s => Matches window r s ∧ P r.tally.quota ∧ P s.tally.quota) μ' ν' ∧
    massEq m m μ' ν'

/-- A finite cap gives total mass one. Success and budget exhaustion retain
their own masses, even when either branch has mass zero. -/
def CappedContract (window : Nat) : RAssn (Ref α) (State α) :=
  fun μ ν => massEq 1 1 μ ν ∧
    oplus (quotaBranch window (· = 0) μ) (quotaBranch window (· ≠ 0) μ) μ ν

/-- The collector's contract against the reference: the same tally law, termination,
consistent work counters, at most `window - 1` discarded jobs, and an expected-work
bound. -/
def Contract (law : Weight (Job α)) (quota window : Nat) : RAssn (Ref α) (State α) :=
  fun μ ν =>
    pushforward Ref.tally μ = pushforward State.tally ν ∧ massEq 1 1 μ ν ∧
    (∀ s ∈ Weight.support ν,
      s.started = s.tally.count + s.slots.length ∧ s.slots.length ≤ window - 1) ∧
    Weight.expectation ν (fun s => s.started) ≤
      quota * (acceptance law)⁻¹ + (window - 1 : Nat)

end

end RelOL.Prob.ParallelSampling
