import RelationalOutcomeLogic.Examples.Probability.OutcomeLoops.Rejection
import RelationalOutcomeLogic.Prob.Semantics.ExpectedTermination
import RelationalOutcomeLogic.Prob.Logic.Cost

/-!
# Rejection sampling with a local expected-work potential

The potential is the reciprocal acceptance probability while a proposal is still
needed, and zero after returning. The body preserves this budget after paying one
unit. The expected-cost and termination rules therefore establish the work bound
and almost-sure termination directly from a local trial contract. In particular,
termination here does not use the geometric-series termination proof in
`Rejection.lean`.

The quantitative outcome-loop rule consumes the local outcome-family premises
from `Rejection.lean` and the potential inequalities together. Sequencing a
priced reporting operation then consumes a nonzero intermediate budget while
retaining the count/value joint law. A zero-acceptance example makes the semantic
boundary explicit: the output law is zero but actual expected work is infinite.
-/

namespace RelOL.Prob.OutcomeLoops.Rejection

open scoped ENNReal

variable {α : Type*}

noncomputable section

/-- Budget for a pending proposal; a returned value needs no further work. -/
def leftPotential (accepted : Weight α) (s : LeftState α) : ℝ≥0∞ :=
  match s.2 with
  | none => (Weight.mass accepted)⁻¹
  | some _ => 0

def rightPotential (accepted : Weight α) : RightState α → ℝ≥0∞
  | .inl _ => (Weight.mass accepted)⁻¹
  | .inr _ => 0

private theorem trial_balance (q : ℝ≥0∞) (accepted : Weight α)
    (hnorm : q + Weight.mass accepted = 1) (hpos : 0 < Weight.mass accepted) :
    1 + q * (Weight.mass accepted)⁻¹ = (Weight.mass accepted)⁻¹ := by
  have ha : Weight.mass accepted ≤ 1 := by
    calc
      Weight.mass accepted ≤ q + Weight.mass accepted := le_add_self
      _ = 1 := hnorm
  have hatop : Weight.mass accepted ≠ ∞ := ne_of_lt (ha.trans_lt ENNReal.one_lt_top)
  calc
    1 + q * (Weight.mass accepted)⁻¹ =
        Weight.mass accepted * (Weight.mass accepted)⁻¹ + q * (Weight.mass accepted)⁻¹ := by
      rw [ENNReal.mul_inv_cancel hpos.ne' hatop]
    _ = (Weight.mass accepted + q) * (Weight.mass accepted)⁻¹ := (add_mul _ _ _).symm
    _ = (Weight.mass accepted)⁻¹ := by rw [add_comm, hnorm, one_mul]

/-- A local transition spends one unit and leaves the expected remaining budget. -/
theorem left_trial_potential (q : ℝ≥0∞) (accepted : Weight α)
    (hnorm : q + Weight.mass accepted = 1) (hpos : 0 < Weight.mass accepted)
    (s : LeftState α) (hs : leftGuard s) :
    1 + Weight.expectation (leftStep q accepted s) (leftPotential accepted) =
      leftPotential accepted s := by
  have hs' : s.2 = none := hs
  simp only [leftStep, Weight.expectation_add, Weight.expectation_smul,
    Weight.expectation_pure, pushforward, Weight.expectation_bind, leftPotential, hs',
    Weight.expectation_const, mul_zero, add_zero]
  exact trial_balance q accepted hnorm hpos

theorem right_trial_potential (q : ℝ≥0∞) (accepted : Weight α)
    (hnorm : q + Weight.mass accepted = 1) (hpos : 0 < Weight.mass accepted)
    (s : RightState α) (hs : rightGuard s) :
    1 + Weight.expectation (rightStep q accepted s) (rightPotential accepted) =
      rightPotential accepted s := by
  cases s with
  | inl n =>
    simp only [rightStep, Weight.expectation_add, Weight.expectation_smul,
      Weight.expectation_pure, pushforward, Weight.expectation_bind, rightPotential,
      Weight.expectation_const, mul_zero, add_zero]
    exact trial_balance q accepted hnorm hpos
  | inr result => exact False.elim hs

/-- One proposal costs one unit, independently of whether it succeeds. -/
def leftTrial (q : ℝ≥0∞) (accepted : Weight α) : CostedKernel (LeftState α) (LeftState α) :=
  ⟨leftStep q accepted, fun _ => 1⟩

def rightTrial (q : ℝ≥0∞) (accepted : Weight α) : CostedKernel (RightState α) (RightState α) :=
  ⟨rightStep q accepted, fun _ => 1⟩

/-- The new quantitative loop rule carries the joint output law and expected-work
budgets through the same derivation from local trial obligations. -/
theorem costed_loop_contract (q : ℝ≥0∞) (accepted : Weight α)
    (hnorm : q + Weight.mass accepted = 1) (hpos : 0 < Weight.mass accepted) :
    CostQuad (oplus (active q 0) (exited q accepted 0))
      ((leftTrial q accepted).loop leftGuard) ((rightTrial q accepted).loop rightGuard)
      (exactly (jointLeft q accepted) (jointRight q accepted))
      (leftPotential accepted) (rightPotential accepted) (fun _ => 0) (fun _ => 0) :=
  CostQuad.while_fam leftGuard rightGuard (leftTrial q accepted) (rightTrial q accepted)
    (leftPotential accepted) (rightPotential accepted) (fun _ => 0) (fun _ => 0)
    (active_guard q) (exited_guard q accepted) (step_contract q accepted)
    (exits_converge q accepted)
    (fun s hs => (left_trial_potential q accepted hnorm hpos s hs).le)
    (fun s hs => (right_trial_potential q accepted hnorm hpos s hs).le)
    (fun _ _ => zero_le) (fun _ _ => zero_le)

/-- Reserve a terminal fee through the entire loop. This is the intermediate
potential subsequently consumed by `costed_reporting_contract`. -/
theorem costed_loop_with_fee (q : ℝ≥0∞) (accepted : Weight α)
    (hnorm : q + Weight.mass accepted = 1) (hpos : 0 < Weight.mass accepted)
    (fee : ℝ≥0∞) :
    CostQuad (oplus (active q 0) (exited q accepted 0))
      ((leftTrial q accepted).loop leftGuard) ((rightTrial q accepted).loop rightGuard)
      (exactly (jointLeft q accepted) (jointRight q accepted))
      (fun s => leftPotential accepted s + fee) (fun s => rightPotential accepted s + fee)
      (fun _ => fee) (fun _ => fee) := by
  apply CostQuad.while_fam leftGuard rightGuard (leftTrial q accepted) (rightTrial q accepted)
    (fun s => leftPotential accepted s + fee) (fun s => rightPotential accepted s + fee)
    (fun _ => fee) (fun _ => fee)
    (active_guard q) (exited_guard q accepted) (step_contract q accepted)
    (exits_converge q accepted)
  · intro s hs
    change 1 + Weight.expectation (leftStep q accepted s)
      (fun t => leftPotential accepted t + fee) ≤ leftPotential accepted s + fee
    rw [Weight.expectation_add_cost, Weight.expectation_const,
      (steps_probability q accepted hnorm).1 s, one_mul, ← add_assoc,
      left_trial_potential q accepted hnorm hpos s hs]
  · intro s hs
    change 1 + Weight.expectation (rightStep q accepted s)
      (fun t => rightPotential accepted t + fee) ≤ rightPotential accepted s + fee
    rw [Weight.expectation_add_cost, Weight.expectation_const,
      (steps_probability q accepted hnorm).2 s, one_mul, ← add_assoc,
      right_trial_potential q accepted hnorm hpos s hs]
  · exact fun _ _ => le_add_self
  · exact fun _ _ => le_add_self

/-- An abstract reporting operation which preserves the returned state and
charges a fixed modeled fee. -/
def report {σ : Type*} (fee : ℝ≥0∞) : CostedKernel σ σ :=
  ⟨Weight.pure, fun _ => fee⟩

theorem report_contract (Q : RAssn (LeftState α) (RightState α)) (fee : ℝ≥0∞) :
    CostQuad Q (report fee) (report fee) Q
      (fun _ => fee) (fun _ => fee) (fun _ => 0) (fun _ => 0) := by
  apply CostQuad.of_pointwise
  · intro μ ν h
    simpa only [report, Weight.bind_pure] using h
  · intro s
    simp only [CostedKernel.wp, report, Weight.expectation_pure, add_zero, le_refl]
  · intro s
    simp only [CostedKernel.wp, report, Weight.expectation_pure, add_zero, le_refl]

/-- A second derivation consumes the reserved reporting fee by the sequencing
rule. The client keeps the exact count/value law and has initial budget `1/a+fee`.
The proof does not inspect the loop's global cost or output semantics. -/
theorem costed_reporting_contract (q : ℝ≥0∞) (accepted : Weight α)
    (hnorm : q + Weight.mass accepted = 1) (hpos : 0 < Weight.mass accepted)
    (fee : ℝ≥0∞) :
    CostQuad (oplus (active q 0) (exited q accepted 0))
      (((leftTrial q accepted).loop leftGuard).seq (report fee))
      (((rightTrial q accepted).loop rightGuard).seq (report fee))
      (exactly (jointLeft q accepted) (jointRight q accepted))
      (fun s => leftPotential accepted s + fee) (fun s => rightPotential accepted s + fee)
      (fun _ => 0) (fun _ => 0) :=
  (costed_loop_with_fee q accepted hnorm hpos fee).seq (report_contract _ fee)

/-- The stopped-cost semantics counts all attempted proposals, including work on
executions which have not returned yet. -/
def leftExpectedSteps (q : ℝ≥0∞) (accepted : Weight α) : ℝ≥0∞ :=
  costSem leftGuard (leftStep q accepted) (fun _ => 1) (fun _ => 0) (0, none)

def rightExpectedSteps (q : ℝ≥0∞) (accepted : Weight α) : ℝ≥0∞ :=
  costSem rightGuard (rightStep q accepted) (fun _ => 1) (fun _ => 0) (.inl 0)

/-- Expected work follows by the generic potential rule, without calculating a
series or assuming termination in advance. -/
theorem expected_steps_le (q : ℝ≥0∞) (accepted : Weight α)
    (hnorm : q + Weight.mass accepted = 1) (hpos : 0 < Weight.mass accepted) :
    leftExpectedSteps q accepted ≤ (Weight.mass accepted)⁻¹ ∧
      rightExpectedSteps q accepted ≤ (Weight.mass accepted)⁻¹ := by
  constructor
  · exact costSem_le_of_potential leftGuard (leftStep q accepted)
      (fun _ => 1) (fun _ => 0) (leftPotential accepted)
      (fun s hs => (left_trial_potential q accepted hnorm hpos s hs).le)
      (fun _ _ => zero_le) (0, none)
  · exact costSem_le_of_potential rightGuard (rightStep q accepted)
      (fun _ => 1) (fun _ => 0) (rightPotential accepted)
      (fun s hs => (right_trial_potential q accepted hnorm hpos s hs).le)
      (fun _ _ => zero_le) (.inl 0)

/-- Normalized trials and finite potentials establish termination through the
expected-cost rule, independently of the geometric joint-law calculation. -/
theorem runs_probability_of_potential (q : ℝ≥0∞) (accepted : Weight α)
    (hnorm : q + Weight.mass accepted = 1) (hpos : 0 < Weight.mass accepted) :
    Weight.IsProbability (leftRun q accepted) ∧
      Weight.IsProbability (rightRun q accepted) := by
  have hfinite : (Weight.mass accepted)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hpos.ne'
  constructor
  · exact loopSem_probability_of_potential leftGuard (leftStep q accepted)
      (steps_probability q accepted hnorm).1 (leftPotential accepted)
      (fun s hs => (left_trial_potential q accepted hnorm hpos s hs).le)
      (0, none) hfinite
  · exact loopSem_probability_of_potential rightGuard (rightStep q accepted)
      (steps_probability q accepted hnorm).2 (rightPotential accepted)
      (fun s hs => (right_trial_potential q accepted hnorm hpos s hs).le)
      (.inl 0) hfinite

/-- Local outcome-family and cost-potential proofs provide one joint contract.
The probability conclusion uses the potential proof, not `runs_probability`. -/
theorem quantitative_rejection_contract (q : ℝ≥0∞) (accepted : Weight α)
    (hnorm : q + Weight.mass accepted = 1) (hpos : 0 < Weight.mass accepted) :
    exactly (jointLeft q accepted) (jointRight q accepted)
        (leftRun q accepted) (rightRun q accepted) ∧
      massEq 1 1 (leftRun q accepted) (rightRun q accepted) ∧
      leftExpectedSteps q accepted ≤ (Weight.mass accepted)⁻¹ ∧
      rightExpectedSteps q accepted ≤ (Weight.mass accepted)⁻¹ := by
  have hinit : oplus (active q 0) (exited q accepted 0)
      (Weight.pure (0, none)) (Weight.pure (.inl 0)) := by
    have h := oplus_intro
      (exactly_self (activeLeft (α := α) q 0) (activeRight (α := α) q 0))
      (exactly_self (exitLeft q accepted 0) (exitRight q accepted 0))
    simpa only [active, exited, activeLeft, activeRight, exitLeft, exitRight,
      pow_zero, one_smul, add_zero] using h
  have hloop := costed_loop_contract q accepted hnorm hpos
  refine ⟨?_, runs_probability_of_potential q accepted hnorm hpos, ?_, ?_⟩
  · simpa only [CostedKernel.loop, leftTrial, rightTrial, Weight.pure_bind,
      leftRun, rightRun] using hloop.outcome _ _ hinit
  · simpa only [Weight.expectation_pure, CostedKernel.wp, CostedKernel.loop, leftTrial,
      Weight.expectation_const, mul_zero, add_zero, leftExpectedSteps, leftPotential]
      using hloop.left _ _ hinit
  · simpa only [Weight.expectation_pure, CostedKernel.wp, CostedKernel.loop, rightTrial,
      Weight.expectation_const, mul_zero, add_zero, rightExpectedSteps, rightPotential]
      using hloop.right _ _ hinit

private theorem zero_acceptance_costIter (fuel count : ℕ) :
    costIter leftGuard (leftStep 1 (0 : Weight α)) (fun _ => 1) (fun _ => 0)
        fuel (count, none) = fuel ∧
      costIter rightGuard (rightStep 1 (0 : Weight α)) (fun _ => 1) (fun _ => 0)
        fuel (.inl count) = fuel := by
  induction fuel generalizing count with
  | zero => simp only [costIter_zero, Nat.cast_zero, and_self]
  | succ fuel ih =>
    constructor
    · rw [costIter_succ_pos (show leftGuard (count, none) from rfl)]
      simp only [leftStep, one_smul, pushforward_zero, add_zero, Weight.expectation_pure,
        (ih (count + 1)).1, Nat.cast_add, Nat.cast_one]
      exact add_comm _ _
    · rw [costIter_succ_pos (show rightGuard (.inl count : RightState α) from trivial)]
      simp only [rightStep, one_smul, pushforward_zero, add_zero, Weight.expectation_pure,
        (ih (count + 1)).2, Nat.cast_add, Nat.cast_one]
      exact add_comm _ _

/-- With zero acceptance each run has no terminating output but spends infinite
work. Reading a counter solely from terminating outcomes would report zero. -/
theorem zero_acceptance_infinite_work :
    leftRun 1 (0 : Weight α) = 0 ∧ rightRun 1 (0 : Weight α) = 0 ∧
      leftExpectedSteps 1 (0 : Weight α) = ∞ ∧
      rightExpectedSteps 1 (0 : Weight α) = ∞ := by
  refine ⟨(runs_zero_acceptance 1).1, (runs_zero_acceptance 1).2, ?_, ?_⟩
  · simp only [leftExpectedSteps, costSem, (zero_acceptance_costIter (α := α) _ _).1,
      ENNReal.iSup_natCast]
  · simp only [rightExpectedSteps, costSem, (zero_acceptance_costIter (α := α) _ _).2,
      ENNReal.iSup_natCast]

end

end RelOL.Prob.OutcomeLoops.Rejection
