import RelationalOutcomeLogic.Prob.Cost
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Rejection sampling

The outcome-family loop rule gives the joint law of the proposal count and the
value; a local potential gives the expected work.
-/

/-!
## Rejection sampling through an outcome-family loop rule

Two implementations count failed proposals using different state representations.
Each trial rejects with weight `q` or returns a value with subweight `accepted`.
The accepted-value law may encode arbitrary dependence between a proposal and its
acceptance decision. The exact joint stopping-count/value contract needs neither
normalization nor positive acceptance. Those assumptions are introduced only for
almost-sure termination.

The full loop contract is derived from the local active/exit outcome families.
In particular, there is no separate induction calculating the whole loop.
-/

namespace RelOL.Prob.OutcomeLoops.Rejection

open scoped ENNReal
variable {α : Type}
noncomputable section

abbrev LeftState (α : Type) := Nat × Option α
abbrev RightState (α : Type) := Nat ⊕ (Nat × α)

def leftGuard (s : LeftState α) : Prop := s.2 = none

def rightGuard : RightState α → Prop
  | .inl _ => True
  | .inr _ => False

/-- Failure increments the counter; success retains the count and accepted value. -/
def leftStep (q : ℝ≥0∞) (accepted : Weight α) (s : LeftState α) : Weight (LeftState α) :=
  q • Weight.pure (s.1 + 1, none) +
    pushforward (fun a => (s.1, some a)) accepted

/-- The second implementation separates retry and returned states with a sum type. -/
def rightStep (q : ℝ≥0∞) (accepted : Weight α) : RightState α → Weight (RightState α)
  | .inl n => q • Weight.pure (.inl (n + 1)) +
      pushforward (fun a => .inr (n, a)) accepted
  | .inr result => Weight.pure (.inr result)

/-- The normalization assumption concerns the actual trial kernels. -/
theorem steps_probability (q : ℝ≥0∞) (accepted : Weight α)
    (hnorm : q + Weight.mass accepted = 1) :
    (∀ s, Weight.IsProbability (leftStep q accepted s)) ∧
      (∀ s, Weight.IsProbability (rightStep q accepted s)) := by
  constructor
  · intro s
    simpa only [Weight.IsProbability, leftStep, Weight.mass_add,
      Weight.mass_smul, Weight.mass_pure, mul_one, mass_pushforward] using hnorm
  · intro s
    cases s with
    | inl n =>
      simpa only [Weight.IsProbability, rightStep, Weight.mass_add,
        Weight.mass_smul, Weight.mass_pure, mul_one, mass_pushforward] using hnorm
    | inr result => exact Weight.isProbability_pure _

def leftRun (q : ℝ≥0∞) (accepted : Weight α) : Weight (LeftState α) :=
  loopSem leftGuard (leftStep q accepted) (0, none)

def rightRun (q : ℝ≥0∞) (accepted : Weight α) : Weight (RightState α) :=
  loopSem rightGuard (rightStep q accepted) (.inl 0)

def activeLeft (q : ℝ≥0∞) (n : Nat) : Weight (LeftState α) :=
  q ^ n • Weight.pure (n, none)

def activeRight (q : ℝ≥0∞) (n : Nat) : Weight (RightState α) :=
  q ^ n • Weight.pure (.inl n)

/-- No initial state has exited; iteration `n + 1` may return after `n` failures. -/
def exitLeft (q : ℝ≥0∞) (accepted : Weight α) : Nat → Weight (LeftState α)
  | 0 => 0
  | n + 1 => q ^ n • pushforward (fun a => (n, some a)) accepted

def exitRight (q : ℝ≥0∞) (accepted : Weight α) : Nat → Weight (RightState α)
  | 0 => 0
  | n + 1 => q ^ n • pushforward (fun a => .inr (n, a)) accepted

def active (q : ℝ≥0∞) (n : Nat) : RAssn (LeftState α) (RightState α) :=
  exactly (activeLeft q n) (activeRight q n)

def exited (q : ℝ≥0∞) (accepted : Weight α) (n : Nat) :
    RAssn (LeftState α) (RightState α) :=
  exactly (exitLeft q accepted n) (exitRight q accepted n)

lemma active_guard (q : ℝ≥0∞) (n : Nat) (μ : Weight (LeftState α))
    (ν : Weight (RightState α)) (h : active q n μ ν) :
    (∀ s ∈ Weight.support μ, leftGuard s) ∧
      (∀ s ∈ Weight.support ν, rightGuard s) := by
  rcases h with ⟨rfl, rfl⟩
  constructor
  · intro s hs
    have h := (Weight.mem_support_smul_iff _ _ _).mp hs
    rw [Weight.support_pure, Set.mem_singleton_iff] at h
    exact h.2 ▸ rfl
  · intro s hs
    have h := (Weight.mem_support_smul_iff _ _ _).mp hs
    rw [Weight.support_pure, Set.mem_singleton_iff] at h
    exact h.2 ▸ trivial

lemma exited_guard (q : ℝ≥0∞) (accepted : Weight α) (n : Nat)
    (μ : Weight (LeftState α)) (ν : Weight (RightState α))
    (h : exited q accepted n μ ν) :
    (∀ s ∈ Weight.support μ, ¬ leftGuard s) ∧
      (∀ s ∈ Weight.support ν, ¬ rightGuard s) := by
  rcases h with ⟨rfl, rfl⟩
  cases n with
  | zero => simp [exitLeft, exitRight]
  | succ n =>
    constructor
    · intro s hs
      obtain ⟨_, hs⟩ := (Weight.mem_support_smul_iff _ _ _).mp hs
      obtain ⟨a, _, ha⟩ := (Weight.mem_support_bind_iff _ _ _).mp hs
      rw [Weight.support_pure, Set.mem_singleton_iff] at ha
      subst s
      simp [leftGuard]
    · intro s hs
      obtain ⟨_, hs⟩ := (Weight.mem_support_smul_iff _ _ _).mp hs
      obtain ⟨a, _, ha⟩ := (Weight.mem_support_bind_iff _ _ _).mp hs
      rw [Weight.support_pure, Set.mem_singleton_iff] at ha
      subst s
      simp [rightGuard]

/-- The local program-step obligation: one active layer becomes the next layer plus exits. -/
theorem step_contract (q : ℝ≥0∞) (accepted : Weight α) (n : Nat) :
    quadSem (fun μ => Weight.bind μ (leftStep q accepted))
      (fun ν => Weight.bind ν (rightStep q accepted))
      (active q n) (oplus (active q (n + 1)) (exited q accepted (n + 1))) := by
  rintro _ _ ⟨rfl, rfl⟩
  have hl : Weight.bind (activeLeft q n) (leftStep q accepted) =
      activeLeft q (n + 1) + exitLeft q accepted (n + 1) := by
    simp [activeLeft, exitLeft, Weight.smul_bind, leftStep, smul_add,
      smul_smul, pow_succ]
  have hr : Weight.bind (activeRight q n) (rightStep q accepted) =
      activeRight q (n + 1) + exitRight q accepted (n + 1) := by
    simp [activeRight, exitRight, Weight.smul_bind, rightStep, smul_add,
      smul_smul, pow_succ]
  dsimp only
  rw [hl, hr]
  exact oplus_intro (exactly_self _ _) (exactly_self _ _)

/-- Candidate joint law of the failed-proposal count and returned value. -/
def jointLeft (q : ℝ≥0∞) (accepted : Weight α) (s : LeftState α) : ℝ≥0∞ :=
  match s.2 with
  | none => 0
  | some a => q ^ s.1 * accepted a

def jointRight (q : ℝ≥0∞) (accepted : Weight α) : Weight (RightState α)
  | .inl _ => 0
  | .inr (n, a) => q ^ n * accepted a

lemma sum_exitLeft (q : ℝ≥0∞) (accepted : Weight α) :
    (fun s => ∑' n, exitLeft q accepted n s) = jointLeft q accepted := by
  classical
  funext s
  rw [tsum_eq_zero_add' ENNReal.summable]
  simp only [exitLeft, Pi.zero_apply, zero_add, Pi.smul_apply, smul_eq_mul]
  rcases s with ⟨n, _ | a⟩
  · simp [pushforward, Weight.bind, Weight.pure, jointLeft]
  · rw [tsum_eq_single n]
    · simp [pushforward, Weight.bind, Weight.pure, jointLeft]
    · intro m hm
      simp [pushforward, Weight.bind, Weight.pure, Ne.symm hm]

lemma sum_exitRight (q : ℝ≥0∞) (accepted : Weight α) :
    (fun s => ∑' n, exitRight q accepted n s) = jointRight q accepted := by
  classical
  funext s
  rw [tsum_eq_zero_add' ENNReal.summable]
  simp only [exitRight, Pi.zero_apply, zero_add, Pi.smul_apply, smul_eq_mul]
  rcases s with n | ⟨n, a⟩
  · simp [pushforward, Weight.bind, Weight.pure, jointRight]
  · rw [tsum_eq_single n]
    · simp [pushforward, Weight.bind, Weight.pure, jointRight]
    · intro m hm
      simp [pushforward, Weight.bind, Weight.pure, Ne.symm hm]

/-- The convergence obligation is a calculation on fresh exit layers, not on a loop. -/
lemma exits_converge (q : ℝ≥0∞) (accepted : Weight α) :
    SumConverges (exited q accepted)
      (exactly (jointLeft q accepted) (jointRight q accepted)) := by
  change SumConverges (fun n => exactly (exitLeft q accepted n) (exitRight q accepted n)) _
  simpa only [Weight.osum_eq_tsum, sum_exitLeft, sum_exitRight] using
    SumConverges.exactly (exitLeft q accepted) (exitRight q accepted)

/-- The unbounded contract follows exclusively from local body and convergence premises. -/
theorem loop_contract (q : ℝ≥0∞) (accepted : Weight α) :
    quadSem (fun μ => Weight.bind μ (loopSem leftGuard (leftStep q accepted)))
      (fun ν => Weight.bind ν (loopSem rightGuard (rightStep q accepted)))
      (oplus (active q 0) (exited q accepted 0))
      (exactly (jointLeft q accepted) (jointRight q accepted)) :=
  quad_while_fam leftGuard rightGuard (leftStep q accepted) (rightStep q accepted)
    (fun n μ ν h => ⟨(supportedIn_iff _ _).mpr (active_guard q n μ ν h).1,
      (supportedIn_iff _ _).mpr (active_guard q n μ ν h).2⟩)
    (fun n μ ν h => ⟨(supportedIn_iff _ _).mpr (exited_guard q accepted n μ ν h).1,
      (supportedIn_iff _ _).mpr (exited_guard q accepted n μ ν h).2⟩)
    (step_contract q accepted) (exits_converge q accepted)

/-- The actual loops produce the full geometric/accepted-value joint law. -/
theorem runs_eq_joint (q : ℝ≥0∞) (accepted : Weight α) :
    leftRun q accepted = jointLeft q accepted ∧
      rightRun q accepted = jointRight q accepted := by
  have hinit : oplus (active q 0) (exited q accepted 0)
      (Weight.pure (0, none)) (Weight.pure (.inl 0)) := by
    have h := oplus_intro
      (exactly_self (activeLeft (α := α) q 0) (activeRight (α := α) q 0))
      (exactly_self (exitLeft q accepted 0) (exitRight q accepted 0))
    simpa only [active, exited, activeLeft, activeRight, exitLeft, exitRight,
      pow_zero, one_smul, add_zero] using h
  exact (by simpa only [Weight.pure_bind, leftRun, rightRun, exactly] using
    loop_contract q accepted _ _ hinit)

theorem leftRun_return (q : ℝ≥0∞) (accepted : Weight α) (n : Nat) (a : α) :
    leftRun q accepted (n, some a) = q ^ n * accepted a :=
  congrFun (runs_eq_joint q accepted).1 (n, some a)

theorem rightRun_return (q : ℝ≥0∞) (accepted : Weight α) (n : Nat) (a : α) :
    rightRun q accepted (.inr (n, a)) = q ^ n * accepted a :=
  congrFun (runs_eq_joint q accepted).2 (.inr (n, a))

lemma jointLeft_mass (q : ℝ≥0∞) (accepted : Weight α) :
    Weight.mass (jointLeft q accepted) = (1 - q)⁻¹ * Weight.mass accepted := by
  rw [← sum_exitLeft]
  change (∑' s, ∑' n, exitLeft q accepted n s) = _
  rw [ENNReal.tsum_comm, tsum_eq_zero_add' ENNReal.summable]
  simp only [exitLeft, Pi.zero_apply, tsum_zero, zero_add]
  change (∑' n, Weight.mass (q ^ n • pushforward (fun a => (n, some a)) accepted)) = _
  simp only [Weight.mass_smul, mass_pushforward]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]

lemma jointRight_mass (q : ℝ≥0∞) (accepted : Weight α) :
    Weight.mass (jointRight q accepted) = (1 - q)⁻¹ * Weight.mass accepted := by
  rw [← sum_exitRight]
  change (∑' s, ∑' n, exitRight q accepted n s) = _
  rw [ENNReal.tsum_comm, tsum_eq_zero_add' ENNReal.summable]
  simp only [exitRight, Pi.zero_apply, tsum_zero, zero_add]
  change (∑' n, Weight.mass (q ^ n •
    pushforward (fun a => Sum.inr (n, a) : α → RightState α) accepted)) = _
  simp only [Weight.mass_smul, mass_pushforward]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]

/-- Positive acceptance makes both actual loops terminate with total mass one. -/
theorem runs_probability (q : ℝ≥0∞) (accepted : Weight α)
    (hnorm : q + Weight.mass accepted = 1) (hpos : 0 < Weight.mass accepted) :
    Weight.IsProbability (leftRun q accepted) ∧
      Weight.IsProbability (rightRun q accepted) := by
  have hq : q ≤ 1 := by simpa only [hnorm] using le_self_add (a := q) (b := Weight.mass accepted)
  have ha : Weight.mass accepted ≤ 1 := by
    calc
      Weight.mass accepted ≤ q + Weight.mass accepted := le_add_self
      _ = 1 := hnorm
  have hcomp : 1 - q = Weight.mass accepted :=
    ENNReal.sub_eq_of_eq_add (ne_of_lt (hq.trans_lt ENNReal.one_lt_top))
      (by simpa only [add_comm] using hnorm.symm)
  have hsum : (1 - q)⁻¹ * Weight.mass accepted = 1 := by
    rw [hcomp]
    exact ENNReal.inv_mul_cancel hpos.ne' (ne_of_lt (ha.trans_lt ENNReal.one_lt_top))
  rw [(runs_eq_joint q accepted).1, (runs_eq_joint q accepted).2]
  exact ⟨(jointLeft_mass q accepted).trans hsum, (jointRight_mass q accepted).trans hsum⟩

/-- One contract retains the full joint count/value laws and termination mass.
The count is failed proposals; the terminating proposal count is one greater. -/
theorem rejection_contract (q : ℝ≥0∞) (accepted : Weight α)
    (hnorm : q + Weight.mass accepted = 1) (hpos : 0 < Weight.mass accepted) :
    exactly (jointLeft q accepted) (jointRight q accepted)
        (leftRun q accepted) (rightRun q accepted) ∧
      massEq 1 1 (leftRun q accepted) (rightRun q accepted) :=
  ⟨runs_eq_joint q accepted, runs_probability q accepted hnorm hpos⟩

/-- Zero acceptance contributes no terminal layer, even when every body has mass one. -/
theorem runs_zero_acceptance (q : ℝ≥0∞) :
    leftRun q (0 : Weight α) = 0 ∧ rightRun q (0 : Weight α) = 0 := by
  rw [(runs_eq_joint q 0).1, (runs_eq_joint q 0).2]
  constructor
  · funext s
    rcases s with ⟨n, _ | a⟩ <;> simp [jointLeft]
  · funext s
    rcases s with n | ⟨n, a⟩ <;> simp [jointRight]

end
end RelOL.Prob.OutcomeLoops.Rejection

/-!
## Rejection sampling with a local expected-work potential

The potential is the reciprocal acceptance probability while a proposal is still
needed, and zero after returning. The body preserves this budget after paying one
unit. The expected-cost and termination rules therefore establish the work bound
and almost-sure termination directly from a local trial contract. In particular,
termination here does not use the geometric-series termination proof above.

The quantitative outcome-loop rule consumes the local outcome-family premises
above and the potential inequalities together. Sequencing a
priced reporting operation then consumes a nonzero intermediate budget while
retaining the count/value joint law. A zero-acceptance example makes the semantic
boundary explicit: the output law is zero but actual expected work is infinite.
-/

namespace RelOL.Prob.OutcomeLoops.Rejection

open scoped ENNReal

variable {α : Type}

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
    (fun n μ ν h => ⟨(supportedIn_iff _ _).mpr (active_guard q n μ ν h).1,
      (supportedIn_iff _ _).mpr (active_guard q n μ ν h).2⟩)
    (fun n μ ν h => ⟨(supportedIn_iff _ _).mpr (exited_guard q accepted n μ ν h).1,
      (supportedIn_iff _ _).mpr (exited_guard q accepted n μ ν h).2⟩)
    (step_contract q accepted)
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
    (fun n μ ν h => ⟨(supportedIn_iff _ _).mpr (active_guard q n μ ν h).1,
      (supportedIn_iff _ _).mpr (active_guard q n μ ν h).2⟩)
    (fun n μ ν h => ⟨(supportedIn_iff _ _).mpr (exited_guard q accepted n μ ν h).1,
      (supportedIn_iff _ _).mpr (exited_guard q accepted n μ ν h).2⟩)
    (step_contract q accepted)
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
def report {σ : Type} (fee : ℝ≥0∞) : CostedKernel σ σ :=
  ⟨Weight.pure, fun _ => fee⟩

theorem report_contract (Q : RAssn (LeftState α) (RightState α)) (fee : ℝ≥0∞) :
    CostQuad Q (report fee) (report fee) Q
      (fun _ => fee) (fun _ => fee) (fun _ => 0) (fun _ => 0) := by
  apply CostQuad.of_pointwise
  · intro μ ν h
    simpa only [report, Weight.outcome_bind, Weight.bind_pure] using h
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
  · simpa only [CostedKernel.loop, leftTrial, rightTrial, Weight.outcome_bind, Weight.pure_bind,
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
