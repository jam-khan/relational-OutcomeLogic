import RelationalOutcomeLogic.Prob.Logic.OutcomeLoop
import RelationalOutcomeLogic.Prob.Coupling.Observation
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Rejection sampling through an outcome-family loop rule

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
variable {α : Type*}
noncomputable section

abbrev LeftState (α : Type*) := Nat × Option α
abbrev RightState (α : Type*) := Nat ⊕ (Nat × α)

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
  simpa only [sum_exitLeft, sum_exitRight] using
    SumConverges.exactly (exitLeft q accepted) (exitRight q accepted)

/-- The unbounded contract follows exclusively from local body and convergence premises. -/
theorem loop_contract (q : ℝ≥0∞) (accepted : Weight α) :
    quadSem (fun μ => Weight.bind μ (loopSem leftGuard (leftStep q accepted)))
      (fun ν => Weight.bind ν (loopSem rightGuard (rightStep q accepted)))
      (oplus (active q 0) (exited q accepted 0))
      (exactly (jointLeft q accepted) (jointRight q accepted)) :=
  quadSem_while_fam leftGuard rightGuard (leftStep q accepted) (rightStep q accepted)
    (active_guard q) (exited_guard q accepted) (step_contract q accepted)
    (exits_converge q accepted)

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
