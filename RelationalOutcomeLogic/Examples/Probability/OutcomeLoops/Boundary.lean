import RelationalOutcomeLogic.Prob.Logic.OutcomeLoop
import Mathlib.Tactic.NormNum

/-!
# Boundaries of the outcome-family loop rule

Different termination stages can reach the same state: their weights must be
added, not combined by a pointwise supremum. A separate always-active example
shows that lossless local bodies do not supply a termination guarantee.
-/

namespace RelOL.Prob.OutcomeLoops.Boundary

open scoped ENNReal

noncomputable section

/-- From state two, exit immediately or take one last active step, equally
likely. Every other state goes directly to the exit state zero. -/
def body (s : ℕ) : Weight ℕ :=
  if s = 2 then (2 : ℝ≥0∞)⁻¹ • Weight.pure 1 + (2 : ℝ≥0∞)⁻¹ • Weight.pure 0
  else Weight.pure 0

def active : ℕ → Weight ℕ
  | 0 => Weight.pure 2
  | 1 => (2 : ℝ≥0∞)⁻¹ • Weight.pure 1
  | _ + 2 => 0

def exits : ℕ → Weight ℕ
  | 0 => 0
  | 1 => (2 : ℝ≥0∞)⁻¹ • Weight.pure 0
  | 2 => (2 : ℝ≥0∞)⁻¹ • Weight.pure 0
  | _ + 3 => 0

private theorem active_support (n a : ℕ) (ha : a ∈ Weight.support (active n)) :
    a ≠ 0 := by
  rcases n with _ | (_ | n)
  · have : a = 2 := by simpa [active, Weight.support_pure] using ha
    simp [this]
  · have : a = 1 := by simpa [active, Weight.support_pure] using ha
    simp [this]
  · simp [active] at ha

private theorem exits_support (n a : ℕ) (ha : a ∈ Weight.support (exits n)) :
    ¬a ≠ 0 := by
  rcases n with _ | (_ | (_ | n))
  · simp [exits] at ha
  · simpa [exits, Weight.support_pure] using ha
  · simpa [exits, Weight.support_pure] using ha
  · simp [exits] at ha

/-- This is the complete one-iteration obligation consumed by the loop rule. -/
theorem body_split (n : ℕ) :
    Weight.bind (active n) body = active (n + 1) + exits (n + 1) := by
  rcases n with _ | (_ | n) <;>
    simp [active, exits, body, Weight.smul_bind]

/-- Two different exit times contribute to the very same terminal state. -/
theorem overlapping_exits :
    exits 1 0 = (2 : ℝ≥0∞)⁻¹ ∧ exits 2 0 = (2 : ℝ≥0∞)⁻¹ := by
  norm_num [exits, Weight.pure_apply]

theorem sum_exits : (fun a => ∑' n, exits n a) = Weight.pure 0 := by
  funext a
  rw [tsum_eq_zero_add' ENNReal.summable, tsum_eq_zero_add' ENNReal.summable,
    tsum_eq_zero_add' ENNReal.summable]
  simp only [exits, Pi.zero_apply, tsum_zero, zero_add, add_zero, Pi.smul_apply,
    smul_eq_mul, ← add_mul]
  norm_num [ENNReal.inv_two_add_inv_two]

/-- A supremum of the fresh pieces loses half the terminating mass. -/
theorem sup_exits_at_zero : (⨆ n, exits n 0) = (2 : ℝ≥0∞)⁻¹ := by
  apply le_antisymm
  · apply iSup_le
    intro n
    rcases n with _ | (_ | (_ | n)) <;> norm_num [exits, Weight.pure_apply]
  · exact le_iSup_of_le 1 (by norm_num [exits, Weight.pure_apply])

theorem sup_exits_ne_sum : (⨆ n, exits n) ≠ (fun a => ∑' n, exits n a) := by
  intro h
  have hz := congrFun h 0
  rw [show (∑' n, exits n 0) = Weight.pure 0 0 from congrFun sum_exits 0] at hz
  simp only [iSup_apply, sup_exits_at_zero] at hz
  norm_num [Weight.pure_apply] at hz

/-- The terminal law is derived from local splitting and additive convergence,
without a direct unfolding or induction on the global loop semantics. -/
theorem overlapping_quad :
    quadSem (fun μ => Weight.bind μ (loopSem (fun a : ℕ => a ≠ 0) body))
      (fun ν => Weight.bind ν (loopSem (fun a : ℕ => a ≠ 0) body))
      (exactly (Weight.pure 2) (Weight.pure 2))
      (exactly (Weight.pure 0) (Weight.pure 0)) := by
  have hloop := quadSem_while_fam (fun a : ℕ => a ≠ 0) (fun a : ℕ => a ≠ 0)
    body body (φ := fun n => exactly (active n) (active n))
    (ψ := fun n => exactly (exits n) (exits n))
    (by rintro n μ ν ⟨rfl, rfl⟩; exact ⟨active_support n, active_support n⟩)
    (by rintro n μ ν ⟨rfl, rfl⟩; exact ⟨exits_support n, exits_support n⟩)
    (by
      rintro n μ ν ⟨rfl, rfl⟩
      dsimp only
      rw [body_split]
      exact oplus_intro (exactly_self _ _) (exactly_self _ _))
    (show SumConverges (fun n => exactly (exits n) (exits n))
        (exactly (Weight.pure 0) (Weight.pure 0)) from by
      simpa only [sum_exits] using SumConverges.exactly exits exits)
  rintro μ ν ⟨rfl, rfl⟩
  apply hloop
  simpa only [active, exits, add_zero] using
    oplus_intro (exactly_self (active 0) (active 0))
      (exactly_self (exits 0) (exits 0))

/-- A lossless body can stay active forever. -/
theorem self_body_probability (s : Unit) : Weight.IsProbability (Weight.pure s) :=
  Weight.isProbability_pure s

/-- The family rule correctly yields no terminating outcomes for an always-active
lossless self-loop. Its convergence premise supplies no probability-one claim. -/
theorem self_loop_quad :
    quadSem (fun μ => Weight.bind μ (loopSem (fun _ : Unit => True) Weight.pure))
      (fun ν => Weight.bind ν (loopSem (fun _ : Unit => True) Weight.pure))
      (exactly (Weight.pure ()) (Weight.pure ())) (exactly 0 0) := by
  have hloop := quadSem_while_fam (fun _ : Unit => True) (fun _ : Unit => True)
    Weight.pure Weight.pure
    (φ := fun _ => exactly (Weight.pure ()) (Weight.pure ()))
    (ψ := fun _ => exactly 0 0)
    (fun _ _ _ _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩)
    (by rintro n μ ν ⟨rfl, rfl⟩; simp)
    (by
      rintro n μ ν ⟨rfl, rfl⟩
      simpa only [Weight.bind_pure, add_zero] using
        oplus_intro (exactly_self (Weight.pure ()) (Weight.pure ()))
          (exactly_self (0 : Weight Unit) (0 : Weight Unit)))
    (show SumConverges (fun _ : ℕ => exactly (0 : Weight Unit) (0 : Weight Unit))
        (exactly 0 0) from by
      simpa only [Pi.zero_apply, tsum_zero, Pi.zero_def] using
        SumConverges.exactly (fun _ => (0 : Weight Unit)) (fun _ => (0 : Weight Unit)))
  rintro μ ν ⟨rfl, rfl⟩
  apply hloop
  simpa only [add_zero] using
    oplus_intro (exactly_self (Weight.pure ()) (Weight.pure ()))
      (exactly_self (0 : Weight Unit) (0 : Weight Unit))

/-- The left program remains active only before its first assignment. -/
def leftActive (n : ℕ) : Weight Bool :=
  if n = 0 then Weight.pure true else 0

/-- The assignment contributes its whole terminating weight at stage one. -/
def leftExits (n : ℕ) : Weight Bool :=
  if n = 1 then Weight.pure false else 0

/-- Both loop bodies are lossless, yet only the left loop terminates. This
instantiates the command-language family rule with a postcondition that no
exact coupling can satisfy: the two terminal masses are one and zero. -/
theorem unequal_termination_quad :
    quad (exactly (Weight.pure true) (Weight.pure true))
      (.while (fun b : Bool => b = true) (.assign (fun _ => false)))
      (.while (fun b : Bool => b = true) .skip)
      (massEq 1 0) := by
  classical
  have hconv : SumConverges (fun n => exactly (leftExits n) (0 : Weight Bool))
      (massEq 1 0) := by
    refine SumConverges.weaken (Q' := massEq 1 0)
      (SumConverges.exactly leftExits (fun _ => (0 : Weight Bool))) ?_
    rintro μ ν ⟨rfl, rfl⟩
    simp [massEq, Weight.mass, leftExits, ite_apply, Weight.pure_apply]
  have hloop := quad_while_fam (fun b : Bool => b = true) (fun b : Bool => b = true)
    (c := .assign (fun _ => false)) (d := .skip)
    (φ := fun n => exactly (leftActive n) (Weight.pure true))
    (ψ := fun n => exactly (leftExits n) (0 : Weight Bool))
    (by
      rintro n μ ν ⟨rfl, rfl⟩
      constructor
      · intro a ha
        by_cases hn : n = 0
        · simpa [leftActive, hn, Weight.support_pure] using ha
        · simp [leftActive, hn] at ha
      · intro b hb
        simpa [Weight.support_pure] using hb)
    (by
      rintro n μ ν ⟨rfl, rfl⟩
      constructor
      · intro a ha
        by_cases hn : n = 1
        · have : a = false := by simpa [leftExits, hn, Weight.support_pure] using ha
          simp [this]
        · simp [leftExits, hn] at ha
      · simp)
    (by
      intro n
      rintro μ ν ⟨rfl, rfl⟩
      by_cases hn : n = 0
      · subst n
        simpa [leftActive, leftExits] using
          oplus_intro (exactly_self (leftActive 1) (Weight.pure true))
            (exactly_self (leftExits 1) (0 : Weight Bool))
      · simpa [leftActive, leftExits, hn] using
          oplus_intro (exactly_self (leftActive (n + 1)) (Weight.pure true))
            (exactly_self (leftExits (n + 1)) (0 : Weight Bool)))
    hconv
  rintro μ ν ⟨rfl, rfl⟩
  apply hloop
  simpa [leftActive, leftExits] using
    oplus_intro (exactly_self (leftActive 0) (Weight.pure true))
      (exactly_self (leftExits 0) (0 : Weight Bool))

/-- The unequal-mass contract is beyond every exact-coupling postcondition,
regardless of the chosen state relation. -/
theorem unequal_termination_no_coupling (R : Bool → Bool → Prop) :
    ¬couple R
      (sem (.while (fun b : Bool => b = true) (.assign (fun _ => false))) true)
      (sem (.while (fun b : Bool => b = true) .skip) true) := by
  intro h
  have hm := unequal_termination_quad _ _
    (exactly_self (Weight.pure true) (Weight.pure true))
  simp only [semLift_pure, massEq] at hm
  have heq := h.mass_eq
  rw [hm.1, hm.2] at heq
  exact one_ne_zero heq

end

end RelOL.Prob.OutcomeLoops.Boundary
