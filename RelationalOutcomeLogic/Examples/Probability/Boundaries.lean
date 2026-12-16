import RelationalOutcomeLogic.Prob.Cost
import RelationalOutcomeLogic.Tactics
import Mathlib.Tactic.NormNum

/-!
# Boundaries

One counterexample for each side condition of the weighted model and the loop
rules.
-/

/-!
## Boundaries of the weighted model

These counterexamples explain why the generic execution model does not assume
set-specific laws. They use two finite states and exact arithmetic.
-/

namespace RelOL.Weight

open scoped ENNReal

/-- Copying a unit outcome doubles its mass; addition is not idempotent. -/
theorem pure_add_self_ne : (pure () : Weight Unit) + pure () ≠ pure () := by
  intro h
  have hm := congrArg mass h
  norm_num [mass_add, mass_pure] at hm

/-- Total addition belongs to raw weights, not to the subprobability subset. -/
theorem subprob_add_not_closed :
    ∃ μ ν : Weight Unit, IsSubprob μ ∧ IsSubprob ν ∧ ¬ IsSubprob (μ + ν) := by
  refine ⟨pure (), pure (), ?_, ?_, ?_⟩ <;>
    norm_num [IsSubprob, mass_add, mass_pure]

/-- Incomparable Dirac weights show why mass continuity requires an increasing family. -/
theorem mass_sup_ne_sup_mass :
    mass (pure false ⊔ pure true : Weight Bool) ≠
      mass (pure false : Weight Bool) ⊔ mass (pure true : Weight Bool) := by
  norm_num [mass, pure, tsum_fintype, Pi.sup_apply]

/-- Subprobabilities are not closed under arbitrary pointwise binary suprema. -/
theorem subprob_sup_not_closed :
    IsSubprob (pure false) ∧ IsSubprob (pure true) ∧
      ¬ IsSubprob (pure false ⊔ pure true) := by
  norm_num [IsSubprob, mass, pure, tsum_fintype, Pi.sup_apply]

/-- A continuation merging two states refutes arbitrary-supremum preservation by bind. -/
theorem bind_sup_ne_sup_bind :
    bind (pure false ⊔ pure true : Weight Bool) (fun _ => (pure () : Weight Unit)) ≠
      bind (pure false) (fun _ => pure ()) ⊔ bind (pure true) (fun _ => pure ()) := by
  intro h
  have hx := congrFun h ()
  norm_num [bind, pure, tsum_fintype, Pi.sup_apply] at hx

end RelOL.Weight

/-!
## Boundaries of the outcome-family loop rule

Different termination stages can reach the same state: their weights must be
added, not combined by a pointwise supremum. A separate always-active example
shows that lossless local bodies do not supply a termination guarantee.
-/

namespace RelOL.Prob.OutcomeLoops.Boundary

open scoped ENNReal

noncomputable section

/-- Unit mass survives an increasing limit. Repeating the same unit exit
at every step gives infinite total mass, so sum closure would be unsound. -/
theorem unit_mass_limit_only :
    Generic.Admissible (massEq 1 1 : RAssn Unit Unit) ∧
      ¬ Generic.SumClosed (massEq 1 1 : RAssn Unit Unit) := by
  refine ⟨inferInstance, fun h => ?_⟩
  let e : ℕ → Weight Unit := fun _ => Weight.pure ()
  have one (n : ℕ) : massEq 1 1 (e n) (e n) := ⟨Weight.mass_pure _, Weight.mass_pure _⟩
  have total := (SumConverges.massEq (fun _ => 1) (fun _ => 1) e e one).1
  rw [ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero] at total
  exact ENNReal.one_ne_top ((h.converges e e one).1.symm.trans total)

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
  have hloop := quad_while_fam (fun a : ℕ => a ≠ 0) (fun a : ℕ => a ≠ 0)
    body body (φ := fun n => exactly (active n) (active n))
    (ψ := fun n => exactly (exits n) (exits n))
    (by
      rintro n μ ν ⟨rfl, rfl⟩
      exact ⟨(supportedIn_iff _ _).mpr (active_support n),
        (supportedIn_iff _ _).mpr (active_support n)⟩)
    (by
      rintro n μ ν ⟨rfl, rfl⟩
      exact ⟨(supportedIn_iff _ _).mpr (exits_support n),
        (supportedIn_iff _ _).mpr (exits_support n)⟩)
    (by
      rintro n μ ν ⟨rfl, rfl⟩
      change oplus _ _ (Weight.bind (active n) body) (Weight.bind (active n) body)
      rw [body_split]
      exact oplus_intro (exactly_self _ _) (exactly_self _ _))
    (show SumConverges (fun n => exactly (exits n) (exits n))
        (exactly (Weight.pure 0) (Weight.pure 0)) from by
      simpa only [Weight.osum_eq_tsum, sum_exits] using SumConverges.exactly exits exits)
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
    quad (exactly (Weight.pure ()) (Weight.pure ()))
      (loopSem (fun _ : Unit => True) (Weight.pure : Unit → Weight Unit))
      (loopSem (fun _ : Unit => True) (Weight.pure : Unit → Weight Unit)) (exactly 0 0) := by
  have hloop := quad_while_fam (fun _ : Unit => True) (fun _ : Unit => True)
    (Weight.pure : Unit → Weight Unit) Weight.pure
    (φ := fun _ => exactly (Weight.pure ()) (Weight.pure ()))
    (ψ := fun _ => exactly 0 0)
    (fun _ _ _ _ => ⟨(supportedIn_iff _ _).mpr fun _ _ => trivial,
      (supportedIn_iff _ _).mpr fun _ _ => trivial⟩)
    (by
      rintro n μ ν ⟨rfl, rfl⟩
      exact ⟨(supportedIn_iff _ _).mpr (by simp), (supportedIn_iff _ _).mpr (by simp)⟩)
    (by
      rintro n μ ν ⟨rfl, rfl⟩
      simpa only [Weight.outcome_bind, Weight.bind_pure, add_zero] using
        oplus_intro (exactly_self (Weight.pure ()) (Weight.pure ()))
          (exactly_self (0 : Weight Unit) (0 : Weight Unit)))
    (show SumConverges (fun _ : ℕ => exactly (0 : Weight Unit) (0 : Weight Unit))
        (exactly 0 0) from by rol_converges)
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
      (sem (.while (fun b : Bool => b = true) (.assign fun _ => false) : Cmd Bool))
      (sem (.while (fun b : Bool => b = true) .skip : Cmd Bool))
      (massEq 1 0) := by
  classical
  have hconv : SumConverges (fun n => exactly (leftExits n) (0 : Weight Bool))
      (massEq 1 0) := by
    rol_converges
    simp [Weight.osum_eq_tsum, massEq, Weight.mass, leftExits, ite_apply, Weight.pure_apply]
  have hloop := quad_while_fam (fun b : Bool => b = true) (fun b : Bool => b = true)
    (sem (.assign fun _ => false : Cmd Bool)) (sem (.skip : Cmd Bool))
    (φ := fun n => exactly (leftActive n) (Weight.pure true))
    (ψ := fun n => exactly (leftExits n) (0 : Weight Bool))
    (by
      rintro n μ ν ⟨rfl, rfl⟩
      refine ⟨(supportedIn_iff _ _).mpr ?_, (supportedIn_iff _ _).mpr ?_⟩
      · intro a ha
        by_cases hn : n = 0
        · simpa [leftActive, hn, Weight.support_pure] using ha
        · simp [leftActive, hn] at ha
      · intro b hb
        simpa [Weight.support_pure] using hb)
    (by
      rintro n μ ν ⟨rfl, rfl⟩
      refine ⟨(supportedIn_iff _ _).mpr ?_, (supportedIn_iff _ _).mpr ?_⟩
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
        simpa [Weight.outcome_bind, leftActive, leftExits] using
          oplus_intro (exactly_self (leftActive 1) (Weight.pure true))
            (exactly_self (leftExits 1) (0 : Weight Bool))
      · simpa [Weight.outcome_bind, leftActive, leftExits, hn] using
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
      (sem (.while (fun b : Bool => b = true) (.assign fun _ => false) : Cmd Bool) true)
      (sem (.while (fun b : Bool => b = true) .skip : Cmd Bool) true) := by
  intro h
  have hm := unequal_termination_quad _ _
    (exactly_self (Weight.pure true) (Weight.pure true))
  simp only [Weight.outcome_bind, Weight.pure_bind, massEq] at hm
  have heq := h.mass_eq
  rw [hm.1, hm.2] at heq
  exact one_ne_zero heq

end

end RelOL.Prob.OutcomeLoops.Boundary

/-!
## Expected-cost composition and termination boundaries

These examples check mass-sensitive sequencing and explain both hypotheses of
the termination rule: normalized body transitions and a positive per-step charge.
-/

namespace RelOL.Prob.OutcomeLoops.CostBoundary

open scoped ENNReal

noncomputable section

/-- A transition that drops every execution spends one unit, yet never exits.
Finite cost alone cannot prove termination for a mass-losing body. -/
theorem discarded_execution :
    costSem (fun _ : Unit => True) (fun _ => 0) (fun _ => 1) (fun _ => 0) () = 1 ∧
      loopSem (fun _ : Unit => True) (fun _ => (0 : Weight Unit)) () = 0 := by
  constructor
  · rw [costSem_pos trivial, Weight.expectation_zero, add_zero]
  · exact congrFun (loopSem_true (fun _ : Unit => (0 : Weight Unit))) ()

/-- Free iterations do not establish a runtime bound: a normalized diverging
loop can have zero cost under that choice of instrumentation. -/
theorem free_divergence :
    costSem (fun _ : Unit => True) Weight.pure (fun _ => 0) (fun _ => 0) () = 0 ∧
      loopSem (fun _ : Unit => True) (Weight.pure : Unit → Weight Unit) () = 0 := by
  constructor
  · exact congrFun (costSem_zero_zero _ _) ()
  · exact congrFun (loopSem_true (Weight.pure : Unit → Weight Unit)) ()

/-- Spend one unit and return with weight one half. The missing mass can model
an unsuccessful operation which does not invoke its continuation. -/
def halfReturn : CostedKernel Unit Unit :=
  ⟨fun _ => (2 : ℝ≥0∞)⁻¹ • Weight.pure (), fun _ => 1⟩

/-- A returning continuation priced at two units. -/
def finish : CostedKernel Unit Unit := ⟨Weight.pure, fun _ => 2⟩

def initial : RAssn Unit Unit := exactly (Weight.pure ()) (Weight.pure ())

def returned : RAssn Unit Unit :=
  exactly ((2 : ℝ≥0∞)⁻¹ • Weight.pure ()) ((2 : ℝ≥0∞)⁻¹ • Weight.pure ())

private theorem half_two : (2 : ℝ≥0∞)⁻¹ * 2 = 1 :=
  ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- The expected budget is two: one now, plus two with weight one half.
`CostQuad.seq` transports the half-mass outcome assertion and intermediate
potential without imposing normalization on the intermediate outcomes. -/
theorem partial_return_seq_contract :
    CostQuad initial (halfReturn.seq finish) (halfReturn.seq finish) returned
      (fun _ => 2) (fun _ => 2) (fun _ => 0) (fun _ => 0) := by
  have hfirst : CostQuad initial halfReturn halfReturn returned
      (fun _ => 2) (fun _ => 2) (fun _ => 2) (fun _ => 2) := by
    apply CostQuad.of_pointwise
    · rintro μ ν ⟨rfl, rfl⟩
      exact ⟨Weight.pure_bind _ _, Weight.pure_bind _ _⟩
    · intro s
      norm_num [CostedKernel.wp, halfReturn, Weight.expectation_smul,
        Weight.expectation_pure, half_two]
    · intro s
      norm_num [CostedKernel.wp, halfReturn, Weight.expectation_smul,
        Weight.expectation_pure, half_two]
  have hlast : CostQuad returned finish finish returned
      (fun _ => 2) (fun _ => 2) (fun _ => 0) (fun _ => 0) := by
    apply CostQuad.of_pointwise
    · intro μ ν h
      simpa only [finish, Weight.outcome_bind, Weight.bind_pure] using h
    · intro s; simp [CostedKernel.wp, finish]
    · intro s; simp [CostedKernel.wp, finish]
  exact hfirst.seq hlast

/-- The composition's concrete expected cost agrees with that budget. -/
theorem partial_return_seq_cost : (halfReturn.seq finish).cost () = 2 := by
  norm_num [CostedKernel.seq, halfReturn, finish,
    Weight.expectation_smul, Weight.expectation_pure, half_two]

end

end RelOL.Prob.OutcomeLoops.CostBoundary

/-!
## Why asynchronous observations need progress and boundedness

Two small counterexamples justify the side conditions of asynchronous
reconstruction. A normalized silent self-loop never reaches its exit. Separately,
an almost-surely terminating phase can preserve an unbounded observer locally
while losing its entire observed mass at the limit. The latter has expected
duration at most two, so finite expected duration alone does not repair the issue.
-/

namespace RelOL.Prob.AsyncReconstruction.Boundary

open scoped ENNReal

noncomputable section

/-- A normalized silent step can preserve a normalized observation forever. -/
theorem stalled_observation_step :
    Weight.bind (Weight.pure ()) (fun _ : Unit => Weight.pure ()) =
      (Weight.pure () : Weight Unit) :=
  Weight.pure_bind _ _

/-- With no progress condition the full execution loses its observation. -/
theorem stalled_observation_lost :
    Weight.bind (loopSem (fun _ : Unit => True) (Weight.pure : Unit → Weight Unit) ())
      (fun _ : Unit => Weight.pure ()) ≠ Weight.pure () := by
  simp only [loopSem_true, Pi.zero_apply, Weight.zero_bind]
  intro h
  have hm := congrArg Weight.mass h
  simp only [Weight.mass_zero, Weight.mass_pure] at hm
  exact zero_ne_one hm

/-- Stop with probability one half; otherwise double the current capital. -/
def doublingStep (n : Nat) : Weight Nat :=
  (2 : ℝ≥0∞)⁻¹ • Weight.pure 0 + (2 : ℝ≥0∞)⁻¹ • Weight.pure (2 * n)

def doublingGuard (n : Nat) : Prop := n ≠ 0

/-- Expected remaining iterations, not the unbounded capital observation. -/
def doublingPotential (n : Nat) : ℝ≥0∞ := if n = 0 then 0 else 2

/-- The observer's total mass is the current capital, hence is unbounded. -/
def capitalObservation (n : Nat) : Weight Unit := (n : ℝ≥0∞) • Weight.pure ()

private theorem half_mul_two : (2 : ℝ≥0∞)⁻¹ * 2 = 1 :=
  ENNReal.inv_mul_cancel (by norm_num) (by simp)

theorem doublingStep_probability (n : Nat) : Weight.IsProbability (doublingStep n) := by
  simp only [Weight.IsProbability, doublingStep, Weight.mass_add, Weight.mass_smul,
    Weight.mass_pure, mul_one]
  exact ENNReal.inv_two_add_inv_two

/-- The local expected-time budget is exactly preserved at every active state. -/
theorem doublingPotential_step (n : Nat) (hn : doublingGuard n) :
    1 + Weight.expectation (doublingStep n) doublingPotential = doublingPotential n := by
  have hn0 : n ≠ 0 := hn
  have hdouble : 2 * n ≠ 0 := Nat.mul_ne_zero (by decide) hn0
  simp [doublingStep, Weight.expectation_add, Weight.expectation_smul,
    doublingPotential, hn0, hdouble, half_mul_two]
  norm_num

/-- The silent phase has finite expected execution cost, including every
unfinished prefix. -/
theorem doublingPhase_cost_le_two (n : Nat) :
    costSem doublingGuard doublingStep (fun _ => 1) (fun _ => 0) n ≤ 2 := by
  have h := costSem_le_of_potential doublingGuard doublingStep _ _ doublingPotential
    (fun t ht => (doublingPotential_step t ht).le) (fun _ _ => zero_le) n
  exact h.trans (by unfold doublingPotential; split <;> simp)

/-- The potential rule proves almost-sure termination of the doubling phase. -/
theorem doublingPhase_probability (n : Nat) :
    Weight.IsProbability (loopSem doublingGuard doublingStep n) := by
  apply loopSem_probability_of_potential doublingGuard doublingStep doublingStep_probability
    doublingPotential (fun t ht => (doublingPotential_step t ht).le) n
  unfold doublingPotential
  split <;> simp

/-- Capital is locally preserved in expectation, despite its unbounded range. -/
theorem capitalObservation_step (n : Nat) :
    Weight.bind (doublingStep n) capitalObservation = capitalObservation n := by
  simp only [doublingStep, Weight.add_bind, Weight.smul_bind, Weight.pure_bind,
    capitalObservation, Nat.cast_zero, zero_smul, smul_zero, zero_add,
    smul_smul, Nat.cast_mul, Nat.cast_ofNat]
  rw [← mul_assoc, half_mul_two, one_mul]

/-- Every phase exit has zero capital, so the observed terminal law is zero. -/
theorem capitalObservation_at_exit (n : Nat) :
    Weight.bind (loopSem doublingGuard doublingStep n) capitalObservation = 0 := by
  calc
    _ = Weight.bind (loopSem doublingGuard doublingStep n) (fun _ => 0) := by
      apply Weight.bind_congr_on_support
      intro t ht
      have ht0 : t = 0 := by
        by_contra hne
        exact ht (loopSem_apply_eq_zero_of_guard doublingGuard doublingStep n hne)
      simp only [ht0, capitalObservation, Nat.cast_zero, zero_smul]
    _ = 0 := Weight.bind_zero _

/-- Finite expected phase duration and a locally preserved observer do not
suffice for observer preservation. Further control of the observer is required;
normalization is the sufficient condition used by the probabilistic rule. -/
theorem unbounded_observation_lost :
    Weight.bind (loopSem doublingGuard doublingStep 1) capitalObservation ≠
      capitalObservation 1 := by
  rw [capitalObservation_at_exit]
  intro h
  have hm := congrArg Weight.mass h
  simp only [Weight.mass_zero, capitalObservation, Weight.mass_smul,
    Weight.mass_pure, Nat.cast_one, mul_one] at hm
  exact zero_ne_one hm

end

end RelOL.Prob.AsyncReconstruction.Boundary
