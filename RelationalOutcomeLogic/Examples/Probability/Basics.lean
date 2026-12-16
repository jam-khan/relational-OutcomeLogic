import RelationalOutcomeLogic.Subsumption
import RelationalOutcomeLogic.Tactics
import Mathlib.Tactic.NormNum

/-!
# Probabilistic basics

Coin couplings, mass-deficit refutation, retry loops, and examples built from
pRHL-style rules.
-/

/-!
## Probability-sensitive coupling examples

These finite examples exercise exact marginal equality, additive assertion splitting,
and sequencing. Equal supports do not imply equal probabilities. Missing mass is
allowed on both sides, but exact coupling requires the same termination mass.
-/

namespace RelOL.Prob.Examples

open scoped ENNReal

noncomputable section

/-- One half of a unit outcome. -/
def half (b : Bool) : Weight Bool := (1 / 2 : ℝ≥0∞) • Weight.pure b

/-- A fair coin. -/
def fair : Weight Bool := half false + half true

/-- True with probability three quarters. -/
def biased : Weight Bool :=
  (1 / 4 : ℝ≥0∞) • Weight.pure false + (3 / 4 : ℝ≥0∞) • Weight.pure true

theorem fair_isProbability : Weight.IsProbability fair := by
  change Weight.mass fair = 1
  simp only [fair, half, Weight.mass_add, Weight.mass_smul, Weight.mass_pure, mul_one]
  rw [← ENNReal.add_div]
  norm_num only [one_add_one_eq_two]
  exact ENNReal.div_self (by norm_num) (by norm_num)

theorem biased_isProbability : Weight.IsProbability biased := by
  change Weight.mass biased = 1
  simp only [biased, Weight.mass_add, Weight.mass_smul, Weight.mass_pure, mul_one]
  rw [← ENNReal.add_div]
  norm_num only [show (1 + 3 : ℝ≥0∞) = 4 by norm_num]
  exact ENNReal.div_self (by norm_num) (by norm_num)

theorem fair_support : Weight.support fair = Set.univ := by
  ext b
  cases b <;> norm_num [Weight.support, fair, half, biased, Weight.pure]

theorem biased_support : Weight.support biased = Set.univ := by
  ext b
  cases b <;> norm_num [Weight.support, biased, Weight.pure]

theorem same_support : Weight.support fair = Weight.support biased := by
  rw [fair_support, biased_support]

theorem fair_ne_biased : fair ≠ biased := by
  intro h
  have := congrFun h false
  norm_num [fair, half, biased, Weight.pure] at this

theorem fair_equality_coupling : Coupled Eq fair fair := coupled_eq_iff.mpr rfl

/-- Equal supports and equal total mass still do not imply an equality coupling. -/
theorem no_fair_biased_equality_coupling : ¬ Coupled Eq fair biased := by
  simpa only [coupled_eq_iff] using fair_ne_biased

theorem support_coupling_not_enough :
    RelOL.couple Eq (Weight.support fair) (Weight.support biased) ∧
      ¬ Coupled Eq fair biased := by
  refine ⟨?_, no_fair_biased_equality_coupling⟩
  rw [← same_support]
  exact fair_equality_coupling.support_couple

/-- An explicit joint couples opposite coin outcomes. -/
def oppositeJoint : Weight (Bool × Bool) :=
  (1 / 2 : ℝ≥0∞) • Weight.pure (false, true) +
    (1 / 2 : ℝ≥0∞) • Weight.pure (true, false)

theorem oppositeJoint_isCoupling :
    IsCoupling (fun a b : Bool => a = !b) fair fair oppositeJoint := by
  have h₀ := (IsCoupling.pure (R := fun a b : Bool => a = !b)
    (a := false) (b := true) rfl).smul (1 / 2)
  have h₁ := (IsCoupling.pure (R := fun a b : Bool => a = !b)
    (a := true) (b := false) rfl).smul (1 / 2)
  have h : IsCoupling (fun a b : Bool => a = !b)
      (half false + half true) (half true + half false) oppositeJoint := h₀.add h₁
  simpa only [fair, add_comm (half true) (half false)] using h

theorem fair_opposite_coupling : Coupled (fun a b : Bool => a = !b) fair fair :=
  ⟨oppositeJoint, oppositeJoint_isCoupling⟩

/-- Sequencing preserves the exact marginals while negation changes the relation. -/
theorem opposite_then_negate :
    Coupled Eq (Weight.bind fair Weight.pure)
      (Weight.bind fair (fun b => Weight.pure (!b))) := by
  apply fair_opposite_coupling.bind
  intro a b hab
  exact Coupled.pure hab

theorem fair_negation_preserves_weights :
    Weight.bind fair (fun b => Weight.pure (!b)) = fair := by
  simpa only [Weight.bind_pure] using (coupled_eq_iff.mp opposite_then_negate).symm

/-- Each coin branch carries one half of the mass on each side. -/
theorem fair_mass_split :
    oplus (massEq (1 / 2) (1 / 2)) (massEq (1 / 2) (1 / 2)) fair fair := by
  apply oplus_intro <;> constructor <;> simp [half, Weight.mass_smul]

theorem fair_coupled_by_splitting : couple Eq fair fair := by
  apply oplus_couple_same fair fair
  exact oplus_intro (coupled_eq_iff.mpr rfl : couple Eq (half false) (half false))
    (coupled_eq_iff.mpr rfl : couple Eq (half true) (half true))

/-- Two half-weight branches on the left produce a fair coin. The right
command skips once, preserving its entire input weight. -/
theorem fair_choice_left_derivation {β : Type} (ν : Weight β) :
    Generic.Derives (exactly (Weight.pure false) ν)
      (.choice (.act fun _ => half false) (.act fun _ => half true)) .skip
      (exactly fair ν) := by
  apply Generic.Derives.choice_left_exact (u := half false) (v := half true)
  all_goals rol

/-- The additive assertion cannot silently copy a probability distribution. -/
theorem fair_cannot_split_into_two_unit_masses :
    ¬ oplus (massEq 1 1) (massEq 1 1) fair fair := by
  intro h
  have hmass := (oplus_massEq 1 1 1 1 fair fair h).1
  rw [fair_isProbability] at hmass
  norm_num at hmass

/-- Positive but unequal termination probabilities refute every exact relation. -/
theorem no_unequal_termination_coupling (R : Unit → Unit → Prop) :
    ¬ Coupled R (Weight.pure () : Weight Unit) ((1 / 2 : ℝ≥0∞) • Weight.pure ()) := by
  intro h
  have hmass := h.mass_eq
  norm_num [Weight.mass_smul] at hmass
  exact ENNReal.one_half_lt_one.ne' hmass

/-- Exact coupling permits both sides to have no terminating outcomes. -/
theorem joint_divergence_couples (R : Bool → Unit → Prop) :
    Coupled R (0 : Weight Bool) (0 : Weight Unit) := Coupled.zero R

theorem one_sided_divergence_does_not_couple (R : Bool → Unit → Prop) :
    ¬ Coupled R (0 : Weight Bool) (Weight.pure ()) := by
  intro h
  have hmass := h.mass_eq
  norm_num at hmass

/-- The raw coupling algebra also admits infinite weights, without division. -/
theorem infinite_scaling_couples :
    Coupled (fun a b : Bool => a = !b) (∞ • fair) (∞ • fair) :=
  fair_opposite_coupling.smul ∞

end

end RelOL.Prob.Examples

/-!
## Checked quantitative refutation examples

Finite events certify a probability deficit even when both distributions have the
same support and total mass. The final example ties the output certificate to
weighted sampling functions and an explicit input assertion.
-/

namespace RelOL.Prob.CertificateExamples

open scoped ENNReal
open Examples

noncomputable section

/-- The false outcome has mass one half on the left and one quarter on the right. -/
def fair_biased_cert : MassDeficitCert Eq fair biased where
  left := {false}
  right := {false}
  cover := by
    intro a ha b hab
    simpa only [← hab] using ha
  deficit := by
    norm_num [Weight.eventMass, fair, half, biased, Weight.pure]

theorem fair_biased_refuted : ¬ Coupled Eq fair biased := fair_biased_cert.refutes

/-- A conservative left lower bound of one third still separates the two event masses. -/
def fair_biased_bounds_cert : MassDeficitCert Eq fair biased :=
  MassDeficitCert.of_bounds {false} {false} fair_biased_cert.cover
    (lower := 1 / 3) (upper := 1 / 4)
    (by norm_num [Weight.eventMass, fair, half, Weight.pure])
    (by norm_num [Weight.eventMass, biased, Weight.pure])
    (by norm_num)

/-- Sound certificates cannot reject the valid equality coupling. -/
theorem no_fair_fair_certificate : ¬ Nonempty (MassDeficitCert Eq fair fair) :=
  fair_equality_coupling.no_massDeficitCert

/-- Allowing true to match false still cannot repair a deficit at false on the left. -/
def fair_biased_lowering_cert :
    MassDeficitCert (fun a b : Bool => a = b ∨ (a = true ∧ b = false)) fair biased where
  left := {false}
  right := {false}
  cover := by
    intro a ha b hab
    rcases hab with hab | ⟨_, hb⟩
    · simpa only [← hab] using ha
    · exact Finset.mem_singleton.mpr hb
  deficit := by
    norm_num [Weight.eventMass, fair, half, biased, Weight.pure]

theorem fair_biased_lowering_refuted :
    ¬ Coupled (fun a b : Bool => a = b ∨ (a = true ∧ b = false)) fair biased :=
  fair_biased_lowering_cert.refutes

/-- Splitting outcomes between equality and the additional edge cannot evade the deficit. -/
theorem fair_biased_split_refuted :
    ¬ oplus (couple Eq) (couple (fun a b : Bool => a = true ∧ b = false)) fair biased :=
  fair_biased_lowering_cert.refutes_oplus

/-- A termination-mass mismatch yields a certificate even for the unrestricted relation. -/
def unequal_termination_cert :
    MassDeficitCert (fun _ _ : Unit => True)
      (Weight.pure () : Weight Unit) ((1 / 2 : ℝ≥0∞) • Weight.pure ()) where
  left := {()}
  right := {()}
  cover := by
    intro _ _ b _
    cases b
    exact Finset.mem_singleton_self ()
  deficit := by
    norm_num [Weight.eventMass, Weight.pure]

theorem unequal_termination_refuted :
    ¬ Coupled (fun _ _ : Unit => True)
      (Weight.pure () : Weight Unit) ((1 / 2 : ℝ≥0∞) • Weight.pure ()) :=
  unequal_termination_cert.refutes

/-- Only the selected events are finite; the state space can be all natural numbers. -/
def nat_finite_event_cert :
    MassDeficitCert Eq (Weight.pure 0 : Weight ℕ) (Weight.pure 1) where
  left := {0}
  right := {0}
  cover := by
    intro a ha b hab
    simpa only [← hab] using ha
  deficit := by
    norm_num [Weight.eventMass, Weight.pure]

/-- A normalized fair sample, expressed directly using weighted sequencing. -/
def sampleFair (μ : Weight Unit) : Weight Bool := Weight.bind μ (fun _ => fair)

/-- A normalized biased sample with the same possible outcomes. -/
def sampleBiased (μ : Weight Unit) : Weight Bool := Weight.bind μ (fun _ => biased)

/-- The output certificate is attached to actual executions from unit input weights. -/
def sampling_bug : BugCert sampleFair sampleBiased Eq where
  s₀ := ()
  s₀' := ()
  deficit := by
    simpa only [sampleFair, sampleBiased, Weight.pure_bind] using fair_biased_cert

theorem sampling_spec_refuted :
    ¬ quadSem sampleFair sampleBiased (exactly (Weight.pure ()) (Weight.pure ())) (couple Eq) :=
  sampling_bug.refutes (exactly_self _ _)

end

end RelOL.Prob.CertificateExamples

/-!
## An unbounded fair-coin retry loop

The loop retries while its state is true. It exits at false with probability one,
but every finite approximation from true omits some terminating mass.
-/

namespace RelOL.Prob

open scoped ENNReal
open Examples

noncomputable section

/-- Each retry draws a fresh fair Boolean outcome. -/
def geometricStep : Bool → Weight Bool := fun _ => fair

/-- Keep retrying until the coin produces false. -/
def geometricLoop : Bool → Weight Bool := loopSem (fun s => s = true) geometricStep

private theorem bind_fair {α : Type} (f : Bool → Weight α) :
    Weight.bind fair f = (1 / 2 : ℝ≥0∞) • f false + (1 / 2 : ℝ≥0∞) • f true := by
  simp only [fair, half, Weight.add_bind, Weight.smul_bind, Weight.pure_bind]

theorem geometricLoop_false : geometricLoop false = Weight.pure false :=
  loopSem_neg (by decide) geometricStep

theorem geometricLoop_isSubprob (s : Bool) : Weight.IsSubprob (geometricLoop s) :=
  loopSem_isSubprob _ _ (fun _ => fair_isProbability.isSubprob) s

theorem geometricLoop_unfold :
    geometricLoop true = (1 / 2 : ℝ≥0∞) • Weight.pure false +
      (1 / 2 : ℝ≥0∞) • geometricLoop true := by
  calc
    geometricLoop true = Weight.bind fair geometricLoop :=
      loopSem_pos (g := fun s => s = true) rfl geometricStep
    _ = (1 / 2 : ℝ≥0∞) • geometricLoop false +
        (1 / 2 : ℝ≥0∞) • geometricLoop true := bind_fair geometricLoop
    _ = _ := by rw [geometricLoop_false]

/-- The only finite-mass solution of the loop's mass equation has total mass one. -/
theorem geometricLoop_isProbability : Weight.IsProbability (geometricLoop true) := by
  have hm := congrArg Weight.mass geometricLoop_unfold
  simp only [Weight.mass_add, Weight.mass_smul, Weight.mass_pure, mul_one] at hm
  have hfinite : Weight.mass (geometricLoop true) ≠ ∞ :=
    ne_of_lt (lt_of_le_of_lt (geometricLoop_isSubprob true) ENNReal.one_lt_top)
  have htwo : (2 : ℝ≥0∞) * (1 / 2) = 1 := by
    simpa only [one_div] using
      ENNReal.mul_inv_cancel (a := 2) (by norm_num) (by norm_num)
  have hdouble := congrArg (fun x : ℝ≥0∞ => 2 * x) hm
  simp only [mul_add, ← mul_assoc, htwo, one_mul, two_mul] at hdouble
  exact (ENNReal.add_left_inj hfinite).mp hdouble

/-- The retry loop terminates almost surely at false. -/
theorem geometricLoop_true : geometricLoop true = Weight.pure false := by
  have htrue : geometricLoop true true = 0 :=
    loopSem_apply_eq_zero_of_guard _ _ _ rfl
  have hfalse : geometricLoop true false = 1 := by
    have hm := geometricLoop_isProbability
    simpa only [Weight.IsProbability, Weight.mass_eq_tsum, tsum_fintype, Fintype.sum_bool,
      htrue, zero_add] using hm
  funext b
  cases b <;> simp only [htrue, hfalse, Weight.pure_apply, ↓reduceIte, Bool.true_eq_false]

/-- No finite amount of fuel captures all the terminating probability. -/
theorem geometricLoop_iter_mass_lt_one (n : ℕ) :
    Weight.mass (loopIter (fun s => s = true) geometricStep n true) < 1 := by
  induction n with
  | zero => simp only [loopIter_zero, Weight.mass_zero, zero_lt_one]
  | succ n ih =>
    rw [loopIter_succ_pos (g := fun s => s = true) rfl]
    change Weight.mass (Weight.bind fair (loopIter (fun s => s = true) geometricStep n)) < 1
    rw [bind_fair, Weight.mass_add, Weight.mass_smul, Weight.mass_smul]
    have hleft : (1 / 2 : ℝ≥0∞) *
        Weight.mass (loopIter (fun s => s = true) geometricStep n false) ≤ 1 / 2 := by
      simpa only [mul_one] using mul_le_mul_right
        (loopIter_isSubprob (fun s => s = true) geometricStep
          (fun _ => fair_isProbability.isSubprob) n false) (1 / 2 : ℝ≥0∞)
    have hright : (1 / 2 : ℝ≥0∞) *
        Weight.mass (loopIter (fun s => s = true) geometricStep n true) < 1 / 2 := by
      simpa only [mul_one] using
        ENNReal.mul_lt_mul_right (by norm_num : (1 / 2 : ℝ≥0∞) ≠ 0)
          (by norm_num : (1 / 2 : ℝ≥0∞) ≠ ∞) ih
    calc
      _ ≤ 1 / 2 + (1 / 2 : ℝ≥0∞) *
          Weight.mass (loopIter (fun s => s = true) geometricStep n true) :=
        add_le_add hleft le_rfl
      _ < (1 / 2 : ℝ≥0∞) + 1 / 2 := ENNReal.add_lt_add_left (by norm_num) hright
      _ = 1 := ENNReal.add_halves 1

end

end RelOL.Prob

/-!
## Probabilistic commands and unbounded-loop examples

Two coin-retry loops use opposite Boolean encodings. A body coupling preserves the
encoding relation, and the synchronous loop rule transports it to the outputs. The
left loop terminates with probability one but no finite fuel captures all its mass.
Always-true loops also exercise the rule's divergence-tolerant exact marginals.
-/

namespace RelOL.Prob.LoopExamples

open Examples

noncomputable section

/-- A normalized fair coin updates the Boolean state. -/
def coin : Cmd Bool := .sample fun _ => fair

/-- Retry a fair coin while the state is true. -/
def retryTrue : Cmd Bool := .while (fun s => s = true) coin

/-- The same retry algorithm with the opposite Boolean encoding. -/
def retryFalse : Cmd Bool := .while (fun s => s = false) coin

/-- The coin invariant and guard agreement suffice for two unbounded retry loops. -/
theorem retry_opposite_derivation :
    Generic.Derives (couple (fun a b : Bool => a = !b)) retryTrue retryFalse
      (couple (fun a b => a = !b ∧ a ≠ true ∧ b ≠ false)) := by
  rol_step
  · intro a b hab
    cases a <;> cases b <;> simp_all
  · rol_sample fun _ _ _ => fair_opposite_coupling

/-- The command proof gives the full semantic outcome contract. -/
theorem retry_opposite_spec :
    quad (couple (fun a b : Bool => a = !b)) (sem retryTrue) (sem retryFalse)
      (couple (fun a b => a = !b ∧ a ≠ true ∧ b ≠ false)) :=
  retry_opposite_derivation.sound

theorem retry_outputs_coupled :
    Coupled (fun a b : Bool => a = !b ∧ a ≠ true ∧ b ≠ false)
      (sem retryTrue true) (sem retryFalse false) :=
  prhl_iff_quad.mpr retry_opposite_spec true false rfl

theorem retryTrue_result : sem retryTrue true = Weight.pure false := by
  exact geometricLoop_true

/-- Coupling transfers the first loop's almost-sure termination to the second. -/
theorem retryFalse_isProbability : Weight.IsProbability (sem retryFalse false) := by
  change Weight.mass (sem retryFalse false) = 1
  rw [← retry_outputs_coupled.mass_eq, retryTrue_result, Weight.mass_pure]

/-- Every finite approximation omits some terminating mass. -/
theorem retryTrue_no_finite_fuel (n : ℕ) :
    loopIter (fun s => s = true) (sem coin) n true ≠ sem retryTrue true := by
  intro h
  have hlt := geometricLoop_iter_mass_lt_one n
  change Weight.mass (loopIter (fun s => s = true) (sem coin) n true) < 1 at hlt
  rw [h, retryTrue_result, Weight.mass_pure] at hlt
  exact (lt_irrefl _ hlt)

/-- An always-true loop has zero terminating weight. -/
def spin : Cmd Unit := .while (fun _ => True) .skip

/-- The synchronous rule also handles joint divergence, with an impossible exit relation. -/
theorem spin_spec :
    quad (couple (Eq : Unit → Unit → Prop)) (sem spin) (sem spin)
      (couple (fun a b => a = b ∧ ¬ True ∧ ¬ True)) := by
  apply quad_couple_while
  · intro _ _ _
    rfl
  · exact quad_consequence (couple_mono fun _ _ h => h.1)
      (quad_skip (couple Eq)) (entail_refl _)

theorem spin_result : sem spin () = 0 := sem_while_true .skip ()

/-- Exact marginals correctly reject comparing divergence with a terminating skip. -/
theorem spin_skip_refuted :
    ¬ quad (couple Eq) (sem spin) (sem (.skip : Cmd Unit)) (couple Eq) := by
  intro h
  have hm := (prhl_iff_quad.mpr h () () rfl).mass_eq
  simp only [spin_result, sem_skip, Weight.mass_zero, Weight.mass_pure] at hm
  exact zero_ne_one hm

end

end RelOL.Prob.LoopExamples

/-!
## Examples derived through the probabilistic relational rules

The synchronous example uses sampling and while rules before crossing the weighted
embedding. One-sided retry loops rely on proved losslessness of the entire loop;
a divergent skip loop shows why normalization of the body alone is insufficient.
Probability disagreement is refuted with an actual finite mass-deficit certificate.
-/

namespace RelOL.Prob.PRHLExamples

open scoped ENNReal
open Examples LoopExamples

noncomputable section

/-- A derivation through the pRHL sampling and synchronous while rules. -/
theorem retry_opposite_prhl :
    prhl (fun a b : Bool => a = !b) (sem retryTrue) (sem retryFalse)
      (fun a b => a = !b ∧ a ≠ true ∧ b ≠ false) :=
  prhl_iff_quad.mpr retry_opposite_derivation.sound

/-- The pRHL derivation lifts to arbitrary coupled input weights. -/
theorem retry_opposite_weighted :
    quad (couple (fun a b : Bool => a = !b)) (sem retryTrue) (sem retryFalse)
      (couple (fun a b => a = !b ∧ a ≠ true ∧ b ≠ false)) :=
  prhl_iff_quad.mp retry_opposite_prhl

/-- The client is almost surely terminating but genuinely requires the infinite limit. -/
theorem retry_unbounded :
    Weight.IsProbability (sem retryTrue true) ∧
      ∀ n, Weight.mass (loopIter (fun s => s = true) (sem coin) n true) < 1 :=
  ⟨geometricLoop_isProbability, geometricLoop_iter_mass_lt_one⟩

/-- Relating a normalized fair sample to a passive unit state uses both probability branches. -/
theorem fair_to_unit (b : Unit) :
    Coupled (fun _ : Bool => fun _ : Unit => True) fair (Weight.pure b) := by
  have h₀ := (Coupled.pure (R := fun _ : Bool => fun _ : Unit => True)
    (a := false) (b := b) trivial).smul (1 / 2)
  have h₁ := (Coupled.pure (R := fun _ : Bool => fun _ : Unit => True)
    (a := true) (b := b) trivial).smul (1 / 2)
  have h := h₀.add h₁
  rw [← add_smul, ENNReal.add_halves, one_smul] at h
  exact h

/-- Losslessness is established for every starting state, not just the loop body. -/
theorem retryTrue_lossless : LosslessOn (fun _ => True) retryTrue := by
  intro s _
  cases s
  · change Weight.IsProbability (geometricLoop false)
    rw [geometricLoop_false]
    exact Weight.isProbability_pure false
  · exact geometricLoop_isProbability

/-- A loop can take arbitrarily many steps while the other program remains at skip. -/
theorem retry_skip_prhl :
    prhl (fun _ : Bool => fun _ : Unit => True) (sem retryTrue) (sem (.skip : Cmd Unit))
      (fun a _ => a = false) := by
  have hbody : prhl (fun a : Bool => fun _ : Unit => True ∧ a = true)
      (sem coin) (sem (.skip : Cmd Unit)) (fun _ _ => True) := by
    exact prhl_sample_left (fun _ => fair) (fun _ => fair_isProbability)
      (fun _ _ _ _ _ => trivial)
  have hloss : LosslessOn (fun _ : Bool => ∃ _ : Unit, True) retryTrue :=
    fun s _ => retryTrue_lossless s trivial
  have hloop := prhl_while_left (fun s : Bool => s = true) hbody hloss
  apply prhl_consequence (fun _ _ h => h) hloop
  intro a _ ha
  cases a
  · rfl
  · exact (ha.2 rfl).elim

/-- The mirror rule supports the same unbounded computation on the right. -/
theorem skip_retry_prhl :
    prhl (fun _ : Unit => fun _ : Bool => True) (sem (.skip : Cmd Unit)) (sem retryTrue)
      (fun _ b => b = false) := by
  have hbody : prhl (fun _ : Unit => fun b : Bool => True ∧ b = true)
      (sem (.skip : Cmd Unit)) (sem coin) (fun _ _ => True) := by
    exact prhl_sample_right (fun _ => fair) (fun _ => fair_isProbability)
      (fun _ _ _ _ _ => trivial)
  have hloss : LosslessOn (fun _ : Bool => ∃ _ : Unit, True) retryTrue :=
    fun s _ => retryTrue_lossless s trivial
  have hloop := prhl_while_right (fun s : Bool => s = true) hbody hloss
  apply prhl_consequence (fun _ _ h => h) hloop
  intro _ b hb
  cases b
  · rfl
  · exact (hb.2 rfl).elim

/-- Derive the opposite encoding directly from the Boolean permutation. -/
theorem opposite_by_bijection :
    Generic.Derives (couple (fun _ _ : Bool => True)) coin coin
      (couple (fun a b => a = !b)) := by
  rol_rnd fun _ _ _ => Equiv.swap false true
  · intro _ _ _ a
    cases a <;> simp [fair, half, Weight.pure_apply]
  · intro _ _ _ a _
    cases a <;> decide

/-- Independent writes to the two coordinates can be reordered even when
the two draws have different types or weights. -/
theorem swap_independent_writes {α β : Type} (μ : Weight α) (ν : Weight β) :
    Generic.Derives (couple Eq : RAssn (α × β) (α × β))
      (.seq (Cmd.draw (fun _ => μ) (fun s a => (a, s.2)))
        (Cmd.draw (fun _ => ν) (fun s b => (s.1, b))))
      (.seq (Cmd.draw (fun _ => ν) (fun s b => (s.1, b)))
        (Cmd.draw (fun _ => μ) (fun s a => (a, s.2)))) (couple Eq) := by
  apply Generic.Derives.swap_samples μ ν
  intros
  rfl

/-- Reusing the first sample can only change a pair with unequal values.
The mismatch bound is charged to that event in the original input. -/
theorem copy_second_gap (μ : Weight (Bool × Bool)) (A : Bool × Bool → Prop) :
    Generic.Derives (exactly μ μ) (.assign id) (.assign fun p => (p.1, p.1))
      (fun x y => eventGap A A x y ≤ Weight.eventProb μ (fun p => p.1 ≠ p.2)) := by
  apply Generic.Derives.event_gap (R := Eq) (agree := fun _ _ eq => eq ▸ Iff.rfl)
  apply Generic.Derives.up_to_bad (fun p => p.1 ≠ p.2) (R := fun a b => b = (a.1, a.1))
  · apply Generic.Derives.pre (P := couple Eq)
    · exact Generic.exactly_entail_iff.mpr (Coupled.refl μ)
    · apply Generic.Derives.couple_assign
      rintro s _ rfl
      rfl
  · apply Generic.Derives.act_from_exact
    simp [Weight.outcome_bind, Weight.outcome_pure, Weight.bind_pure]
  · rintro ⟨a, b⟩ _ rfl ok
    simp_all

/-- Couple the coins oppositely, then negate on the right to obtain equality. -/
theorem sample_then_negate_derivation :
    Generic.Derives (couple (fun _ _ : Bool => True)) (.seq coin (.assign id))
      (.seq coin (.assign fun b => !b)) (couple Eq) := by
  rol_step
  rol_sample fun _ _ _ => fair_opposite_coupling

/-- The command derivation also establishes the statewise pRHL judgment. -/
theorem sample_then_negate_prhl :
    prhl (fun _ _ : Bool => True) (sem (.seq coin (.assign id)))
      (sem (.seq coin (.assign fun b => !b))) Eq :=
  prhl_iff_quad.mpr sample_then_negate_derivation.sound

/-- A mass-one invariant-preserving body can nevertheless diverge when repeated. -/
theorem skip_body_preserves_true :
    prhl (fun _ _ : Unit => True) (sem (.skip : Cmd Unit)) (sem (.skip : Cmd Unit))
      (fun _ _ => True) :=
  prhl_skip _

theorem skip_body_lossless : LosslessOn (fun _ : Unit => True) .skip :=
  fun s _ => Weight.isProbability_pure s

/-- Dropping whole-loop losslessness is unsound even with the weakest postrelation. -/
theorem spin_skip_true_refuted :
    ¬ prhl (fun _ _ : Unit => True) (sem spin) (sem (.skip : Cmd Unit)) (fun _ _ => True) := by
  intro h
  have hm := (h () () trivial).mass_eq
  simp only [spin_result, sem_skip, Weight.mass_zero, Weight.mass_pure] at hm
  exact zero_ne_one hm

/-- A legal normalized primitive whose probabilities disagree with the fair sample. -/
def biasedCoin : Cmd Bool := .sample fun _ => biased

/-- The pRHL rejection is obtained from the existing checked false-event deficit. -/
theorem fair_biased_prhl_refuted :
    ¬ prhl (fun _ _ : Bool => True) (sem coin) (sem biasedCoin) Eq := by
  have C : MassDeficitCert Eq (sem coin false) (sem biasedCoin false) :=
    CertificateExamples.fair_biased_cert
  exact C.refutes_prhl trivial

/-- A program-level certificate is indexed by the actual commands' lifted semantics. -/
def fair_biased_command_bug : BugCert (semLift coin) (semLift biasedCoin) Eq where
  s₀ := false
  s₀' := false
  deficit := by
    simpa only [semLift_pure, coin, biasedCoin, sem_sample] using
      CertificateExamples.fair_biased_cert

/-- The command-indexed certificate also refutes a specification with equal initial states. -/
theorem fair_biased_command_prhl_refuted : ¬ prhl Eq (sem coin) (sem biasedCoin) Eq :=
  fair_biased_command_bug.refutes_prhl rfl

/-- Soundness rules out an equality derivation for coins with different biases. -/
theorem fair_biased_not_derivable :
    ¬ Generic.Derives (couple Eq) coin biasedCoin (couple Eq) :=
  fun proof => fair_biased_command_prhl_refuted (prhl_iff_quad.mpr proof.sound)

end

end RelOL.Prob.PRHLExamples
