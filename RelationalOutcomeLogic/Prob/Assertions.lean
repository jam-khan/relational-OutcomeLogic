import RelationalOutcomeLogic.Generic.Refutation
import RelationalOutcomeLogic.Generic.Reconstruction
import RelationalOutcomeLogic.Prob.Model

/-!
# Probabilistic assertions

Mass and expectation assertions, the coupling facts that need `ℝ≥0∞`, and closure
of these assertions under the limits that loop rules take.
-/

universe u

/-!
## Assertions over pairs of probability weights

The structural assertions (`oplus`, `emp`, `exactly`, couplings) are the generic
ones over `Weight`. This part adds what needs `ℝ≥0∞`: total-mass assertions,
support atoms, and common scaling. Weights are raw: no subprobability bound is
implicit.
-/

namespace RelOL.Prob

open scoped ENNReal

/-- A predicate over a pair of weighted outcomes. -/
abbrev RAssn (α β : Type u) := Generic.RAssn Weight α β

export Generic (entail rtop rbot emp exactly disj oplus entail_refl entail_trans entail_rtop
  rbot_entail exactly_self oplus_mono oplus_comm oplus_assoc oplus_emp emp_oplus oplus_rbot
  rbot_oplus oplus_disj_left oplus_disj_right quadSem quadSem_exactly_iff couple couple_mono
  couple_eq_iff oplus_couple finiteCases finiteCases_mono finiteCases_couple quadSem_finiteCases)

variable {α β : Type u}

@[simp] theorem emp_zero : emp (0 : Weight α) (0 : Weight β) := ⟨rfl, rfl⟩

theorem oplus_intro {P Q : RAssn α β} {μ₁ μ₂ : Weight α} {ν₁ ν₂ : Weight β}
    (hP : P μ₁ ν₁) (hQ : Q μ₂ ν₂) : oplus P Q (μ₁ + μ₂) (ν₁ + ν₂) :=
  Generic.oplus_intro hP hQ

theorem oplus_left_top {P : RAssn α β} {μ : Weight α} {ν : Weight β}
    (hP : P μ ν) : oplus P rtop μ ν := Generic.oplus_left_top hP

theorem oplus_exactly (μ₁ μ₂ : Weight α) (ν₁ ν₂ : Weight β) :
    oplus (exactly μ₁ ν₁) (exactly μ₂ ν₂) = exactly (μ₁ + μ₂) (ν₁ + ν₂) :=
  Generic.oplus_exactly μ₁ μ₂ ν₁ ν₂

theorem oplus_couple_same {R : α → β → Prop} :
    entail (oplus (couple R) (couple R)) (couple R : RAssn α β) := Generic.couple_split R

/-- Both sides have positive total weight. -/
def positive : RAssn α β := fun μ ν => 0 < Weight.mass μ ∧ 0 < Weight.mass ν

/-- Prescribed total weights, with no implicit normalization assumption. -/
def massEq (p q : ℝ≥0∞) : RAssn α β :=
  fun μ ν => Weight.mass μ = p ∧ Weight.mass ν = q

/-- Upper bounds on two terminal expectations, including on unnormalized inputs. -/
def expectationLe (f : α → ℝ≥0∞) (g : β → ℝ≥0∞) (p q : ℝ≥0∞) : RAssn α β :=
  fun μ ν => Weight.expectation μ f ≤ p ∧ Weight.expectation ν g ≤ q

/-- Weaken the two budgets independently. -/
theorem expectationLe_mono {f : α → ℝ≥0∞} {g : β → ℝ≥0∞} {p q p' q' : ℝ≥0∞}
    (hp : p ≤ p') (hq : q ≤ q') : entail (expectationLe f g p q) (expectationLe f g p' q') :=
  fun _ _ h => ⟨h.1.trans hp, h.2.trans hq⟩

/-- Add the budgets of two additive pieces. -/
theorem oplus_expectationLe (f : α → ℝ≥0∞) (g : β → ℝ≥0∞) (p q p' q' : ℝ≥0∞) :
    entail (oplus (expectationLe f g p q) (expectationLe f g p' q'))
      (expectationLe f g (p + p') (q + q')) := by
  rintro _ _ ⟨μ, μ', ν, ν', rfl, rfl, h, h'⟩
  simp only [expectationLe, Weight.outcome_add, Weight.expectation_add]
  exact ⟨add_le_add h.1 h'.1, add_le_add h.2 h'.2⟩

/-- Mass and support bounds imply expectation bounds for bounded observations. -/
theorem expectationLe_of_support {f : α → ℝ≥0∞} {g : β → ℝ≥0∞}
    {A : α → Prop} {B : β → Prop} {p q u v : ℝ≥0∞}
    (left : ∀ a, A a → f a ≤ u) (right : ∀ b, B b → g b ≤ v) :
    entail (Generic.both (massEq p q) (Generic.onSupport A B))
      (expectationLe f g (p * u) (q * v)) := by
  rintro μ ν ⟨⟨hμ, hν⟩, hA, hB⟩
  rw [← hμ, ← hν, ← Weight.expectation_const, ← Weight.expectation_const]
  exact ⟨Weight.expectation_mono_on_support μ fun a ha =>
    left a ((Algebra.Weighted.supportedIn_iff _ _).mp hA a ha),
    Weight.expectation_mono_on_support ν fun b hb =>
      right b ((Algebra.Weighted.supportedIn_iff _ _).mp hB b hb)⟩

/-- Every pair of supported outcomes is related; either zero side makes this vacuous. -/
def atomW (R : α → β → Prop) : RAssn α β :=
  fun μ ν => ∀ a ∈ Weight.support μ, ∀ b ∈ Weight.support ν, R a b

/-- A product atom requiring a positive weight on each side. This is not a coupling. -/
def atom (R : α → β → Prop) : RAssn α β :=
  fun μ ν => positive μ ν ∧ atomW R μ ν

/-- The image of an assertion under a common scalar on both sides. -/
def scale (r : ℝ≥0∞) (P : RAssn α β) : RAssn α β :=
  fun μ ν => ∃ μ₀ ν₀, μ = r • μ₀ ∧ ν = r • ν₀ ∧ P μ₀ ν₀

@[simp] theorem positive_iff_ne_zero (μ : Weight α) (ν : Weight β) :
    positive μ ν ↔ μ ≠ 0 ∧ ν ≠ 0 := by
  simp [positive, pos_iff_ne_zero]

@[simp] theorem massEq_zero_zero : (massEq 0 0 : RAssn α β) = emp := by
  funext μ ν
  apply propext
  simp [massEq, emp]

theorem massEq_positive {p q : ℝ≥0∞} (hp : 0 < p) (hq : 0 < q) :
    entail (massEq p q : RAssn α β) positive := by
  rintro μ ν ⟨hμ, hν⟩
  exact ⟨hμ.symm ▸ hp, hν.symm ▸ hq⟩

@[simp] theorem atomW_zero_left (R : α → β → Prop) (ν : Weight β) : atomW R 0 ν := by
  simp [atomW]

@[simp] theorem atomW_zero_right (R : α → β → Prop) (μ : Weight α) : atomW R μ 0 := by
  simp [atomW]

@[simp] theorem not_atom_zero_left (R : α → β → Prop) (ν : Weight β) : ¬ atom R 0 ν := by
  simp [atom, positive]

@[simp] theorem not_atom_zero_right (R : α → β → Prop) (μ : Weight α) : ¬ atom R μ 0 := by
  simp [atom, positive]

/-- On point masses the weighted atom is the relation. -/
@[simp] theorem atomW_pure_iff (R : α → β → Prop) (a : α) (b : β) :
    atomW R (Weight.pure a) (Weight.pure b) ↔ R a b := by
  simp [atomW]

/-- On point masses the atom is the relation. -/
@[simp] theorem atom_pure_iff (R : α → β → Prop) (a : α) (b : β) :
    atom R (Weight.pure a) (Weight.pure b) ↔ R a b := by
  simp [atom, positive]

theorem atomW_of_atom (R : α → β → Prop) : entail (atom R) (atomW R) := fun _ _ h => h.2

theorem atomW_mono {R S : α → β → Prop} (hRS : ∀ a b, R a b → S a b) :
    entail (atomW R) (atomW S) := fun _ _ h a ha b hb => hRS a b (h a ha b hb)

theorem atom_mono {R S : α → β → Prop} (hRS : ∀ a b, R a b → S a b) :
    entail (atom R) (atom S) := fun μ ν h => ⟨h.1, atomW_mono hRS μ ν h.2⟩

/-- Splitting adds the prescribed masses; it does not duplicate them for free. -/
theorem oplus_massEq (p q p' q' : ℝ≥0∞) :
    entail (oplus (massEq p q) (massEq p' q') : RAssn α β) (massEq (p + p') (q + q')) := by
  rintro _ _ ⟨μ₁, μ₂, ν₁, ν₂, rfl, rfl, h₁, h₂⟩
  exact ⟨(Weight.mass_add _ _).trans (congrArg₂ (· + ·) h₁.1 h₂.1),
    (Weight.mass_add _ _).trans (congrArg₂ (· + ·) h₁.2 h₂.2)⟩

/-- A coupling and either marginal's mass determine both total masses. -/
theorem couple_massEq {R : α → β → Prop} {μ : Weight α} {ν : Weight β}
    (h : couple R μ ν) : massEq (Weight.mass μ) (Weight.mass μ) μ ν :=
  ⟨rfl, h.mass_eq.symm⟩

/-- A coupling and a calculation on the left suffice to certify both branch masses. -/
theorem couple_with_mass {R : α → β → Prop} {μ : Weight α} {ν : Weight β} {p : ℝ≥0∞}
    (joint : couple R μ ν) (mass : Weight.mass μ = p) :
    Generic.both (couple R) (massEq p p) μ ν :=
  ⟨joint, mass, joint.mass_eq.symm.trans mass⟩

/-- A finite case split from one witness per case. -/
theorem finiteCases_intro (P : ℕ → RAssn α β) (n : ℕ) (μ : ℕ → Weight α) (ν : ℕ → Weight β)
    (h : ∀ i < n, P i (μ i) (ν i)) :
    finiteCases P n (∑ i ∈ Finset.range n, μ i) (∑ i ∈ Finset.range n, ν i) := by
  simpa only [Algebra.Weighted.psum_eq_sum] using Generic.finiteCases_intro P n μ ν h

/-- Finite additive cases add their masses. -/
theorem finiteCases_massEq {P : ℕ → RAssn α β} (n : ℕ) (a b : ℕ → ℝ≥0∞)
    (h : ∀ i < n, entail (P i) (massEq (a i) (b i))) :
    entail (finiteCases P n)
      (massEq (∑ i ∈ Finset.range n, a i) (∑ i ∈ Finset.range n, b i)) := by
  induction n with
  | zero =>
    simpa only [Generic.finiteCases, Finset.sum_range_zero, massEq_zero_zero] using
      entail_refl (emp : RAssn α β)
  | succ n ih =>
    intro μ ν hμν
    have hsplit := oplus_mono (ih fun i hi => h i (by omega)) (h n (by omega)) μ ν hμν
    simpa only [Finset.sum_range_succ] using
      oplus_massEq (∑ i ∈ Finset.range n, a i) (∑ i ∈ Finset.range n, b i)
        (a n) (b n) μ ν hsplit

theorem scale_intro (r : ℝ≥0∞) {P : RAssn α β} {μ : Weight α} {ν : Weight β}
    (hP : P μ ν) : scale r P (r • μ) (r • ν) := ⟨μ, ν, rfl, rfl, hP⟩

theorem scale_mono (r : ℝ≥0∞) {P Q : RAssn α β} (h : entail P Q) :
    entail (scale r P) (scale r Q) := by
  rintro _ _ ⟨μ, ν, rfl, rfl, hP⟩
  exact scale_intro r (h μ ν hP)

@[simp] theorem scale_one (P : RAssn α β) : scale 1 P = P := by
  funext μ ν
  apply propext
  simp [scale]

theorem scale_massEq (r p q : ℝ≥0∞) :
    entail (scale r (massEq p q) : RAssn α β) (massEq (r * p) (r * q)) := by
  rintro _ _ ⟨μ, ν, rfl, rfl, hμ, hν⟩
  exact ⟨(Weight.mass_smul _ _).trans (congrArg (r * ·) hμ),
    (Weight.mass_smul _ _).trans (congrArg (r * ·) hν)⟩

/-- Common scaling multiplies both expectation budgets. -/
theorem scale_expectationLe (r : ℝ≥0∞) (f : α → ℝ≥0∞) (g : β → ℝ≥0∞) (p q : ℝ≥0∞) :
    entail (scale r (expectationLe f g p q)) (expectationLe f g (r * p) (r * q)) := by
  rintro _ _ ⟨μ, ν, rfl, rfl, h⟩
  simp only [expectationLe, Weight.expectation_smul]
  exact ⟨mul_le_mul_right h.1 _, mul_le_mul_right h.2 _⟩

end RelOL.Prob

/-!
## Exact couplings of probability weights

Couplings, marginals, observations and deficit certificates are the generic
weighted ones. This part adds what needs `ℝ≥0∞`: scaling by `•`, coupling
against a point mass, restriction by a shared observable, and expectation
transport.
-/

namespace RelOL.Prob

open scoped ENNReal
open Algebra Algebra.Weighted

export Algebra.Weighted (margL margR IsCoupling Coupled margL_zero margR_zero margL_add
  margR_add margL_pure margR_pure mass_margL mass_margR IsCoupling.mass_eq Coupled.mass_eq
  IsCoupling.zero Coupled.zero IsCoupling.pure Coupled.pure IsCoupling.mono Coupled.mono
  IsCoupling.add Coupled.add IsCoupling.apply_eq_zero_of_not_rel diag margL_diag margR_diag
  isCoupling_diag Coupled.refl IsCoupling.eq coupled_eq_iff margL_bind margR_bind bind_fst
  bind_snd IsCoupling.bind Coupled.bind IsCoupling.swap Coupled.swap IsCoupling.eventMass_le
  Coupled.eventMass_le pushforward pushforward_zero pushforward_pure pushforward_add
  pushforward_bind bind_pushforward pushforward_pushforward pushforward_iSup pushforward_fst
  pushforward_snd mass_pushforward Coupled.of_pushforward Coupled.pushforward)

export Generic (MassDeficitCert MassDeficitCert.refutes MassDeficitCert.of_bounds
  MassDeficitCert.singletonEq MassDeficitCert.refutes_post MassDeficitCert.refutes_oplus
  BugCert BugCert.refutes BugCert.refutes_of_entails MassDeficitCert.refutes_prhl
  BugCert.refutes_prhl quadSem.observe BugCert.refutes_of_observation)

end RelOL.Prob

namespace RelOL.Algebra.Weighted

open scoped ENNReal

variable {α β : Type u}

theorem Coupled.no_massDeficitCert {R : α → β → Prop} {μ : RelOL.Weight α} {ν : RelOL.Weight β}
    (h : Coupled R μ ν) : ¬ Nonempty (Generic.MassDeficitCert R μ ν) :=
  Generic.no_massDeficitCert_of_coupled h

theorem smul_eq_scale (r : ℝ≥0∞) (μ : RelOL.Weight α) : r • μ = scale r μ := rfl

/-- The support of the left marginal. -/
theorem mem_support_margL_iff (J : RelOL.Weight (α × β)) (a : α) :
    a ∈ support (margL J) ↔ ∃ b, (a, b) ∈ support J := by
  classical
  simp [support, margL, ENNReal.tsum_eq_zero]

/-- The support of the right marginal. -/
theorem mem_support_margR_iff (J : RelOL.Weight (α × β)) (b : β) :
    b ∈ support (margR J) ↔ ∃ a, (a, b) ∈ support J := by
  classical
  simp [support, margR, ENNReal.tsum_eq_zero]

theorem IsCoupling.smul {R : α → β → Prop} {μ : RelOL.Weight α} {ν : RelOL.Weight β}
    {J : RelOL.Weight (α × β)} (h : IsCoupling R μ ν J) (r : ℝ≥0∞) :
    IsCoupling R (r • μ) (r • ν) (r • J) := h.scale r

theorem Coupled.smul {R : α → β → Prop} {μ : RelOL.Weight α} {ν : RelOL.Weight β}
    (h : Coupled R μ ν) (r : ℝ≥0∞) : Coupled R (r • μ) (r • ν) := h.scale r

theorem pushforward_smul {σ τ : Type u} (π : σ → τ) (r : ℝ≥0∞) (μ : RelOL.Weight σ) :
    pushforward π (r • μ) = r • pushforward π μ := Weight.smul_bind _ _ _

/-- Exact coupling against a point mass requires losslessness and support preservation. -/
theorem Coupled.pure_right_iff {R : α → β → Prop} {μ : RelOL.Weight α} {b : β} :
    Coupled R μ (Weight.pure b) ↔
      Weight.IsProbability μ ∧ ∀ a ∈ Weight.support μ, R a b := by
  classical
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · change Weight.mass μ = 1
      simpa only [Weight.mass_pure] using h.mass_eq
    · intro a ha
      obtain ⟨J, hJ⟩ := h
      have hrow : (∑' b', J (a, b')) ≠ 0 := by
        simpa only [← hJ.margL_eq, margL, Weight.mem_support_iff,
          Algebra.ennreal_sum_eq_tsum] using ha
      obtain ⟨b', hab'⟩ : ∃ b', J (a, b') ≠ 0 :=
        not_forall.mp fun hall => hrow (ENNReal.tsum_eq_zero.mpr hall)
      have hcol : margR J b' ≠ 0 := by
        intro hzero
        exact hab' ((ENNReal.tsum_eq_zero.mp hzero) a)
      have hb' : b' = b := by
        simpa only [hJ.margR_eq, ← Weight.mem_support_iff, Weight.support_pure,
          Set.mem_singleton_iff] using hcol
      exact hb' ▸ hJ.supported a b' hab'
  · rintro ⟨hprob, hrel⟩
    let J : RelOL.Weight (α × β) := fun p => if p.2 = b then μ p.1 else 0
    refine ⟨J, ?_, ?_, ?_⟩
    · funext a
      simp [margL, J, Algebra.ennreal_sum_eq_tsum]
    · funext b'
      by_cases hb : b' = b
      · subst b'
        simpa only [Weight.IsProbability, Weight.mass_eq_tsum, margR, J, if_true,
          Weight.pure_apply, Algebra.ennreal_sum_eq_tsum] using hprob
      · simp [margR, J, Weight.pure, hb, Algebra.ennreal_sum_eq_tsum]
    · intro a b' hab
      by_cases hb : b' = b
      · subst b'
        exact hrel a (by simpa only [Weight.mem_support_iff, J, if_true] using hab)
      · exact (hab (by simp [J, hb])).elim

/-- A point mass couples with `ν` iff `ν` is a probability distribution supported on `R a`. -/
theorem Coupled.pure_left_iff {R : α → β → Prop} {a : α} {ν : RelOL.Weight β} :
    Coupled R (Weight.pure a) ν ↔
      Weight.IsProbability ν ∧ ∀ b ∈ Weight.support ν, R a b :=
  ⟨fun h => Coupled.pure_right_iff.mp h.swap, fun h => (Coupled.pure_right_iff.mpr h).swap⟩

/-! ### Restriction by a shared observable -/

/-- Restrict an exact joint along predicates that agree on its relation. -/
theorem IsCoupling.restrict {R : α → β → Prop} {μ : RelOL.Weight α} {ν : RelOL.Weight β}
    {J : RelOL.Weight (α × β)} (hJ : IsCoupling R μ ν J)
    (P : α → Prop) (Q : β → Prop) (hsync : ∀ a b, R a b → (P a ↔ Q b)) :
    IsCoupling (fun a b => R a b ∧ P a ∧ Q b)
      (Weight.restrict μ P) (Weight.restrict ν Q) (Weight.restrict J (fun p => P p.1)) := by
  classical
  have hshift : ∀ a b, (if P a then J (a, b) else 0) = if Q b then J (a, b) else 0 := by
    intro a b
    by_cases hzero : J (a, b) = 0
    · simp [hzero]
    · rw [hsync a b (hJ.supported a b hzero)]
  refine ⟨?_, ?_, ?_⟩
  · funext a
    by_cases ha : P a
    · simpa only [margL, Weight.restrict, if_pos ha] using congrFun hJ.margL_eq a
    · simp [margL, Weight.restrict, ha]
  · funext b
    change (∑' a, if P a then J (a, b) else 0) = if Q b then ν b else 0
    simp_rw [hshift]
    by_cases hb : Q b
    · simpa only [if_pos hb, margR, Algebra.ennreal_sum_eq_tsum] using congrFun hJ.margR_eq b
    · simp [hb]
  · intro a b hab
    have hp : P a := by
      by_contra hn
      simp only [Weight.restrict, if_neg hn, ne_eq, not_true_eq_false] at hab
    have hj : J (a, b) ≠ 0 := by simpa only [Weight.restrict, if_pos hp] using hab
    exact ⟨hJ.supported a b hj, hp, (hsync a b (hJ.supported a b hj)).mp hp⟩

theorem Coupled.restrict {R : α → β → Prop} {μ : RelOL.Weight α} {ν : RelOL.Weight β}
    (h : Coupled R μ ν) (P : α → Prop) (Q : β → Prop)
    (hsync : ∀ a b, R a b → (P a ↔ Q b)) :
    Coupled (fun a b => R a b ∧ P a ∧ Q b) (Weight.restrict μ P) (Weight.restrict ν Q) := by
  obtain ⟨J, hJ⟩ := h
  exact ⟨_, hJ.restrict P Q hsync⟩

/-- Split a coupling by a shared observable, keeping the exact mass of each piece. -/
theorem Coupled.split_mass {R : α → β → Prop} {μ : RelOL.Weight α} {ν : RelOL.Weight β}
    (h : Coupled R μ ν) (P : α → Prop) (Q : β → Prop)
    (hsync : ∀ a b, R a b → (P a ↔ Q b)) :
    Generic.oplus
      (fun μ₁ ν₁ => Generic.couple (fun a b => R a b ∧ P a ∧ Q b) μ₁ ν₁ ∧
        Prob.massEq (Weight.mass (Weight.restrict μ P))
          (Weight.mass (Weight.restrict μ P)) μ₁ ν₁)
      (fun μ₂ ν₂ => Generic.couple (fun a b => R a b ∧ ¬ P a ∧ ¬ Q b) μ₂ ν₂ ∧
        Prob.massEq (Weight.mass (Weight.restrict μ (fun a => ¬ P a)))
          (Weight.mass (Weight.restrict μ (fun a => ¬ P a))) μ₂ ν₂) μ ν := by
  have hpos := h.restrict P Q hsync
  have hneg := h.restrict (fun a => ¬ P a) (fun b => ¬ Q b)
    (fun a b hab => not_congr (hsync a b hab))
  have hsplit := Prob.oplus_intro
    (P := fun μ₁ ν₁ => Generic.couple (fun a b => R a b ∧ P a ∧ Q b) μ₁ ν₁ ∧
      Prob.massEq (Weight.mass (Weight.restrict μ P)) (Weight.mass (Weight.restrict μ P)) μ₁ ν₁)
    (Q := fun μ₂ ν₂ => Generic.couple (fun a b => R a b ∧ ¬ P a ∧ ¬ Q b) μ₂ ν₂ ∧
      Prob.massEq (Weight.mass (Weight.restrict μ (fun a => ¬ P a)))
        (Weight.mass (Weight.restrict μ (fun a => ¬ P a))) μ₂ ν₂)
    ⟨hpos, rfl, hpos.mass_eq.symm⟩ ⟨hneg, rfl, hneg.mass_eq.symm⟩
  rwa [Weight.restrict_add_compl μ P, Weight.restrict_add_compl ν Q] at hsplit

/-! ### Expectations through couplings -/

theorem expectation_margL (J : RelOL.Weight (α × β)) (f : α → ℝ≥0∞) :
    Weight.expectation (margL J) f = Weight.expectation J (fun p => f p.1) := by
  simp only [Weight.expectation, margL, Algebra.ennreal_sum_eq_tsum, ENNReal.tsum_mul_right,
    ENNReal.tsum_prod']

theorem expectation_margR (J : RelOL.Weight (α × β)) (f : β → ℝ≥0∞) :
    Weight.expectation (margR J) f = Weight.expectation J (fun p => f p.2) := by
  simp only [Weight.expectation, margR, Algebra.ennreal_sum_eq_tsum, ENNReal.tsum_prod']
  simp_rw [← ENNReal.tsum_mul_right]
  exact ENNReal.tsum_comm

theorem Coupled.expectation_le {R : α → β → Prop} {μ : RelOL.Weight α} {ν : RelOL.Weight β}
    (H : Coupled R μ ν) (f : α → ℝ≥0∞) (g : β → ℝ≥0∞) (h : ∀ a b, R a b → f a ≤ g b) :
    Weight.expectation μ f ≤ Weight.expectation ν g := by
  obtain ⟨J, hJ⟩ := H
  rw [← hJ.margL_eq, ← hJ.margR_eq, expectation_margL, expectation_margR]
  exact Weight.expectation_mono_on_support J (fun p hp => h p.1 p.2 (hJ.supported _ _ hp))

/-- Coupled weights give equal expectations to related functions. -/
theorem Coupled.expectation_eq {R : α → β → Prop} {μ : RelOL.Weight α} {ν : RelOL.Weight β}
    (H : Coupled R μ ν) (f : α → ℝ≥0∞) (g : β → ℝ≥0∞) (h : ∀ a b, R a b → f a = g b) :
    Weight.expectation μ f = Weight.expectation ν g := by
  obtain ⟨J, hJ⟩ := H
  rw [← hJ.margL_eq, ← hJ.margR_eq, expectation_margL, expectation_margR]
  exact Weight.expectation_congr_on_support J (fun p hp => h p.1 p.2 (hJ.supported _ _ hp))

end RelOL.Algebra.Weighted

namespace RelOL.Prob

open scoped ENNReal

export Algebra.Weighted (Coupled.no_massDeficitCert smul_eq_scale IsCoupling.smul Coupled.smul
  pushforward_smul Coupled.pure_right_iff Coupled.pure_left_iff IsCoupling.restrict
  Coupled.restrict Coupled.split_mass expectation_margL expectation_margR
  Coupled.expectation_le Coupled.expectation_eq)

variable {α β : Type u}

/-- Common scaling preserves an exact coupling, including zero and infinite scalars. -/
theorem scale_couple (r : ℝ≥0∞) (R : α → β → Prop) :
    entail (Prob.scale r (couple R)) (couple R : RAssn α β) := by
  rintro μ ν ⟨μ₀, ν₀, rfl, rfl, h⟩
  exact Coupled.smul h r

/-- A guard implication on a joint gives support guarantees on both marginals. -/
theorem couple_onSupport {R : α → β → Prop} {g : α → Prop} {h : β → Prop}
    (imp : ∀ a b, R a b → g a ∧ h b) :
    entail (couple R : RAssn α β) (Generic.onSupport g h) := by
  rintro μ ν ⟨J, hJ⟩
  constructor
  · rw [← hJ.margL_eq, Algebra.Weighted.supportedIn_iff]
    intro a ha
    obtain ⟨b, hab⟩ := (Algebra.Weighted.mem_support_margL_iff J a).mp ha
    exact (imp a b (hJ.supported _ _ hab)).1
  · rw [← hJ.margR_eq, Algebra.Weighted.supportedIn_iff]
    intro b hb
    obtain ⟨a, hab⟩ := (Algebra.Weighted.mem_support_margR_iff J b).mp hb
    exact (imp a b (hJ.supported _ _ hab)).2

/-- Synchronized guards partition a coupling into two couplings, with no loss of mass. -/
theorem couple_partition {R : α → β → Prop} {g : α → Prop} {h : β → Prop}
    (sync : ∀ a b, R a b → (g a ↔ h b)) :
    entail (couple R : RAssn α β)
      (oplus (couple fun a b => R a b ∧ g a ∧ h b)
        (couple fun a b => R a b ∧ ¬ g a ∧ ¬ h b)) := by
  intro μ ν c
  have pos := c.restrict g h sync
  have neg := c.restrict (fun a => ¬ g a) (fun b => ¬ h b)
    (fun a b r => not_congr (sync a b r))
  exact ⟨_, _, _, _, (Weight.restrict_add_compl μ g).symm,
    (Weight.restrict_add_compl ν h).symm, pos, neg⟩

end RelOL.Prob

/-!
## Limit closure of probabilistic assertions

`SumConverges ψ Q` is the limit premise of the outcome-family loop rule: exit
pieces satisfying `ψ n` sum to a pair satisfying `Q`. Over `Weight` the sum is
a pointwise `tsum`. Mass and expectation budgets, a fixed reconstruction kernel
and exact couplings are closed under such sums. No mass bound is assumed.
-/

namespace RelOL

open scoped ENNReal

variable {α β : Type u}

/-- The expectation of a countable sum counts every layer, including
overlapping pieces. -/
theorem Weight.expectation_osum (e : ℕ → Weight α) (f : α → ℝ≥0∞) :
    Weight.expectation (OutcomeModel.osum e) f = ∑' n, Weight.expectation (e n) f := by
  simp only [Weight.osum_eq_tsum, Weight.expectation, ← ENNReal.tsum_mul_right]
  exact ENNReal.tsum_comm

/-- Sum joints layer by layer, preserving both of the summed marginals. -/
theorem Prob.isCoupling_osum {R : α → β → Prop} {e : ℕ → Weight α} {e' : ℕ → Weight β}
    {J : ℕ → Weight (α × β)} (hJ : ∀ n, Prob.IsCoupling R (e n) (e' n) (J n)) :
    Prob.IsCoupling R (OutcomeModel.osum e) (OutcomeModel.osum e') (OutcomeModel.osum J) := by
  classical
  simp only [Weight.osum_eq_tsum]
  constructor
  · funext a
    change (∑' b, ∑' n, J n (a, b)) = ∑' n, e n a
    rw [ENNReal.tsum_comm]
    exact tsum_congr fun n => congrFun (hJ n).margL_eq a
  · funext b
    change (∑' a, ∑' n, J n (a, b)) = ∑' n, e' n b
    rw [ENNReal.tsum_comm]
    exact tsum_congr fun n => congrFun (hJ n).margR_eq b
  · intro a b hab
    by_contra hR
    exact hab (ENNReal.tsum_eq_zero.mpr fun n => (hJ n).apply_eq_zero_of_not_rel hR)

end RelOL

namespace RelOL.Generic.SumConverges

open scoped ENNReal

variable {α β : Type u}

/-- Prescribed piece masses add. -/
theorem massEq (p q : ℕ → ℝ≥0∞) :
    SumConverges (fun n => Prob.massEq (p n) (q n) : ℕ → Prob.RAssn α β)
      (Prob.massEq (∑' n, p n) (∑' n, q n)) := by
  intro e e' he
  constructor
  · change (∑' a, OutcomeModel.osum e a) = ∑' n, p n
    simp only [Weight.osum_eq_tsum]
    rw [ENNReal.tsum_comm]
    exact tsum_congr fun n => (he n).1
  · change (∑' b, OutcomeModel.osum e' b) = ∑' n, q n
    simp only [Weight.osum_eq_tsum]
    rw [ENNReal.tsum_comm]
    exact tsum_congr fun n => (he n).2

/-- Expectation budgets add. This counts terminating outcomes only. -/
theorem expectation_le (f : α → ℝ≥0∞) (g : β → ℝ≥0∞) (p q : ℕ → ℝ≥0∞) :
    SumConverges (fun n => Prob.expectationLe f g (p n) (q n))
      (Prob.expectationLe f g (∑' n, p n) (∑' n, q n)) := by
  intro e e' he
  simp only [Prob.expectationLe, Weight.expectation_osum]
  exact ⟨ENNReal.tsum_le_tsum fun n => (he n).1, ENNReal.tsum_le_tsum fun n => (he n).2⟩

theorem expectation_eq (f : α → ℝ≥0∞) (g : β → ℝ≥0∞) (p q : ℕ → ℝ≥0∞) :
    SumConverges
      (fun n (μ : RelOL.Weight α) (ν : RelOL.Weight β) =>
        Weight.expectation μ f = p n ∧ Weight.expectation ν g = q n)
      (fun μ ν => Weight.expectation μ f = ∑' n, p n ∧
        Weight.expectation ν g = ∑' n, q n) := by
  intro e e' he
  simp only [Weight.expectation_osum]
  exact ⟨tsum_congr fun n => (he n).1, tsum_congr fun n => (he n).2⟩

/-- A fixed reconstruction kernel survives the sum. -/
theorem lifted (B : α → RelOL.Weight β) :
    SumConverges (fun _ => Generic.lifted B) (Generic.lifted B) := by
  intro e e' he
  change OutcomeModel.osum e' = Weight.bind (OutcomeModel.osum e) B
  simp only [Weight.osum_eq_tsum]
  funext b
  simp only [Weight.bind_apply, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun n => congrFun (he n) b

/-- Joints chosen piece by piece sum to an exact coupling. -/
theorem couple (R : α → β → Prop) :
    SumConverges (fun _ => Generic.couple (K := ℝ≥0∞) R) (Generic.couple R) := by
  classical
  intro e e' he
  choose J hJ using he
  exact ⟨OutcomeModel.osum J, Prob.isCoupling_osum hJ⟩

end RelOL.Generic.SumConverges

namespace RelOL.Generic

open scoped ENNReal

variable {α β : Type u}

instance SumClosed.couple (R : α → β → Prop) :
    SumClosed (couple (K := ℝ≥0∞) R) := ⟨SumConverges.couple R⟩

instance SumClosed.lifted (B : α → Weight β) :
    SumClosed (lifted B) := ⟨SumConverges.lifted B⟩

instance SumClosed.exactlyZero : SumClosed (exactly (0 : Weight α) (0 : Weight β)) :=
  SumClosed.emp

instance SumClosed.massEqZero : SumClosed (Prob.massEq 0 0 : Prob.RAssn α β) := by
  constructor
  simpa only [tsum_zero] using SumConverges.massEq (α := α) (β := β) (fun _ => 0) (fun _ => 0)

instance SumClosed.expectationLeZero (f : α → ℝ≥0∞) (g : β → ℝ≥0∞) :
    SumClosed (Prob.expectationLe f g 0 0) := by
  constructor
  simpa only [tsum_zero] using SumConverges.expectation_le f g (fun _ => 0) (fun _ => 0)

instance Admissible.lifted (B : α → Weight β) : Admissible (lifted B) where
  limit e f he _ h := by
    change (⨆ n, f n) = Weight.bind (⨆ n, e n) B
    rw [Weight.bind_iSup_left e he]
    exact iSup_congr h

instance Admissible.massEq (p q : ℝ≥0∞) :
    Admissible (Prob.massEq p q : Prob.RAssn α β) where
  limit e f he hf h := by
    unfold Prob.massEq
    rw [Weight.mass_iSup e he, Weight.mass_iSup f hf]
    exact ⟨(iSup_congr fun n => (h n).1).trans iSup_const,
      (iSup_congr fun n => (h n).2).trans iSup_const⟩

instance Admissible.expectationLe (f : α → ℝ≥0∞) (g : β → ℝ≥0∞) (p q : ℝ≥0∞) :
    Admissible (Prob.expectationLe f g p q) where
  limit e e' he he' h := by
    unfold Prob.expectationLe
    rw [Weight.expectation_iSup e he, Weight.expectation_iSup e' he']
    exact ⟨iSup_le fun n => (h n).1, iSup_le fun n => (h n).2⟩

/-- Identify the two sums of fresh masses with named totals. -/
theorem SumConverges.massEq_of_sums {p q : ℕ → ℝ≥0∞} {a b : ℝ≥0∞}
    (left : (∑' n, p n) = a) (right : (∑' n, q n) = b) :
    SumConverges (fun n => Prob.massEq (p n) (q n) : ℕ → Prob.RAssn α β)
      (Prob.massEq a b) :=
  left ▸ right ▸ SumConverges.massEq p q

/-- Bound the sum of each sequence of exit costs by its final budget. -/
theorem SumConverges.expectation_le_of_sums {f : α → ℝ≥0∞} {g : β → ℝ≥0∞}
    {p q : ℕ → ℝ≥0∞} {a b : ℝ≥0∞}
    (left : (∑' n, p n) ≤ a) (right : (∑' n, q n) ≤ b) :
    SumConverges (fun n => Prob.expectationLe f g (p n) (q n)) (Prob.expectationLe f g a b) :=
  (SumConverges.expectation_le f g p q).consequence (fun _ => entail_refl _)
    (Prob.expectationLe_mono left right)

end RelOL.Generic

namespace RelOL.Prob

export Generic (SumConverges.massEq SumConverges.expectation_le SumConverges.expectation_eq
  SumConverges.lifted SumConverges.couple)

end RelOL.Prob
