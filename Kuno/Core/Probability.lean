import Kuno.Core.Calculus
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Basic.ENNReal.Operations

/-! # Discrete probability -/

/-! ## Extended nonnegative sums -/

section
open scoped ENNReal

namespace RelOL.Algebra

/-- Nonnegative sums commute with increasing sequential limits. -/
theorem ennreal_tsum_iSup_of_monotone {ι : Type*} (f : ℕ → ι → ℝ≥0∞) (hf : Monotone f) :
    (∑' i, ⨆ n, f n i) = ⨆ n, ∑' i, f n i := by
  simp only [tsum_eq_iSup_sum]
  simp_rw [ENNReal.finsetSum_iSup_of_monotone (fun a i j hij => hf hij a)]
  exact iSup_comm

noncomputable instance : SummationSemiring ℝ≥0∞ where
  sum f := ∑' i, f i
  sum_zero := tsum_zero
  sum_add _ _ := tsum_add
  sum_single j x := by
    classical
    simp
  sum_comm _ := tsum_comm
  sum_prod _ := tsum_prod'
  mul_sum _ _ := ENNReal.tsum_mul_left
  sum_mul _ _ := ENNReal.tsum_mul_right

/-- The chosen summation is `tsum`. -/
@[simp] theorem ennreal_sum_eq_tsum {ι : Type*} (f : ι → ℝ≥0∞) :
    SummationSemiring.sum f = ∑' i, f i := rfl

instance : PositiveSummation ℝ≥0∞ where
  sum_eq_zero _ := tsum_eq_zero_iff

instance : OmegaSummationSemiring ℝ≥0∞ where
  zero_eq_bot := rfl
  add_mono := add_le_add
  mul_mono := fun h₁ h₂ => mul_le_mul' h₁ h₂
  sum_mono := tsum_le_tsum
  sum_iSup := ennreal_tsum_iSup_of_monotone
  mul_iSup_left a f _ := ENNReal.mul_iSup a f
  mul_iSup_right f _ a := ENNReal.iSup_mul f a

end RelOL.Algebra
end

/-!
## Probability weights

Weights over the extended nonnegative reals. Normalization is a predicate
on total mass, so the same semantics also handles partial computations.
-/

section
universe u

open scoped ENNReal

namespace RelOL

/-- Outcome weights in `ℝ≥0∞`, allowing arbitrary total mass, including infinity. -/
abbrev Weight (α : Type u) : Type u := Algebra.Weighted.Weight ℝ≥0∞ α

namespace Weight

export Algebra.Weighted (pure bind mass support pure_apply mem_support_iff pure_bind bind_pure
  bind_assoc zero_bind bind_zero add_bind bind_add bind_congr_on_support
  exists_support_of_bind_ne_zero mass_zero mass_pure mass_add mass_bind mass_eq_zero_iff
  mem_support_bind_iff bind_mono bind_mono_left bind_le_bind_on_support mass_mono mass_iSup
  bind_iSup_left bind_iSup_right outcome_empty outcome_add outcome_pure outcome_bind)

variable {α β γ : Type u}

/-- The total mass is at most one. -/
def IsSubprob (μ : Weight α) : Prop := mass μ ≤ 1

/-- The total mass is exactly one. -/
def IsProbability (μ : Weight α) : Prop := mass μ = 1

theorem bind_apply (μ : Weight α) (k : α → Weight β) (b : β) :
    bind μ k b = ∑' a, μ a * k a b := rfl

theorem mass_eq_tsum (μ : Weight α) : mass μ = ∑' a, μ a := rfl

/-- Nonnegative sums commute with increasing sequential limits. -/
theorem tsum_iSup_of_monotone (f : ℕ → Weight α) (hf : Monotone f) :
    (∑' a, ⨆ n, f n a) = ⨆ n, ∑' a, f n a :=
  Algebra.ennreal_tsum_iSup_of_monotone f hf

@[simp] theorem support_pure (a : α) : support (pure a : Weight α) = {a} := by
  classical
  ext b
  simp [support, pure]

theorem smul_bind (r : ℝ≥0∞) (μ : Weight α) (k : α → Weight β) :
    bind (r • μ) k = r • bind μ k :=
  Algebra.Weighted.scale_bind r μ k

theorem mass_smul (r : ℝ≥0∞) (μ : Weight α) : mass (r • μ) = r * mass μ :=
  Algebra.Weighted.mass_scale r μ

@[simp] theorem isSubprob_zero : IsSubprob (0 : Weight α) := by simp [IsSubprob]

@[simp] theorem isSubprob_pure (a : α) : IsSubprob (pure a : Weight α) := by
  simp [IsSubprob]

@[simp] theorem isProbability_pure (a : α) : IsProbability (pure a : Weight α) :=
  mass_pure a

theorem IsProbability.isSubprob {μ : Weight α} (h : IsProbability μ) : IsSubprob μ :=
  le_of_eq h

/-- Sequencing by subprobability continuations cannot increase total mass. -/
theorem mass_bind_le_mass (μ : Weight α) (k : α → Weight β)
    (hk : ∀ a ∈ support μ, IsSubprob (k a)) : mass (bind μ k) ≤ mass μ := by
  rw [mass_bind, mass_eq_tsum, Algebra.ennreal_sum_eq_tsum]
  apply tsum_le_tsum
  intro a
  by_cases ha : μ a = 0
  · simp [ha]
  · simpa using mul_le_mul_right (hk a ha) (μ a)

theorem IsSubprob.bind_of_support {μ : Weight α} {k : α → Weight β}
    (hμ : IsSubprob μ) (hk : ∀ a ∈ support μ, IsSubprob (k a)) :
    IsSubprob (bind μ k) :=
  (mass_bind_le_mass μ k hk).trans hμ

theorem IsSubprob.bind {μ : Weight α} {k : α → Weight β}
    (hμ : IsSubprob μ) (hk : ∀ a, IsSubprob (k a)) : IsSubprob (bind μ k) :=
  hμ.bind_of_support fun a _ => hk a

/-- An increasing limit of subprobabilities remains a subprobability. -/
theorem IsSubprob.iSup {μ : ℕ → Weight α} (hμ : Monotone μ)
    (hmass : ∀ n, IsSubprob (μ n)) : IsSubprob (⨆ n, μ n) := by
  change mass (⨆ n, μ n) ≤ 1
  rw [mass_iSup μ hμ]
  exact iSup_le hmass

theorem mass_bind_of_isProbability (μ : Weight α) (k : α → Weight β)
    (hk : ∀ a ∈ support μ, IsProbability (k a)) : mass (bind μ k) = mass μ := by
  rw [mass_bind, mass_eq_tsum, Algebra.ennreal_sum_eq_tsum]
  apply tsum_congr
  intro a
  by_cases ha : μ a = 0
  · simp [ha]
  · rw [hk a ha, mul_one]

theorem IsProbability.bind {μ : Weight α} {k : α → Weight β}
    (hμ : IsProbability μ) (hk : ∀ a, IsProbability (k a)) : IsProbability (bind μ k) :=
  (mass_bind_of_isProbability μ k fun a _ => hk a).trans hμ

/-- The countable outcome sum of weights is the pointwise `tsum`. -/
theorem osum_eq_tsum (e : ℕ → Weight α) : OutcomeModel.osum e = fun a => ∑' n, e n a := by
  funext a
  simp only [OutcomeModel.osum, iSup_apply, Algebra.Weighted.psum_eq_sum, Finset.sum_apply]
  exact ENNReal.tsum_eq_iSup_nat.symm

/-- A sampled value that is never used scales the rest by its mass. -/
theorem bind_const (μ : Weight α) (ν : Weight β) : bind μ (fun _ => ν) = mass μ • ν := by
  funext b
  rw [bind_apply, ENNReal.tsum_mul_right, ← mass_eq_tsum]
  rfl

/-- A sampled value that is never used can be discarded when its weight has mass one. -/
theorem bind_const_of_isProbability (μ : Weight α) (hμ : IsProbability μ)
    (ν : Weight β) : bind μ (fun _ => ν) = ν := by
  rw [bind_const, show mass μ = 1 from hμ, one_smul]

/-- Expectation `∑' a, μ a * f a`. -/
noncomputable def expectation (μ : Weight α) (f : α → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' a, μ a * f a

@[simp] theorem expectation_pure (a : α) (f : α → ℝ≥0∞) :
    expectation (pure a) f = f a := by
  classical
  simp [expectation]

theorem expectation_const (μ : Weight α) (c : ℝ≥0∞) :
    expectation μ (fun _ => c) = mass μ * c := ENNReal.tsum_mul_right

/-- A zero terminal charge contributes nothing, even at infinite mass. -/
@[simp] theorem expectation_const_zero (μ : Weight α) : expectation μ (fun _ => 0) = 0 := by
  rw [expectation_const, mul_zero]

theorem expectation_add (μ ν : Weight α) (f : α → ℝ≥0∞) :
    expectation (μ + ν) f = expectation μ f + expectation ν f := by
  simp only [expectation, Pi.add_apply, add_mul, tsum_add]

theorem expectation_smul (r : ℝ≥0∞) (μ : Weight α) (f : α → ℝ≥0∞) :
    expectation (r • μ) f = r * expectation μ f := by
  simp only [expectation, Pi.smul_apply, smul_eq_mul, mul_assoc, ENNReal.tsum_mul_left]

theorem expectation_add_cost (μ : Weight α) (f g : α → ℝ≥0∞) :
    expectation μ (fun a => f a + g a) = expectation μ f + expectation μ g := by
  simp only [expectation, mul_add, tsum_add]

theorem expectation_bind (μ : Weight α) (k : α → Weight β) (f : β → ℝ≥0∞) :
    expectation (bind μ k) f = expectation μ (fun a => expectation (k a) f) := by
  simp only [expectation, bind_apply, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right,
    mul_assoc]
  exact tsum_comm

theorem expectation_pushforward (π : α → β) (μ : Weight α) (f : β → ℝ≥0∞) :
    expectation (Algebra.Weighted.pushforward π μ) f = expectation μ (fun a => f (π a)) := by
  simp only [Algebra.Weighted.pushforward, expectation_bind, expectation_pure]

theorem expectation_mono_on_support (μ : Weight α) {f g : α → ℝ≥0∞}
    (h : ∀ a ∈ support μ, f a ≤ g a) : expectation μ f ≤ expectation μ g := by
  apply tsum_le_tsum
  intro a
  by_cases ha : μ a = 0
  · simp [ha]
  · exact mul_le_mul_right (h a ha) _

/-- Nonnegative costs pass to the increasing limit of terminating executions. -/
theorem expectation_iSup (μ : Nat → Weight α) (hμ : Monotone μ) (f : α → ℝ≥0∞) :
    expectation (⨆ n, μ n) f = ⨆ n, expectation (μ n) f := by
  simp only [expectation, iSup_apply, ENNReal.iSup_mul]
  exact tsum_iSup_of_monotone _ (fun i j hij a => mul_le_mul_left (hμ hij a) _)

/-- Keep exactly the weight satisfying the predicate, without renormalizing. -/
noncomputable def restrict (μ : Weight α) (P : α → Prop) : Weight α := by
  classical
  exact fun a => if P a then μ a else 0

@[simp] theorem restrict_apply_pos {μ : Weight α} {P : α → Prop} {a : α}
    (ha : P a) : restrict μ P a = μ a := by
  classical
  simp only [restrict, ite_eq_left ha]

@[simp] theorem restrict_apply_neg {μ : Weight α} {P : α → Prop} {a : α}
    (ha : ¬ P a) : restrict μ P a = 0 := by
  classical
  simp only [restrict, ite_eq_right ha]

theorem restrict_add_compl (μ : Weight α) (P : α → Prop) :
    restrict μ P + restrict μ (fun a => ¬ P a) = μ := by
  classical
  funext a
  by_cases ha : P a <;> simp [restrict, ha]

end Weight
end RelOL
end

/-! ## Couplings and expectations -/

section
universe u

namespace RelOL.Prob

open scoped ENNReal

/-- A predicate over a pair of weighted outcomes. -/
abbrev RAssn (α β : Type u) := Generic.RAssn Weight α β

export Generic (entail rtop exactly oplus entail_refl exactly_self quadSem quadSem_exactly_iff
  couple couple_mono)

open RelOL.Algebra Algebra.Weighted

export Algebra.Weighted (margL margR IsCoupling Coupled margL_add margR_add margL_pure
  margR_pure mass_margL mass_margR IsCoupling.mass_eq Coupled.mass_eq IsCoupling.pure
  Coupled.pure IsCoupling.mono Coupled.mono IsCoupling.add Coupled.add
  IsCoupling.apply_eq_zero_of_not_rel diag margL_diag margR_diag isCoupling_diag Coupled.refl
  IsCoupling.eq coupled_eq_iff margL_bind margR_bind bind_fst bind_snd IsCoupling.bind
  Coupled.bind IsCoupling.swap Coupled.swap pushforward pushforward_zero pushforward_pure
  pushforward_add pushforward_bind bind_pushforward pushforward_pushforward pushforward_iSup
  pushforward_fst pushforward_snd mass_pushforward Coupled.of_pushforward Coupled.pushforward)

end RelOL.Prob

namespace RelOL.Algebra.Weighted

open scoped ENNReal

variable {α β : Type u}

/-- The support of the left marginal. -/
theorem mem_support_margL_iff (J : RelOL.Weight (α × β)) (a : α) :
    a ∈ support (margL J) ↔ ∃ b, (a, b) ∈ support J := by
  classical
  simp [support, margL, tsum_eq_zero_iff]

/-- The support of the right marginal. -/
theorem mem_support_margR_iff (J : RelOL.Weight (α × β)) (b : β) :
    b ∈ support (margR J) ↔ ∃ a, (a, b) ∈ support J := by
  classical
  simp [support, margR, tsum_eq_zero_iff]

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
        not_forall.mp fun hall => hrow (tsum_eq_zero_iff.mpr hall)
      have hcol : margR J b' ≠ 0 := by
        intro hzero
        exact hab' ((tsum_eq_zero_iff.mp hzero) a)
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
        simpa only [Weight.IsProbability, Weight.mass_eq_tsum, margR, J, ite_true,
          Weight.pure_apply, Algebra.ennreal_sum_eq_tsum] using hprob
      · simp [margR, J, Weight.pure, hb, Algebra.ennreal_sum_eq_tsum]
    · intro a b' hab
      by_cases hb : b' = b
      · subst b'
        exact hrel a (by simpa only [Weight.mem_support_iff, J, ite_true] using hab)
      · exact (hab (by simp [J, hb])).elim

/-- A point mass couples with `ν` iff `ν` is a probability distribution supported on `R a`. -/
theorem Coupled.pure_left_iff {R : α → β → Prop} {a : α} {ν : RelOL.Weight β} :
    Coupled R (Weight.pure a) ν ↔
      Weight.IsProbability ν ∧ ∀ b ∈ Weight.support ν, R a b :=
  ⟨fun h => Coupled.pure_right_iff.mp h.swap, fun h => (Coupled.pure_right_iff.mpr h).swap⟩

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
    · simpa only [margL, Weight.restrict, ite_eq_left ha] using congrFun hJ.margL_eq a
    · simp [margL, Weight.restrict, ha]
  · funext b
    change (∑' a, if P a then J (a, b) else 0) = if Q b then ν b else 0
    simp_rw [hshift]
    by_cases hb : Q b
    · simpa only [ite_eq_left hb, margR, Algebra.ennreal_sum_eq_tsum] using congrFun hJ.margR_eq b
    · simp [hb]
  · intro a b hab
    have hp : P a := by
      by_contra hn
      simp only [Weight.restrict, ite_eq_right hn, ne_eq, not_true_eq_false] at hab
    have hj : J (a, b) ≠ 0 := by simpa only [Weight.restrict, ite_eq_left hp] using hab
    exact ⟨hJ.supported a b hj, hp, (hsync a b (hJ.supported a b hj)).mp hp⟩

theorem Coupled.restrict {R : α → β → Prop} {μ : RelOL.Weight α} {ν : RelOL.Weight β}
    (h : Coupled R μ ν) (P : α → Prop) (Q : β → Prop)
    (hsync : ∀ a b, R a b → (P a ↔ Q b)) :
    Coupled (fun a b => R a b ∧ P a ∧ Q b) (Weight.restrict μ P) (Weight.restrict ν Q) := by
  obtain ⟨J, hJ⟩ := h
  exact ⟨_, hJ.restrict P Q hsync⟩

theorem expectation_margL (J : RelOL.Weight (α × β)) (f : α → ℝ≥0∞) :
    Weight.expectation (margL J) f = Weight.expectation J (fun p => f p.1) := by
  simp only [Weight.expectation, margL, Algebra.ennreal_sum_eq_tsum, ENNReal.tsum_mul_right,
    tsum_prod']

theorem expectation_margR (J : RelOL.Weight (α × β)) (f : β → ℝ≥0∞) :
    Weight.expectation (margR J) f = Weight.expectation J (fun p => f p.2) := by
  simp only [Weight.expectation, margR, Algebra.ennreal_sum_eq_tsum, tsum_prod']
  simp_rw [← ENNReal.tsum_mul_right]
  exact tsum_comm

theorem Coupled.expectation_le {R : α → β → Prop} {μ : RelOL.Weight α} {ν : RelOL.Weight β}
    (H : Coupled R μ ν) (f : α → ℝ≥0∞) (g : β → ℝ≥0∞) (h : ∀ a b, R a b → f a ≤ g b) :
    Weight.expectation μ f ≤ Weight.expectation ν g := by
  obtain ⟨J, hJ⟩ := H
  rw [← hJ.margL_eq, ← hJ.margR_eq, expectation_margL, expectation_margR]
  exact Weight.expectation_mono_on_support J (fun p hp => h p.1 p.2 (hJ.supported _ _ hp))

end RelOL.Algebra.Weighted

namespace RelOL.Prob

open scoped ENNReal

export Algebra.Weighted (pushforward_smul Coupled.pure_right_iff Coupled.pure_left_iff
  IsCoupling.restrict Coupled.restrict expectation_margL expectation_margR
  Coupled.expectation_le)

variable {α β : Type u}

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

namespace RelOL

open scoped ENNReal

variable {α β : Type u}

/-- Sum joints layer by layer, preserving both of the summed marginals. -/
theorem Prob.isCoupling_osum {R : α → β → Prop} {e : ℕ → Weight α} {e' : ℕ → Weight β}
    {J : ℕ → Weight (α × β)} (hJ : ∀ n, Prob.IsCoupling R (e n) (e' n) (J n)) :
    Prob.IsCoupling R (OutcomeModel.osum e) (OutcomeModel.osum e') (OutcomeModel.osum J) := by
  classical
  simp only [Weight.osum_eq_tsum]
  constructor
  · funext a
    change (∑' b, ∑' n, J n (a, b)) = ∑' n, e n a
    rw [tsum_comm]
    exact tsum_congr fun n => congrFun (hJ n).margL_eq a
  · funext b
    change (∑' a, ∑' n, J n (a, b)) = ∑' n, e' n b
    rw [tsum_comm]
    exact tsum_congr fun n => congrFun (hJ n).margR_eq b
  · intro a b hab
    by_contra hR
    exact hab (tsum_eq_zero_iff.mpr fun n => (hJ n).apply_eq_zero_of_not_rel hR)

end RelOL

namespace RelOL.Generic.SumConverges

open scoped ENNReal

variable {α β : Type u}

/-- A fixed reconstruction kernel survives the sum. -/
theorem lifted (B : α → RelOL.Weight β) :
    SumConverges (fun _ => Generic.lifted B) (Generic.lifted B) := by
  intro e e' he
  change OutcomeModel.osum e' = Weight.bind (OutcomeModel.osum e) B
  simp only [Weight.osum_eq_tsum]
  funext b
  simp only [Weight.bind_apply, ← ENNReal.tsum_mul_right]
  rw [tsum_comm]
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

end RelOL.Generic

namespace RelOL.Prob

export Generic (SumConverges.lifted SumConverges.couple)

end RelOL.Prob
end

/-! ## Probabilistic commands -/

section
universe u

namespace RelOL.Prob

open scoped ENNReal

/-- Probabilistic commands. -/
abbrev Cmd (α : Type u) := Generic.Cmd Weight α

export Generic (sem sem_act sem_choice sem_while sem_ite_pos sem_ite_neg quad quad_skip
  quad_seq quad_swap quad_choice loopIter loopSem loopIter_mono_succ loopIter_monotone
  loopIter_le_loopSem loopSem_eq_iSup loopSem_eq_iSup_succ SumConverges SumConverges.and
  SumConverges.exactly bind_loopSem_eq_osum quad_while_fam prhl prhl_iff_quad quad_couple
  lifted lifted_pure quad_lifted quad_lifted_iff quad_lifted_while)

export Algebra.Weighted (loopIter_zero loopIter_succ_pos loopIter_succ_neg loopSem_pos
  loopSem_neg loopIter_support_invariant loopSem_support_invariant
  loopSem_apply_eq_zero_of_guard bind_loopIter_le_observer bind_loopSem_ranked
  bind_loopSem_reconstruction supportedIn_iff)

export OutcomeModel (SupportedIn)

variable {α : Type u}

namespace Cmd

/-- Draw the next state from a kernel. -/
def sample (k : α → Weight α) : Cmd α := .act k

/-- Every primitive is a probability kernel, and there is no additive choice. -/
def Normalized : Cmd α → Prop
  | .skip => True
  | .act k => ∀ s, Weight.IsProbability (k s)
  | .seq c d => Normalized c ∧ Normalized d
  | .ite _ c d => Normalized c ∧ Normalized d
  | .choice _ _ => False
  | .while _ c => Normalized c

@[simp] theorem normalized_assign (f : α → α) : Normalized (.assign f : Cmd α) :=
  fun s => Weight.isProbability_pure (f s)

@[simp] theorem normalized_sample {k : α → Weight α} :
    (sample k).Normalized ↔ ∀ s, Weight.IsProbability (k s) := Iff.rfl

end Cmd

noncomputable section

@[simp] theorem sem_skip (s : α) : sem (.skip : Cmd α) s = Weight.pure s := rfl

@[simp] theorem sem_assign (f : α → α) (s : α) :
    sem (.assign f : Cmd α) s = Weight.pure (f s) := rfl

@[simp] theorem sem_sample (k : α → Weight α) (s : α) : sem (Cmd.sample k) s = k s := rfl

@[simp] theorem sem_seq (c d : Cmd α) (s : α) :
    sem (.seq c d) s = Weight.bind (sem c s) (sem d) := rfl

/-- Run a command on an input weight. -/
def semLift (c : Cmd α) (μ : Weight α) : Weight α := Weight.bind μ (sem c)

@[simp] theorem semLift_pure (c : Cmd α) (s : α) :
    semLift c (Weight.pure s) = sem c s := Weight.pure_bind s (sem c)

@[simp] theorem semLift_skip (μ : Weight α) : semLift .skip μ = μ := Weight.bind_pure μ

@[simp] theorem semLift_seq (c d : Cmd α) (μ : Weight α) :
    semLift (.seq c d) μ = semLift d (semLift c μ) :=
  (Weight.bind_assoc μ (sem c) (sem d)).symm

theorem loopIter_isSubprob (g : α → Prop) (k : α → Weight α)
    (hk : ∀ s, Weight.IsSubprob (k s)) (n : ℕ) (s : α) :
    Weight.IsSubprob (loopIter g k n s) := by
  induction n generalizing s with
  | zero => exact Weight.isSubprob_zero
  | succ n ih =>
    by_cases hg : g s
    · rw [loopIter_succ_pos hg]
      exact (hk s).bind ih
    · rw [loopIter_succ_neg hg]
      exact Weight.isSubprob_pure s

/-- A loop of subprobability kernels is a subprobability kernel. -/
theorem loopSem_isSubprob (g : α → Prop) (k : α → Weight α)
    (hk : ∀ s, Weight.IsSubprob (k s)) (s : α) : Weight.IsSubprob (loopSem g k s) :=
  Weight.IsSubprob.iSup (fun _ _ h => loopIter_monotone g k h s)
    (fun n => loopIter_isSubprob g k hk n s)

theorem sem_while_pos {g : α → Prop} {s : α} (h : g s) (c : Cmd α) :
    sem (.while g c) s = semLift (.while g c) (sem c s) := loopSem_pos h _

theorem sem_while_neg {g : α → Prop} {s : α} (h : ¬ g s) (c : Cmd α) :
    sem (.while g c) s = Weight.pure s := loopSem_neg h _

/-- A normalized command yields a subprobability from each state. -/
theorem sem_isSubprob {c : Cmd α} (hc : c.Normalized) (s : α) :
    Weight.IsSubprob (sem c s) := by
  induction c generalizing s with
  | skip => exact Weight.isSubprob_pure s
  | act k => exact (hc s).isSubprob
  | seq c d ihc ihd => exact (ihc hc.1 s).bind (ihd hc.2)
  | ite g c d ihc ihd =>
    by_cases h : g s
    · simpa only [sem_ite_pos h] using ihc hc.1 s
    · simpa only [sem_ite_neg h] using ihd hc.2 s
  | choice _ _ _ _ => exact hc.elim
  | «while» g c ih => exact loopSem_isSubprob g (sem c) (ih hc) s

end

end RelOL.Prob

namespace RelOL.Generic.Derives

open scoped ENNReal

variable {α β : Type u} {R S : α → β → Prop} {g : α → Prop} {h : β → Prop}
variable {c c' : Prob.Cmd α} {d d' : Prob.Cmd β}

/-- Synchronize conditionals by partitioning the input joint on its guard. -/
theorem couple_ite (sync : ∀ a b, R a b → (g a ↔ h b))
    (yes : Derives (couple fun a b => R a b ∧ g a ∧ h b) c d (couple S))
    (no : Derives (couple fun a b => R a b ∧ ¬ g a ∧ ¬ h b) c' d' (couple S)) :
    Derives (couple R) (.ite g c c') (.ite h d d') (couple S) :=
  consequence (Prob.couple_partition sync)
    (ite (Prob.couple_onSupport fun _ _ r => r.2)
      (Prob.couple_onSupport fun _ _ r => r.2) yes no) (couple_split S)

/-- Synchronized loop coupling from the family rule. Restriction supplies
the active and exit joints, and countable summation combines the exits. -/
theorem couple_while (sync : ∀ a b, R a b → (g a ↔ h b))
    (body : Derives (couple fun a b => R a b ∧ g a ∧ h b) c d (couple R)) :
    Derives (couple R) (.while g c) (.while h d)
      (couple fun a b => R a b ∧ ¬ g a ∧ ¬ h b) :=
  while_closed (Prob.couple_partition sync)
    (Prob.couple_onSupport fun _ _ r => r.2) (Prob.couple_onSupport fun _ _ r => r.2)
    body

/-- Use an explicit invariant between a stronger entry relation and a weaker
exit relation. Only the body premise is a program judgment. -/
theorem couple_while_inv (I : α → β → Prop)
    (init : ∀ a b, R a b → I a b)
    (sync : ∀ a b, I a b → (g a ↔ h b))
    (body : Derives (couple fun a b => I a b ∧ g a ∧ h b) c d (couple I))
    (exit : ∀ a b, I a b → ¬ g a → ¬ h b → S a b) :
    Derives (couple R) (.while g c) (.while h d) (couple S) :=
  consequence (couple_mono init) (couple_while sync body)
    (couple_mono fun a b r => exit a b r.1 r.2.1 r.2.2)

end RelOL.Generic.Derives
end

/-! ## Independent finite samples -/

section
universe u

namespace RelOL.Prob

variable {α β σ τ : Type u}

/-- `n` independent draws from `μ`. -/
noncomputable def iid (μ : Weight α) : Nat → Weight (List α)
  | 0 => Weight.pure []
  | n + 1 => Weight.bind μ fun a => pushforward (a :: ·) (iid μ n)

/-- Independent draws from a probability law have total mass one. -/
theorem iid_probability {μ : Weight α} (hμ : Weight.IsProbability μ) (n : Nat) :
    Weight.IsProbability (iid μ n) := by
  induction n with
  | zero => exact Weight.isProbability_pure _
  | succ n ih =>
    exact hμ.bind fun _ => by simpa only [Weight.IsProbability, mass_pushforward] using ih

/-- Draw from a state-dependent law and update the store with the result. -/
noncomputable def Cmd.draw (law : σ → Weight α) (put : σ → α → σ) : Cmd σ :=
  .sample fun s => pushforward (put s) (law s)

/-- Updating the store after a draw preserves its total mass. -/
@[simp] theorem Cmd.normalized_draw {law : σ → Weight α} {put : σ → α → σ} :
    (Cmd.draw law put).Normalized ↔ ∀ s, Weight.IsProbability (law s) := by
  simp only [Cmd.draw, Cmd.normalized_sample, Weight.IsProbability, mass_pushforward]

/-- A bijection that matches point weights transports the entire distribution. -/
theorem pushforward_equiv {μ : Weight α} {ν : Weight β} (e : α ≃ β)
    (weights : ∀ a, μ a = ν (e a)) : pushforward e μ = ν := by
  classical
  funext b
  rw [pushforward, Weight.bind_apply]
  calc
    _ = ∑' a, ν (e a) * Weight.pure (e a) b := tsum_congr fun a => by rw [weights a]
    _ = ∑' t, ν t * Weight.pure t b := e.tsum_eq (fun t => ν t * Weight.pure t b)
    _ = ν b := by rw [← Weight.bind_apply, Weight.bind_pure]

/-- The bijection rule for two laws. Only supported draws need satisfy the
relation, while weight matching must account for both full marginals. -/
theorem coupled_bijection {μ : Weight α} {ν : Weight β} {R : α → β → Prop} (e : α ≃ β)
    (weights : ∀ a, μ a = ν (e a)) (rel : ∀ a ∈ Weight.support μ, R a (e a)) :
    Coupled R μ ν :=
  (Coupled.of_pushforward (R := flip R) e (pushforward_equiv e weights) rel).swap

/-- Identity coupling with evidence that the shared draw has positive weight. -/
theorem coupled_identity (μ : Weight α) :
    Coupled (fun a b => a = b ∧ a ∈ Weight.support μ) μ μ :=
  coupled_bijection (Equiv.refl _) (fun _ => rfl) (fun _ ha => ⟨rfl, ha⟩)

/-- Two updates on the same random value need only agree on its support. -/
theorem coupled_same_draw {μ : Weight α} {f : α → σ} {g : α → τ} {R : σ → τ → Prop}
    (rel : ∀ a ∈ Weight.support μ, R (f a) (g a)) :
    Coupled R (pushforward f μ) (pushforward g μ) :=
  (coupled_identity μ).pushforward f g (by rintro a _ ⟨rfl, ha⟩; exact rel _ ha)

end RelOL.Prob
end

/-! ## Uniform words -/

namespace Kuno
open RelOL RelOL.Prob
open scoped ENNReal
noncomputable section

variable {M : ℕ}

/-- The uniform word law, with positive radix required for normalization. -/
def uniform (M : ℕ) : Weight (Fin M) := fun _ => (M : ℝ≥0∞)⁻¹

theorem uniform_prob (hM : 0 < M) : Weight.IsProbability (uniform M) := by
  simp only [Weight.IsProbability, Weight.mass_eq_tsum, tsum_fintype, uniform,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast hM.ne') (by simp)

end
end Kuno

/-! ## Conditioning -/

section
open scoped ENNReal

namespace RelOL.Prob
noncomputable section
universe u
variable {α β : Type u} {μ : Weight α}

/-- Discarding outcomes never increases their weight. -/
theorem restrict_le (w : Weight α) (A : α → Prop) : Weight.restrict w A ≤ w := by
  intro x
  by_cases h : A x <;> simp [Weight.restrict, h]

/-- Normalize a raw weight by its total mass. -/
def normalize (μ : Weight α) : Weight α := (Weight.mass μ)⁻¹ • μ

/-- A positive finite branch normalizes to a probability distribution. -/
theorem normalize_probability (pos : 0 < Weight.mass μ) (fin : Weight.mass μ ≠ ∞) :
    Weight.IsProbability (normalize μ) := by
  rw [Weight.IsProbability, normalize, Weight.mass_smul, ENNReal.inv_mul_cancel pos.ne' fin]

/-- Reattaching the branch weight recovers even a zero branch. -/
theorem mass_smul_normalize (fin : Weight.mass μ ≠ ∞) :
    Weight.mass μ • normalize μ = μ := by
  by_cases h : Weight.mass μ = 0
  · rw [h, zero_smul, (Weight.mass_eq_zero_iff μ).mp h]
  · rw [normalize, smul_smul, ENNReal.mul_inv_cancel h fin, one_smul]

/-- The conditional law for one value of a deterministic observation. -/
def fiberLaw (μ : Weight α) (f : α → β) (b : β) : Weight α :=
  normalize (Weight.restrict μ fun a => f a = b)

/-- The weight of a reported label is exactly the mass of its fiber. -/
theorem pushforward_apply (μ : Weight α) (f : α → β) (b : β) :
    pushforward f μ b = Weight.mass (Weight.restrict μ fun a => f a = b) := by
  classical
  rw [pushforward, Weight.bind_apply, Weight.mass_eq_tsum]
  apply tsum_congr
  intro a
  by_cases e : f a = b
  · simp [Weight.pure, Weight.restrict, e]
  · simp [Weight.pure, Weight.restrict, e, Ne.symm e]

/-- First sample a label, then draw within its fiber. Zero-mass labels
contribute zero. The label and sample spaces need not be finite. -/
theorem bind_fiberLaw (f : α → β) (fin : Weight.mass μ ≠ ∞) :
    Weight.bind (pushforward f μ) (fiberLaw μ f) = μ := by
  classical
  have piece (b : β) :
      pushforward f μ b • fiberLaw μ f b = Weight.restrict μ (fun a => f a = b) := by
    rw [pushforward_apply, fiberLaw]
    apply mass_smul_normalize
    exact ne_top_of_le_ne_top fin (Weight.mass_mono (restrict_le μ _))
  funext a
  rw [Weight.bind_apply, tsum_eq_single (f a)]
  · exact (congrFun (piece (f a)) a).trans (Weight.restrict_apply_pos rfl)
  · intro b hb
    exact (congrFun (piece b) a).trans (Weight.restrict_apply_neg (Ne.symm hb))

end
end RelOL.Prob
end

/-!
## Observations

Observation equality via conditional couplings and independent repetitions.
-/

section
open scoped ENNReal
namespace RelOL.Prob
noncomputable section
universe u

variable {α β γ : Type u} {μ : Weight α} {ν : Weight β}

/-- Condition on a reachable finite-mass label. The resulting distribution
has unit mass and every outcome in its support reports that label. -/
theorem fiberLaw_spec (f : α → γ) (fin : Weight.mass μ ≠ ∞)
    {y : γ} (hy : y ∈ Weight.support (pushforward f μ)) :
    Weight.IsProbability (fiberLaw μ f y) ∧
    ∀ x ∈ Weight.support (fiberLaw μ f y), f x = y := by
  rw [Weight.mem_support_iff, pushforward_apply] at hy
  refine ⟨normalize_probability (pos_of_ne_zero hy)
    (ne_top_of_le_ne_top fin (Weight.mass_mono (restrict_le μ _))), ?_⟩
  intro x hx
  by_contra h
  exact hx (by simp [fiberLaw, normalize, h])

/-- Equality of visible subdistributions is equivalent to the existence of
a joint law matching the observations, even on infinite state spaces. -/
theorem coupled_observe_iff (f : α → γ) (g : β → γ) (fin : Weight.mass ν ≠ ∞) :
    Coupled (fun x y => f x = g y) μ ν ↔ pushforward f μ = pushforward g ν := by
  refine ⟨fun h => coupled_eq_iff.mp (h.pushforward f g fun _ _ e => e), fun eq => ?_⟩
  have recover : Weight.bind μ (fun x => fiberLaw ν g (f x)) = ν := by
    rw [← bind_pushforward f μ (fiberLaw ν g), eq, bind_fiberLaw g fin]
  have joint := (coupled_identity μ).bind Weight.pure (fun x => fiberLaw ν g (f x))
    (S := fun x y => f x = g y) (by
      rintro x _ ⟨rfl, hx⟩
      have hy : f x ∈ Weight.support (pushforward g ν) := by
        rw [← eq, pushforward, Weight.mem_support_bind_iff]
        exact ⟨x, hx, by simp⟩
      obtain ⟨one, support⟩ := fiberLaw_spec g fin hy
      exact Coupled.pure_left_iff.mpr ⟨one, fun y h => (support y h).symm⟩)
  rwa [Weight.bind_pure, recover] at joint

/-- Couple two buffers by independent copies of a one-draw coupling. -/
theorem coupled_iid {R : α → β → Prop} (pair : Coupled R μ ν) (k : ℕ) :
    Coupled (List.Forall₂ R) (iid μ k) (iid ν k) := by
  induction k with
  | zero => exact Coupled.pure .nil
  | succ k ih =>
    rw [iid, iid]
    exact pair.bind _ _ fun x y h =>
      ih.pushforward (x :: ·) (y :: ·) fun _ _ tail => .cons h tail

end
end RelOL.Prob
end
