import RelationalOutcomeLogic.Algebra.Weighted
import RelationalOutcomeLogic.Algebra.Instances

/-!
# Probability weights

`Weight α` is the weighted model over `ℝ≥0∞`. This module adds subprobabilities,
expectations and restriction.
-/

universe u

open scoped ENNReal

/-!
## Probability weights

`Weight α` is `Weighted.Weight ℝ≥0∞ α`: arbitrary extended nonnegative weights,
with the generic `pure`, `bind`, `mass`, and `support`. Probability and
subprobability are predicates on mass; unrestricted addition can exceed one.

This part adds only what needs `ℝ≥0∞`: `tsum` forms, scalar multiplication by `•`,
mass bounds, commutation and discarding of samples.
-/

namespace RelOL

/-- Outcome weights in `ℝ≥0∞`, allowing arbitrary total mass, including infinity. -/
abbrev Weight (α : Type u) : Type u := Algebra.Weighted.Weight ℝ≥0∞ α

namespace Weight

export Algebra.Weighted (pure bind mass support pure_apply mem_support_iff pure_bind
  bind_pure bind_assoc zero_bind bind_zero add_bind bind_add bind_congr_on_support
  exists_support_of_bind_ne_zero mass_zero mass_pure mass_add mass_bind
  mass_eq_zero_iff mem_support_bind_iff bind_mono bind_mono_left bind_mono_right
  bind_le_bind_on_support mass_mono mass_iSup bind_iSup_left bind_iSup_right
  eventMass eventMass_empty eventMass_singleton eventMass_zero eventMass_univ eventMass_mono
  eventMass_mono_set eventMass_le_mass eventMass_add outcome_empty outcome_add outcome_pure
  outcome_bind)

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

@[simp] theorem support_zero : support (0 : Weight α) = ∅ := by
  ext a
  simp [support]

@[simp] theorem support_pure (a : α) : support (pure a : Weight α) = {a} := by
  classical
  ext b
  simp [support, pure]

@[simp] theorem support_add (μ ν : Weight α) :
    support (μ + ν) = support μ ∪ support ν := by
  ext a
  simp only [support, Set.mem_setOf_eq, Pi.add_apply, ne_eq, add_eq_zero,
    not_and_or, Set.mem_union]

theorem support_bind (μ : Weight α) (k : α → Weight β) :
    support (bind μ k) = ⋃ a ∈ support μ, support (k a) := by
  ext b
  simp only [mem_support_bind_iff, Set.mem_iUnion, exists_prop]

/-- The support of a scaled weight. -/
@[simp] theorem mem_support_smul_iff (r : ℝ≥0∞) (μ : Weight α) (a : α) :
    a ∈ support (r • μ) ↔ r ≠ 0 ∧ a ∈ support μ := by
  simp [support, not_or]

theorem support_smul_of_ne_zero {r : ℝ≥0∞} (hr : r ≠ 0) (μ : Weight α) :
    support (r • μ) = support μ := by
  ext a
  simp [hr]

/-- Push a universal support obligation through a kernel. -/
theorem forall_support_bind (μ : Weight α) (k : α → Weight β) (P : β → Prop) :
    (∀ b ∈ support (bind μ k), P b) ↔ ∀ a ∈ support μ, ∀ b ∈ support (k a), P b := by
  constructor
  · exact fun h a ha b hb => h b ((mem_support_bind_iff _ _ _).mpr ⟨a, ha, hb⟩)
  · intro h b hb
    obtain ⟨a, ha, ht⟩ := (mem_support_bind_iff _ _ _).mp hb
    exact h a ha b ht

/-- Scaling creates no new support. The zero scalar has empty support. -/
theorem forall_support_smul (r : ℝ≥0∞) (μ : Weight α) (P : α → Prop) :
    (∀ a ∈ support (r • μ), P a) ↔ (r ≠ 0 → ∀ a ∈ support μ, P a) := by
  simp only [mem_support_smul_iff]
  exact ⟨fun h hr a ha => h a ⟨hr, ha⟩, fun h a ha => h ha.1 a ha.2⟩

/-- Check support on the two summands separately. -/
theorem forall_support_add (μ ν : Weight α) (P : α → Prop) :
    (∀ a ∈ support (μ + ν), P a) ↔
      (∀ a ∈ support μ, P a) ∧ (∀ a ∈ support ν, P a) := by
  rw [support_add]
  exact ⟨fun h => ⟨fun a ha => h a (.inl ha), fun a ha => h a (.inr ha)⟩,
    fun h a ha => Or.elim ha (h.1 a) (h.2 a)⟩

theorem smul_bind (r : ℝ≥0∞) (μ : Weight α) (k : α → Weight β) :
    bind (r • μ) k = r • bind μ k :=
  Algebra.Weighted.scale_bind r μ k

theorem bind_smul (r : ℝ≥0∞) (μ : Weight α) (k : α → Weight β) :
    bind μ (fun a => r • k a) = r • bind μ k :=
  Algebra.Weighted.bind_scale_of_commute μ k r fun _ => Commute.all _ _

theorem mass_smul (r : ℝ≥0∞) (μ : Weight α) : mass (r • μ) = r * mass μ :=
  Algebra.Weighted.mass_scale r μ

/-- Reordering independent samples needs commutative multiplication. -/
theorem bind_comm (μ : Weight α) (ν : Weight β) (f : α → β → Weight γ) :
    bind μ (fun a => bind ν (f a)) = bind ν (fun b => bind μ (fun a => f a b)) := by
  funext c
  simp only [bind_apply, ← ENNReal.tsum_mul_left, ← mul_assoc]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun b => tsum_congr fun a => ?_
  rw [mul_comm (μ a) (ν b)]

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
  apply ENNReal.tsum_le_tsum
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

open scoped Classical in
@[simp] theorem eventMass_pure (a : α) (A : Finset α) :
    eventMass (pure a : Weight α) A = if a ∈ A then 1 else 0 := by
  simp [Algebra.Weighted.eventMass, pure]

theorem eventMass_smul (r : ℝ≥0∞) (μ : Weight α) (A : Finset α) :
    eventMass (r • μ) A = r * eventMass μ A := by
  simp only [Algebra.Weighted.eventMass, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

/-- A sampled value that is never used scales the rest by its mass. -/
theorem bind_const (μ : Weight α) (ν : Weight β) : bind μ (fun _ => ν) = mass μ • ν := by
  funext b
  rw [bind_apply, ENNReal.tsum_mul_right, ← mass_eq_tsum]
  rfl

/-- A sampled value that is never used can be discarded when its weight has mass one. -/
theorem bind_const_of_isProbability (μ : Weight α) (hμ : IsProbability μ)
    (ν : Weight β) : bind μ (fun _ => ν) = ν := by
  rw [bind_const, show mass μ = 1 from hμ, one_smul]

end Weight
end RelOL

/-!
## Nonnegative expectations of discrete outcome weights

Expectation is an unnormalized weighted sum. It records abstract operation costs;
interpreting those costs as physical runtime requires an additional model.
All laws allow infinite weights and values. Probability is needed only when a
constant bound is turned into an unscaled expectation bound.
-/

namespace RelOL.Weight

open scoped ENNReal

variable {α β : Type u}

/-- Expectation `∑' a, μ a * f a`. -/
noncomputable def expectation (μ : Weight α) (f : α → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' a, μ a * f a

@[simp] theorem expectation_pure (a : α) (f : α → ℝ≥0∞) :
    expectation (pure a) f = f a := by
  classical
  simp [expectation]

@[simp] theorem expectation_zero (f : α → ℝ≥0∞) : expectation 0 f = 0 := by
  simp [expectation]

theorem expectation_const (μ : Weight α) (c : ℝ≥0∞) :
    expectation μ (fun _ => c) = mass μ * c := ENNReal.tsum_mul_right

/-- A zero terminal charge contributes nothing, even at infinite mass. -/
@[simp] theorem expectation_const_zero (μ : Weight α) : expectation μ (fun _ => 0) = 0 := by
  rw [expectation_const, mul_zero]

theorem expectation_add (μ ν : Weight α) (f : α → ℝ≥0∞) :
    expectation (μ + ν) f = expectation μ f + expectation ν f := by
  simp only [expectation, Pi.add_apply, add_mul, ENNReal.tsum_add]

theorem expectation_smul (r : ℝ≥0∞) (μ : Weight α) (f : α → ℝ≥0∞) :
    expectation (r • μ) f = r * expectation μ f := by
  simp only [expectation, Pi.smul_apply, smul_eq_mul, mul_assoc, ENNReal.tsum_mul_left]

theorem expectation_add_cost (μ : Weight α) (f g : α → ℝ≥0∞) :
    expectation μ (fun a => f a + g a) = expectation μ f + expectation μ g := by
  simp only [expectation, mul_add, ENNReal.tsum_add]

theorem expectation_finset_sum_cost {ι : Type*} (s : Finset ι)
    (μ : Weight α) (f : ι → α → ℝ≥0∞) :
    expectation μ (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, expectation μ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [expectation]
  | @insert i s hi ih => simp only [Finset.sum_insert hi, expectation_add_cost, ih]

theorem expectation_bind (μ : Weight α) (k : α → Weight β) (f : β → ℝ≥0∞) :
    expectation (bind μ k) f = expectation μ (fun a => expectation (k a) f) := by
  simp only [expectation, bind_apply, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right,
    mul_assoc]
  exact ENNReal.tsum_comm

theorem expectation_pushforward (π : α → β) (μ : Weight α) (f : β → ℝ≥0∞) :
    expectation (Algebra.Weighted.pushforward π μ) f = expectation μ (fun a => f (π a)) := by
  simp only [Algebra.Weighted.pushforward, expectation_bind, expectation_pure]

theorem expectation_mono_on_support (μ : Weight α) {f g : α → ℝ≥0∞}
    (h : ∀ a ∈ support μ, f a ≤ g a) : expectation μ f ≤ expectation μ g := by
  apply ENNReal.tsum_le_tsum
  intro a
  by_cases ha : μ a = 0
  · simp [ha]
  · exact mul_le_mul_right (h a ha) _

/-- Enlarging an outcome weight can only increase a nonnegative expectation. -/
theorem expectation_mono_weight {μ ν : Weight α} (h : μ ≤ ν) (f : α → ℝ≥0∞) :
    expectation μ f ≤ expectation ν f :=
  ENNReal.tsum_le_tsum (fun a => mul_le_mul_left (h a) _)

/-- Nonnegative costs pass to the increasing limit of terminating executions. -/
theorem expectation_iSup (μ : Nat → Weight α) (hμ : Monotone μ) (f : α → ℝ≥0∞) :
    expectation (⨆ n, μ n) f = ⨆ n, expectation (μ n) f := by
  simp only [expectation, iSup_apply, ENNReal.iSup_mul]
  exact tsum_iSup_of_monotone _ (fun i j hij a => mul_le_mul_left (hμ hij a) _)

theorem expectation_congr_on_support (μ : Weight α) {f g : α → ℝ≥0∞}
    (h : ∀ a ∈ support μ, f a = g a) : expectation μ f = expectation μ g := by
  apply le_antisymm
  · exact expectation_mono_on_support μ (fun a ha => (h a ha).le)
  · exact expectation_mono_on_support μ (fun a ha => (h a ha).ge)

theorem expectation_le_of_bound {μ : Weight α} (hμ : IsProbability μ)
    {f : α → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ a ∈ support μ, f a ≤ c) :
    expectation μ f ≤ c := by
  calc
    expectation μ f ≤ expectation μ (fun _ => c) := expectation_mono_on_support μ h
    _ = c := by rw [expectation_const, hμ, one_mul]

end RelOL.Weight

/-! ## Restriction

`restrict μ P` keeps the weight on `P` without renormalizing.
-/

namespace RelOL.Weight

open scoped ENNReal

variable {α : Type u}

/-- Keep exactly the weight satisfying the predicate, without renormalizing. -/
noncomputable def restrict (μ : Weight α) (P : α → Prop) : Weight α := by
  classical
  exact fun a => if P a then μ a else 0

@[simp] theorem restrict_apply_pos {μ : Weight α} {P : α → Prop} {a : α}
    (ha : P a) : restrict μ P a = μ a := by
  classical
  simp only [restrict, if_pos ha]

@[simp] theorem restrict_apply_neg {μ : Weight α} {P : α → Prop} {a : α}
    (ha : ¬ P a) : restrict μ P a = 0 := by
  classical
  simp only [restrict, if_neg ha]

/-- Restriction keeps exactly the supported states that satisfy the guard. -/
theorem mem_support_restrict_iff (μ : Weight α) (P : α → Prop) (a : α) :
    a ∈ support (restrict μ P) ↔ a ∈ support μ ∧ P a := by
  by_cases ha : P a <;> simp [mem_support_iff, ha]

theorem restrict_add_compl (μ : Weight α) (P : α → Prop) :
    restrict μ P + restrict μ (fun a => ¬ P a) = μ := by
  classical
  funext a
  by_cases ha : P a <;> simp [restrict, ha]

/-- Split a conditional continuation on a mixed input. The two restrictions
retain their original mass, including any zero-probability branches. -/
theorem bind_ite {β : Type u} (μ : Weight α) (g : α → Prop) [DecidablePred g]
    (k l : α → Weight β) :
    bind μ (fun a => if g a then k a else l a) =
      bind (restrict μ g) k + bind (restrict μ (fun a => ¬ g a)) l := by
  conv_lhs => rw [← restrict_add_compl μ g, add_bind]
  refine congrArg₂ (· + ·) (bind_congr_on_support _ ?_) (bind_congr_on_support _ ?_)
  · intro a ha
    exact if_pos ((mem_support_restrict_iff _ _ _).mp ha).2
  · intro a ha
    exact if_neg ((mem_support_restrict_iff _ _ _).mp ha).2

theorem restrict_add (μ ν : Weight α) (P : α → Prop) :
    restrict (μ + ν) P = restrict μ P + restrict ν P := by
  classical
  funext a
  by_cases ha : P a <;> simp [restrict, ha]

theorem restrict_smul (r : ℝ≥0∞) (μ : Weight α) (P : α → Prop) :
    restrict (r • μ) P = r • restrict μ P := by
  classical
  funext a
  by_cases ha : P a <;> simp [restrict, ha]

@[simp] theorem restrict_pure_pos (a : α) {P : α → Prop} (ha : P a) :
    restrict (pure a) P = pure a := by
  classical
  funext b
  by_cases hb : b = a
  · subst b
    exact restrict_apply_pos ha
  · simp [restrict, pure, hb]

@[simp] theorem restrict_pure_neg (a : α) {P : α → Prop} (ha : ¬ P a) :
    restrict (pure a) P = 0 := by
  classical
  funext b
  by_cases hb : b = a
  · subst b
    exact restrict_apply_neg ha
  · simp [restrict, pure, hb]

end RelOL.Weight
