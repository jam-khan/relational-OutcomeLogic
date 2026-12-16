import RelationalOutcomeLogic.Algebra.Semiring
import Mathlib.Order.PropInstances
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.CompleteLattice.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.ENat
import Mathlib.Data.ENat.BigOperators
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Order.T5
import Mathlib.Algebra.Tropical.Basic
import Mathlib.Data.ENNReal.Operations
import Mathlib.Computability.Language

/-!
# Scalar models

The concrete summation semirings: reachability (Booleans), probability (`ℝ≥0∞`),
path counting (`ℕ∞`), minimum cost (tropical) and finite-trace languages.
-/

open scoped ENNReal

/-!
## Boolean reachability weights

The semiring operations are disjunction and conjunction. This dedicated type avoids
introducing arithmetic instances on `Prop` or confusing reachability with XOR.
-/

namespace RelOL.Algebra

/-- Propositions regarded as Boolean reachability weights. -/
def Reachability : Type := Prop

namespace Reachability

/-- Read a reachability weight as a proposition. -/
def holds (p : Reachability) : Prop := p

instance : Zero Reachability := ⟨False⟩
instance : One Reachability := ⟨True⟩
instance : Add Reachability := ⟨Or⟩
instance : Mul Reachability := ⟨And⟩

instance : CommSemiring Reachability where
  add_assoc _ _ _ := propext or_assoc
  zero_add p := false_or p
  add_zero p := or_false p
  add_comm _ _ := propext or_comm
  nsmul := nsmulRec
  mul_assoc _ _ _ := propext and_assoc
  one_mul p := true_and p
  mul_one p := and_true p
  mul_comm _ _ := propext and_comm
  left_distrib _ _ _ := propext and_or_left
  right_distrib _ _ _ := propext or_and_right
  zero_mul p := false_and p
  mul_zero p := and_false p
  natCast n := n ≠ 0
  natCast_zero := by change (0 ≠ 0) = False; simp
  natCast_succ n := by change (n + 1 ≠ 0) = ((n ≠ 0) ∨ True); simp

instance : CompleteLattice Reachability :=
  inferInstanceAs (CompleteLattice Prop)

instance : Nontrivial Reachability := inferInstanceAs (Nontrivial Prop)

instance : NoZeroDivisors Reachability where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} h := by
    classical
    change (holds a ∧ holds b) = False at h
    have hn : ¬ (holds a ∧ holds b) := fun hab => Eq.mp h hab
    rcases not_and_or.mp hn with ha | hb
    · exact Or.inl (propext ⟨ha, False.elim⟩)
    · exact Or.inr (propext ⟨hb, False.elim⟩)

@[simp] theorem holds_zero : holds (0 : Reachability) ↔ False := Iff.rfl
@[simp] theorem holds_one : holds (1 : Reachability) ↔ True := Iff.rfl
@[simp] theorem holds_add (p q : Reachability) : holds (p + q) ↔ holds p ∨ holds q := Iff.rfl
@[simp] theorem holds_mul (p q : Reachability) : holds (p * q) ↔ holds p ∧ holds q := Iff.rfl
@[simp] theorem holds_iSup {ι : Sort*} (f : ι → Reachability) :
    holds (⨆ i, f i) ↔ ∃ i, holds (f i) := by
  change (⨆ i, (f i : Prop)) ↔ ∃ i, (f i : Prop)
  exact Iff.of_eq (iSup_Prop_eq (p := fun i => (f i : Prop)))

noncomputable instance : SummationSemiring Reachability where
  sum f := ∃ i, holds (f i)
  sum_zero := by intro ι; change (∃ _ : ι, False) = False; simp
  sum_add f g := by
    change (∃ i, holds (f i) ∨ holds (g i)) = ((∃ i, holds (f i)) ∨ ∃ i, holds (g i))
    simp only [exists_or]
  sum_single j x := by
    classical
    change (∃ i, holds (if i = j then x else 0)) = x
    apply propext
    constructor
    · rintro ⟨i, hi⟩
      by_cases h : i = j
      · simpa [h, holds] using hi
      · simp [h, holds, OfNat.ofNat, Zero.zero] at hi
    · intro hx
      exact ⟨j, by simpa [holds] using hx⟩
  sum_comm f := propext ⟨fun ⟨i, j, h⟩ => ⟨j, i, h⟩, fun ⟨j, i, h⟩ => ⟨i, j, h⟩⟩
  sum_prod f := propext ⟨fun ⟨⟨i, j⟩, h⟩ => ⟨i, j, h⟩, fun ⟨i, j, h⟩ => ⟨(i, j), h⟩⟩
  mul_sum r f := by
    change (∃ i, holds r ∧ holds (f i)) = (holds r ∧ ∃ i, holds (f i))
    simp only [exists_and_left]
  sum_mul f r := by
    change (∃ i, holds (f i) ∧ holds r) = ((∃ i, holds (f i)) ∧ holds r)
    simp only [exists_and_right]

instance : PositiveSummation Reachability where
  sum_eq_zero f := by
    change (∃ i, holds (f i)) = False ↔ ∀ i, (f i : Prop) = False
    constructor
    · intro h i
      apply propext
      exact ⟨fun hi => (Eq.mp h ⟨i, hi⟩).elim, False.elim⟩
    · intro h
      apply propext
      exact ⟨fun ⟨i, hi⟩ => Eq.mp (h i) hi, False.elim⟩

instance : OmegaSummationSemiring Reachability where
  zero_eq_bot := rfl
  add_mono h₁ h₂ := fun h => h.elim (fun h => Or.inl (h₁ h)) (fun h => Or.inr (h₂ h))
  mul_mono h₁ h₂ := fun h => ⟨h₁ h.1, h₂ h.2⟩
  sum_mono h := fun ⟨i, hi⟩ => ⟨i, h i hi⟩
  sum_iSup f _ := by
    apply propext
    change (∃ i, holds (⨆ n, f n i)) ↔ holds (⨆ n, SummationSemiring.sum (f n))
    simp only [holds_iSup]
    exact ⟨fun ⟨i, n, h⟩ => ⟨n, i, h⟩, fun ⟨n, i, h⟩ => ⟨i, n, h⟩⟩
  mul_iSup_left a f _ := by
    apply propext
    change holds (a * ⨆ n, f n) ↔ holds (⨆ n, a * f n)
    simp only [holds_mul, holds_iSup, exists_and_left]
  mul_iSup_right f _ a := by
    apply propext
    change holds ((⨆ n, f n) * a) ↔ holds (⨆ n, f n * a)
    simp only [holds_mul, holds_iSup, exists_and_right]

/-- Two Booleans are equal iff they hold together. -/
theorem holds_eq_iff (p q : Reachability) : p = q ↔ (holds p ↔ holds q) :=
  ⟨fun h => h ▸ Iff.rfl, propext⟩

theorem add_eq_sup (p q : Reachability) : p + q = p ⊔ q := rfl

theorem finset_sum_eq_iSup {ι : Type*} (s : Finset ι) (f : ι → Reachability) :
    ∑ i ∈ s, f i = ⨆ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Finset.notMem_empty, iSup_false, iSup_bot]; rfl
  | @insert i s hi ih => simp only [Finset.sum_insert hi, Finset.iSup_insert, ih, add_eq_sup]

/-- Boolean summation agrees with the finite-subsum definition in Outcome Logic. -/
theorem sum_eq_iSup_finset {ι : Type*} (f : ι → Reachability) :
    SummationSemiring.sum f = ⨆ s : Finset ι, ∑ i ∈ s, f i := by
  simp_rw [finset_sum_eq_iSup]
  rw [← iSup_eq_iSup_finset]
  apply propext
  exact (holds_iSup f).symm

/-- The order is exactly the semiring's natural additive order. -/
theorem le_iff_exists_add (p q : Reachability) : p ≤ q ↔ ∃ r, p + r = q := by
  constructor
  · intro h
    exact ⟨q, sup_eq_right.mpr h⟩
  · rintro ⟨r, hr⟩
    rw [← hr, add_eq_sup]
    exact le_sup_left

end Reachability
end RelOL.Algebra

/-!
## Extended nonnegative weights

The total ambient semiring is `ℝ≥0∞`, with `tsum` as the chosen summation.
`Prob/Model` defines probability and subprobability by the mass of a weight.
Unrestricted addition can take the mass above one.
-/

namespace RelOL.Algebra

/-- Nonnegative sums commute with increasing sequential limits. -/
theorem ennreal_tsum_iSup_of_monotone {ι : Type*} (f : ℕ → ι → ℝ≥0∞) (hf : Monotone f) :
    (∑' i, ⨆ n, f n i) = ⨆ n, ∑' i, f n i := by
  simp only [ENNReal.tsum_eq_iSup_sum]
  simp_rw [ENNReal.finsetSum_iSup_of_monotone (fun a i j hij => hf hij a)]
  exact iSup_comm

noncomputable instance : SummationSemiring ℝ≥0∞ where
  sum f := ∑' i, f i
  sum_zero := tsum_zero
  sum_add _ _ := ENNReal.tsum_add
  sum_single j x := by
    classical
    simp
  sum_comm _ := ENNReal.tsum_comm
  sum_prod _ := ENNReal.tsum_prod'
  mul_sum _ _ := ENNReal.tsum_mul_left
  sum_mul _ _ := ENNReal.tsum_mul_right

/-- The chosen summation is `tsum`. -/
@[simp] theorem ennreal_sum_eq_tsum {ι : Type*} (f : ι → ℝ≥0∞) :
    SummationSemiring.sum f = ∑' i, f i := rfl

instance : PositiveSummation ℝ≥0∞ where
  sum_eq_zero _ := ENNReal.tsum_eq_zero

instance : OmegaSummationSemiring ℝ≥0∞ where
  zero_eq_bot := rfl
  add_mono := add_le_add
  mul_mono := fun h₁ h₂ => mul_le_mul' h₁ h₂
  sum_mono := ENNReal.tsum_le_tsum
  sum_iSup := ennreal_tsum_iSup_of_monotone
  mul_iSup_left a f _ := ENNReal.mul_iSup a f
  mul_iSup_right f _ a := ENNReal.iSup_mul f a

/-- The chosen summation is the finite-subsum supremum used by Outcome Logic. -/
theorem ennreal_sum_eq_iSup_finset {ι : Type*} (f : ι → ℝ≥0∞) :
    SummationSemiring.sum f = ⨆ s : Finset ι, ∑ i ∈ s, f i :=
  ENNReal.tsum_eq_iSup_sum

end RelOL.Algebra

/-!
## Extended natural trace counts

Each outcome records how many terminating traces reach it. Infinite counts are
permitted, so arbitrary branching and increasing loop limits remain defined.
-/

namespace RelOL.Algebra

private theorem enat_hasSum {ι : Type*} (f : ι → ℕ∞) :
    HasSum f (⨆ s : Finset ι, ∑ i ∈ s, f i) :=
  tendsto_atTop_iSup fun _ _ => Finset.sum_le_sum_of_subset

theorem enat_summable {ι : Type*} (f : ι → ℕ∞) : Summable f :=
  ⟨_, enat_hasSum f⟩

noncomputable instance : SummationSemiring ℕ∞ where
  sum f := ∑' i, f i
  sum_zero := tsum_zero
  sum_add f g := (enat_summable f).tsum_add (enat_summable g)
  sum_single j x := by
    classical
    simp
  sum_comm f := (enat_summable _).tsum_comm' (fun _ => enat_summable _) (fun _ => enat_summable _)
  sum_prod f := (enat_summable f).tsum_prod' (fun _ => enat_summable _)
  mul_sum r f := (enat_summable f).tsum_mul_left r
  sum_mul f r := (enat_summable f).tsum_mul_right r

instance : PositiveSummation ℕ∞ where
  sum_eq_zero f := (enat_summable f).tsum_eq_zero_iff

/-- Trace-count summation has the canonical finite-subsum meaning. -/
theorem enat_sum_eq_iSup_finset {ι : Type*} (f : ι → ℕ∞) :
    SummationSemiring.sum f = ⨆ s : Finset ι, ∑ i ∈ s, f i :=
  (enat_hasSum f).tsum_eq

instance : OmegaSummationSemiring ℕ∞ where
  zero_eq_bot := rfl
  add_mono := add_le_add
  mul_mono := fun h₁ h₂ => mul_le_mul' h₁ h₂
  sum_mono h := (enat_summable _).tsum_le_tsum h (enat_summable _)
  sum_iSup f hf := by
    simp only [enat_sum_eq_iSup_finset]
    simp_rw [ENat.sum_iSup_of_monotone (fun i a b hab => hf hab i)]
    exact iSup_comm
  mul_iSup_left a f _ := ENat.mul_iSup a f
  mul_iSup_right f _ a := ENat.iSup_mul f a

end RelOL.Algebra

/-!
## Tropical minimum-cost weights

Choice selects the cheaper cost; sequencing adds costs. The natural semiring
order reverses the numerical order, so increasing semantic information lowers
the numerical minimum cost. Semiring zero is infinite cost; one is cost zero.
-/

namespace RelOL.Algebra

/-- Nonnegative tropical costs, with their natural (reverse numerical) order. -/
def Cost : Type := Tropical ℝ≥0∞

namespace Cost

/-- The numerical cost represented by a tropical weight. -/
def value (c : Cost) : ℝ≥0∞ := Tropical.untrop c

/-- Regard a nonnegative extended number as a cost. -/
def ofValue (c : ℝ≥0∞) : Cost := Tropical.trop c

noncomputable instance : CommSemiring Cost := inferInstanceAs (CommSemiring (Tropical ℝ≥0∞))

private def orderEquiv : Cost ≃ ℝ≥0∞ᵒᵈ where
  toFun := value
  invFun := ofValue
  left_inv := Tropical.trop_untrop
  right_inv := Tropical.untrop_trop

noncomputable instance : CompleteLattice Cost := orderEquiv.completeLattice

private def orderIso : Cost ≃o ℝ≥0∞ᵒᵈ where
  toEquiv := orderEquiv
  map_rel_iff' := Iff.rfl

@[ext] theorem ext {a b : Cost} (h : value a = value b) : a = b := Tropical.untrop_injective h

@[simp] theorem value_ofValue (c : ℝ≥0∞) : value (ofValue c) = c := rfl
@[simp] theorem ofValue_value (c : Cost) : ofValue (value c) = c := rfl
@[simp] theorem value_zero : value (0 : Cost) = ⊤ := rfl
@[simp] theorem value_one : value (1 : Cost) = 0 := rfl
@[simp] theorem value_add (a b : Cost) : value (a + b) = min (value a) (value b) := rfl
@[simp] theorem value_mul (a b : Cost) : value (a * b) = value a + value b := rfl
/-- The cost order is the reverse numerical order. -/
@[simp] theorem le_iff (a b : Cost) : a ≤ b ↔ value b ≤ value a := Iff.rfl
/-- The strict cost order is the reverse numerical order. -/
@[simp] theorem lt_iff (a b : Cost) : a < b ↔ value b < value a := Iff.rfl

/-- A cost is nonzero iff its value is finite. -/
theorem ne_zero_iff (c : Cost) : c ≠ 0 ↔ value c ≠ ⊤ :=
  ⟨fun h hz => h (ext hz), fun h hz => h (congrArg value hz)⟩

instance : NoZeroDivisors Cost where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} h := by
    have he : value a + value b = ⊤ := congrArg value h
    rcases ENNReal.add_eq_top.mp he with ha | hb
    · exact Or.inl (ext ha)
    · exact Or.inr (ext hb)

@[simp] theorem value_iSup {ι : Sort*} (f : ι → Cost) :
    value (⨆ i, f i) = ⨅ i, value (f i) := orderIso.map_iSup f

noncomputable instance : SummationSemiring Cost where
  sum f := ofValue (⨅ i, value (f i))
  sum_zero := by intro ι; apply ext; simp
  sum_add f g := by
    apply ext
    change (⨅ i, min (value (f i)) (value (g i))) = min (⨅ i, value (f i)) (⨅ i, value (g i))
    exact iInf_inf_eq
  sum_single j x := by
    classical
    apply ext
    change (⨅ i, value (if i = j then x else 0)) = value x
    apply le_antisymm
    · exact (iInf_le _ j).trans_eq (by simp)
    · apply le_iInf
      intro i
      by_cases h : i = j <;> simp [h]
  sum_comm f := by apply ext; exact iInf_comm
  sum_prod f := by apply ext; exact iInf_prod
  mul_sum r f := by apply ext; exact ENNReal.add_iInf.symm
  sum_mul f r := by apply ext; exact ENNReal.iInf_add.symm

@[simp] theorem value_sum {ι : Type*} (f : ι → Cost) :
    value (SummationSemiring.sum f) = ⨅ i, value (f i) := rfl

instance : PositiveSummation Cost where
  sum_eq_zero f := by
    constructor
    · intro h i
      apply ext
      have he := congrArg value h
      simp only [value_sum, value_zero, iInf_eq_top] at he
      exact he i
    · intro h
      apply ext
      simp only [value_sum, value_zero, iInf_eq_top]
      intro i
      rw [h i, value_zero]

instance : OmegaSummationSemiring Cost where
  zero_eq_bot := rfl
  add_mono {a b c d} h₁ h₂ := by
    change min (value b) (value d) ≤ min (value a) (value c)
    exact min_le_min h₁ h₂
  mul_mono {a b c d} h₁ h₂ := by
    change value b + value d ≤ value a + value c
    exact add_le_add h₁ h₂
  sum_mono {ι} {f g} h := by
    change (⨅ i, value (g i)) ≤ ⨅ i, value (f i)
    exact iInf_mono fun i => h i
  sum_iSup f _ := by
    apply ext
    simp only [value_sum, value_iSup]
    exact iInf_comm
  mul_iSup_left a f _ := by
    apply ext
    simp only [value_mul, value_iSup]
    exact ENNReal.add_iInf
  mul_iSup_right f _ a := by
    apply ext
    simp only [value_mul, value_iSup]
    exact ENNReal.iInf_add

theorem add_eq_sup (a b : Cost) : a + b = a ⊔ b := rfl

theorem finset_sum_eq_iSup {ι : Type*} (s : Finset ι) (f : ι → Cost) :
    ∑ i ∈ s, f i = ⨆ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Finset.notMem_empty, iSup_false, iSup_bot]; rfl
  | @insert i s hi ih => simp only [Finset.sum_insert hi, Finset.iSup_insert, ih, add_eq_sup]

/-- Minimum-cost summation agrees with the canonical finite-subsum supremum
in the natural, reverse numerical order. -/
theorem sum_eq_iSup_finset {ι : Type*} (f : ι → Cost) :
    SummationSemiring.sum f = ⨆ s : Finset ι, ∑ i ∈ s, f i := by
  simp_rw [finset_sum_eq_iSup]
  rw [← iSup_eq_iSup_finset]
  apply ext
  simp

/-- The reverse numerical order is the semiring's natural additive order. -/
theorem le_iff_exists_add (a b : Cost) : a ≤ b ↔ ∃ c, a + c = b := by
  constructor
  · intro h
    exact ⟨b, (add_eq_sup a b).trans (sup_eq_right.mpr h)⟩
  · rintro ⟨c, hc⟩
    rw [← hc, add_eq_sup]
    exact le_sup_left

end Cost
end RelOL.Algebra

/-!
## Finite-word trace languages

Weights are sets of finite words, choice is union, and sequencing concatenates
words in execution order. This provides a noncommutative scalar instance.
Unlike the TOPLAS paper's language model, this instance does not include infinite
words: it records traces of terminating executions only.
-/

namespace RelOL.Algebra

instance {Γ : Type*} : NoZeroDivisors (Language Γ) where
  eq_zero_or_eq_zero_of_mul_eq_zero h := Set.image2_eq_empty_iff.mp h

noncomputable instance {Γ : Type*} : SummationSemiring (Language Γ) where
  sum f := ⨆ i, f i
  sum_zero := by intro ι; exact iSup_bot
  sum_add f g := iSup_sup_eq
  sum_single j x := by
    classical
    apply le_antisymm
    · apply iSup_le
      intro i
      by_cases hi : i = j
      · simp [hi]
      · simp only [hi, ite_false]
        exact bot_le
    · exact le_iSup_of_le j (by simp)
  sum_comm _ := iSup_comm
  sum_prod _ := iSup_prod
  mul_sum r f := (Language.mul_iSup f r).symm
  sum_mul f r := (Language.iSup_mul f r).symm

instance {Γ : Type*} : PositiveSummation (Language Γ) where
  sum_eq_zero _ := iSup_eq_bot

instance {Γ : Type*} : OmegaSummationSemiring (Language Γ) where
  zero_eq_bot := rfl
  add_mono := sup_le_sup
  mul_mono h₁ h₂ := mul_le_mul' h₁ h₂
  sum_mono := iSup_mono
  sum_iSup _ _ := iSup_comm
  mul_iSup_left r f _ := Language.mul_iSup f r
  mul_iSup_right f _ r := Language.iSup_mul f r

namespace TraceLanguage

variable {Γ : Type*}

theorem add_eq_sup (l m : Language Γ) : l + m = l ⊔ m := rfl

theorem finset_sum_eq_iSup {ι : Type*} (s : Finset ι) (f : ι → Language Γ) :
    ∑ i ∈ s, f i = ⨆ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Finset.notMem_empty, iSup_false, iSup_bot]; rfl
  | @insert i s hi ih => simp only [Finset.sum_insert hi, Finset.iSup_insert, ih, add_eq_sup]

/-- Language union is the canonical finite-subsum supremum. -/
theorem sum_eq_iSup_finset {ι : Type*} (f : ι → Language Γ) :
    SummationSemiring.sum f = ⨆ s : Finset ι, ∑ i ∈ s, f i := by
  simp_rw [finset_sum_eq_iSup]
  exact iSup_eq_iSup_finset f

/-- Language inclusion is the natural additive order. -/
theorem le_iff_exists_add (l m : Language Γ) : l ≤ m ↔ ∃ n, l + n = m := by
  constructor
  · intro h
    exact ⟨m, (add_eq_sup l m).trans (sup_eq_right.mpr h)⟩
  · rintro ⟨n, hn⟩
    rw [← hn, add_eq_sup]
    exact le_sup_left

end TraceLanguage
end RelOL.Algebra
