import RelationalOutcomeLogic.Algebra.Coupling
import RelationalOutcomeLogic.Generic.Language

/-!
# Couplings as assertions

`couple R` holds of two weights coupled along `R`. A pRHL judgment is a judgment
between couplings, and its rules follow from the generic ones.
-/

universe u v

/-!
## Relational coupling rules over a summation semiring

Statewise relational judgments embed exactly into the common outcome judgment.
The scalar need not be probabilistic or have commutative multiplication. Probability
normalization is a separate property of particular kernels and scalar instances.
-/

namespace RelOL.Generic

open Algebra

variable {K : Type v} [Semiring K] [SummationSemiring.{u} K]
variable {α β γ δ ε ζ : Type u}

/-- An exact coupling assertion, including its joint's support restriction. -/
def couple (R : α → β → Prop) : RAssn (Weighted.Weight K) α β := Weighted.Coupled R

/-- The statewise coupling judgment underlying semantic probabilistic RHL. -/
def prhl (R : α → β → Prop) (k : α → Weighted.Weight K γ) (l : β → Weighted.Weight K δ)
    (S : γ → δ → Prop) : Prop := ∀ a b, R a b → Weighted.Coupled S (k a) (l b)

theorem couple_mono {R S : α → β → Prop} (h : ∀ a b, R a b → S a b) :
    entail (couple (K := K) R) (couple S) := fun _ _ hc => hc.mono h

theorem couple_split (R : α → β → Prop) :
    entail (oplus (couple (K := K) R) (couple R)) (couple R) := by
  rintro _ _ ⟨μ₁, μ₂, ν₁, ν₂, rfl, rfl, h₁, h₂⟩
  exact Weighted.Coupled.add h₁ h₂

/-- Related pieces add, each keeping its own relation. -/
theorem oplus_couple {R S : α → β → Prop} :
    entail (oplus (couple (K := K) R) (couple S)) (couple fun a b => R a b ∨ S a b) := by
  rintro _ _ ⟨μ₁, μ₂, ν₁, ν₂, rfl, rfl, h₁, h₂⟩
  exact (h₁.mono fun _ _ h => Or.inl h).add (h₂.mono fun _ _ h => Or.inr h)

/-- Coupling along equality is equality. -/
@[simp] theorem couple_eq_iff {μ ν : Weighted.Weight K α} : couple Eq μ ν ↔ μ = ν :=
  Weighted.coupled_eq_iff

/-- Exact equivalence, not merely one sound direction of an embedding. -/
theorem prhl_iff_quad {R : α → β → Prop} {S : γ → δ → Prop}
    {k : α → Weighted.Weight K γ} {l : β → Weighted.Weight K δ} :
    prhl R k l S ↔ quad (couple R) k l (couple S) := by
  constructor
  · intro h μ ν hμν
    exact Weighted.Coupled.bind hμν k l h
  · intro h a b hab
    have hout := h (Weighted.pure a) (Weighted.pure b) (Weighted.Coupled.pure hab)
    simpa only [couple, OutcomeModel.bind, Weighted.outcomeModel, Weighted.pure_bind] using hout

/-- pRHL skip rule. -/
theorem prhl_skip (R : α → β → Prop) : prhl (K := K) R Weighted.pure Weighted.pure R :=
  fun _ _ h => Weighted.Coupled.pure h

/-- pRHL consequence rule. -/
theorem prhl_consequence {R R' : α → β → Prop} {S S' : γ → δ → Prop}
    {k : α → Weighted.Weight K γ} {l : β → Weighted.Weight K δ}
    (hR : ∀ a b, R' a b → R a b) (h : prhl R k l S)
    (hS : ∀ c d, S c d → S' c d) : prhl R' k l S' :=
  fun a b hab => (h a b (hR a b hab)).mono hS

/-- pRHL sequencing rule. -/
theorem prhl_seq {R : α → β → Prop} {S : γ → δ → Prop} {T : ε → ζ → Prop}
    {k : α → Weighted.Weight K γ} {l : β → Weighted.Weight K δ}
    {k' : γ → Weighted.Weight K ε} {l' : δ → Weighted.Weight K ζ}
    (h : prhl R k l S) (h' : prhl S k' l' T) :
    prhl R (fun a => Weighted.bind (k a) k') (fun b => Weighted.bind (l b) l') T :=
  fun a b hab => (h a b hab).bind k' l' h'

/-- Pointwise couplings of the kernels give a quadruple between coupling assertions. -/
theorem quad_couple {R : α → β → Prop} {S : γ → δ → Prop}
    {k : α → Weighted.Weight K γ} {l : β → Weighted.Weight K δ}
    (h : ∀ a b, R a b → Weighted.Coupled S (k a) (l b)) :
    quad (couple R) k l (couple S) := prhl_iff_quad.mp h

/-- pRHL symmetry rule. -/
theorem prhl_symm {R : α → β → Prop} {S : γ → δ → Prop}
    {k : α → Weighted.Weight K γ} {l : β → Weighted.Weight K δ} (h : prhl R k l S) :
    prhl (fun b a => R a b) l k (fun d c => S c d) :=
  fun b a hab => (h a b hab).swap

/-- Swapping the programs swaps both relations. -/
theorem quad_couple_symm {R : α → β → Prop} {S : γ → δ → Prop}
    {k : α → Weighted.Weight K γ} {l : β → Weighted.Weight K δ}
    (h : quad (couple R) k l (couple S)) :
    quad (couple fun b a => R a b) l k (couple fun d c => S c d) :=
  prhl_iff_quad.mp (prhl_symm (prhl_iff_quad.mpr h))

/-- Split the input pair by any predicate. -/
theorem prhl_case {R : α → β → Prop} {S : γ → δ → Prop}
    {k : α → Weighted.Weight K γ} {l : β → Weighted.Weight K δ} (B : α → β → Prop)
    (hpos : prhl (fun a b => R a b ∧ B a b) k l S)
    (hneg : prhl (fun a b => R a b ∧ ¬ B a b) k l S) : prhl R k l S := fun a b hab => by
  by_cases hB : B a b
  · exact hpos a b ⟨hab, hB⟩
  · exact hneg a b ⟨hab, hB⟩

/-- pRHL rule for a false precondition. -/
theorem prhl_false (k : α → Weighted.Weight K γ) (l : β → Weighted.Weight K δ)
    (S : γ → δ → Prop) : prhl (fun _ _ => False) k l S := fun _ _ h => h.elim

/-- Statewise branch couplings combine through the common additive splitting rule. -/
theorem quad_couple_choice {R : α → β → Prop} {S T : γ → δ → Prop}
    {k k' : α → Weighted.Weight K γ} {l l' : β → Weighted.Weight K δ}
    (h : prhl R k l S) (h' : prhl R k' l' T) :
    quad (couple R) (fun a => k a + k' a) (fun b => l b + l' b)
      (oplus (couple S) (couple T)) :=
  quad_choice (prhl_iff_quad.mp h) (prhl_iff_quad.mp h')

section Commands

variable [CompleteLattice K] {g : α → Prop} {h : β → Prop}

/-- Synchronized guards choose corresponding branches. -/
theorem prhl_ite {R : α → β → Prop} {S : α → β → Prop}
    {c₁ c₂ : Cmd (Weighted.Weight K) α} {d₁ d₂ : Cmd (Weighted.Weight K) β}
    (hsync : ∀ a b, R a b → (g a ↔ h b))
    (hthen : prhl (fun a b => R a b ∧ g a) (sem c₁) (sem d₁) S)
    (helse : prhl (fun a b => R a b ∧ ¬ g a) (sem c₂) (sem d₂) S) :
    prhl R (sem (.ite g c₁ c₂)) (sem (.ite h d₁ d₂)) S := fun a b hab => by
  by_cases hg : g a
  · rw [sem_ite_pos hg, sem_ite_pos ((hsync a b hab).mp hg)]
    exact hthen a b ⟨hab, hg⟩
  · rw [sem_ite_neg hg, sem_ite_neg (fun hb => hg ((hsync a b hab).mpr hb))]
    exact helse a b ⟨hab, hg⟩

/-- Only the left program branches. -/
theorem prhl_ite_left {R S : α → β → Prop} {c₁ c₂ : Cmd (Weighted.Weight K) α}
    {l : β → Weighted.Weight K β}
    (hthen : prhl (fun a b => R a b ∧ g a) (sem c₁) l S)
    (helse : prhl (fun a b => R a b ∧ ¬ g a) (sem c₂) l S) :
    prhl R (sem (.ite g c₁ c₂)) l S := fun a b hab => by
  by_cases hg : g a
  · rw [sem_ite_pos hg]; exact hthen a b ⟨hab, hg⟩
  · rw [sem_ite_neg hg]; exact helse a b ⟨hab, hg⟩

/-- Only the right program branches. -/
theorem prhl_ite_right {R S : α → β → Prop} {k : α → Weighted.Weight K α}
    {d₁ d₂ : Cmd (Weighted.Weight K) β}
    (hthen : prhl (fun a b => R a b ∧ h b) k (sem d₁) S)
    (helse : prhl (fun a b => R a b ∧ ¬ h b) k (sem d₂) S) :
    prhl R k (sem (.ite h d₁ d₂)) S := fun a b hab => by
  by_cases hb : h b
  · rw [sem_ite_pos hb]; exact hthen a b ⟨hab, hb⟩
  · rw [sem_ite_neg hb]; exact helse a b ⟨hab, hb⟩

end Commands

end RelOL.Generic

/-! ## Finite cases of a coupling -/

namespace RelOL.Generic

variable {α β : Type u}

open Algebra in
/-- Forgetting the case annotations keeps a common coupling. -/
theorem finiteCases_couple {K : Type v} [Semiring K] [SummationSemiring.{u} K]
    {P : ℕ → RAssn (Weighted.Weight K) α β} (n : ℕ) (R : α → β → Prop)
    (h : ∀ i < n, entail (P i) (couple R)) : entail (finiteCases P n) (couple R) := by
  induction n with
  | zero =>
    rintro _ _ ⟨rfl, rfl⟩
    exact Weighted.Coupled.zero R
  | succ n ih =>
    intro x y hxy
    exact couple_split R x y (oplus_mono (ih fun i hi => h i (by omega)) (h n (by omega)) x y hxy)

end RelOL.Generic
