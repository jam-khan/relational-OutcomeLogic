import Kuno.Lang.Observation
import RelationalOutcomeLogic.Prob.Observation

/-!
# Observable sampler rewrites

The public judgment is `Kuno.Lang.Contract.Equivalent`. Composition keeps the
input policy and observation fixed. A stochastic continuation can inspect only
the public reply. For different ticket or state types compare the projected
weights directly. `Kuno.Logic.Improves` adds a bound on expected word use.
-/

namespace Kuno.Lang.Contract.Equivalent
open RelOL RelOL.Prob
variable {w : ℕ} {g : Shape} {β γ : Type} {I : Contract w g β} {a b c : Stmt w g}

protected theorem refl (I : Contract w g β) (a : Stmt w g) : I.Equivalent a a :=
  fun _ _ _ => rfl

protected theorem symm (ab : I.Equivalent a b) : I.Equivalent b a :=
  fun s u ok => (ab s u ok).symm

protected theorem trans (ab : I.Equivalent a b) (bc : I.Equivalent b c) : I.Equivalent a c :=
  fun s u ok => (ab s u ok).trans (bc s u ok)

/-- A joint law matching the visible replies suffices. -/
theorem ofCoupling (same : ∀ s u, I.allowed s u →
    Coupled (fun x y => I.observe x = I.observe y) (u.law a s) (u.law b s)) :
    I.Equivalent a b := fun s u ok =>
  coupled_eq_iff.mp ((same s u ok).pushforward I.observe I.observe fun _ _ e => e)

/-- Run the same randomized client on the visible result of either call. -/
theorem bind (ab : I.Equivalent a b) (s : Store w g) (u : Supply w) (ok : I.allowed s u)
    (next : β → Weight γ) :
    Weight.bind (u.law a s) (fun r => next (I.observe r)) =
      Weight.bind (u.law b s) (fun r => next (I.observe r)) := by
  rw [← bind_pushforward I.observe _ next, ← bind_pushforward I.observe _ next, ab s u ok]

/-- Every bounded adaptive caller with independent supplies sees the same history. -/
theorem transcript (ab : I.Equivalent a b) (client : I.Client) (n : ℕ) :
    I.transcript a client n [] = I.transcript b client n [] :=
  (I.equivalent_iff_transcript _ _).mp ab client n

end Kuno.Lang.Contract.Equivalent

namespace Kuno.Logic
open RelOL RelOL.Prob
open scoped ENNReal
noncomputable section

section
open Lang
variable {w : ℕ} {g : Shape} {β : Type} {I : Contract w g β}
  {a b c : Stmt w g} {s : Store w g} {u : Supply w}

/-- A lower bound on words saved per call. Finite, normalized source costs
exclude claims based on missing mass or infinite expected consumption. -/
structure Improves (I : Contract w g β) (a b : Stmt w g) (saving : ℝ≥0∞) : Prop where
  same : I.Equivalent a b
  total : ∀ s u, I.allowed s u → Weight.IsProbability (u.law a s)
  finite : ∀ s u, I.allowed s u → exitWords (u.law a s) ≠ ∞
  bound : ∀ s u, I.allowed s u → exitWords (u.law b s) + saving ≤ exitWords (u.law a s)

/-- A pathwise cursor bound in a coupling suffices for expected savings.
The paired runs need not receive identical random words. -/
theorem Improves.ofCoupling {saving : ℝ≥0∞}
    (proof : ∀ s u, I.allowed s u → Coupled (fun x y =>
      I.observe x = I.observe y ∧ (y.cursor : ℝ≥0∞) + saving ≤ x.cursor) (u.law a s) (u.law b s))
    (total : ∀ s u, I.allowed s u → Weight.IsProbability (u.law a s))
    (finite : ∀ s u, I.allowed s u → exitWords (u.law a s) ≠ ∞) :
    Improves I a b saving := by
  refine ⟨Contract.Equivalent.ofCoupling (fun s u ok => (proof s u ok).mono fun _ _ h => h.1),
    total, finite, ?_⟩
  intro s u ok
  have pair := proof s u ok
  have one : Weight.mass (u.law b s) = 1 := pair.mass_eq.symm.trans (total s u ok)
  have cost := pair.swap.expectation_le (fun y => (y.cursor : ℝ≥0∞) + saving)
    (fun x => x.cursor) (fun _ _ h => h.2)
  rw [Weight.expectation_add_cost, Weight.expectation_const, one, one_mul] at cost
  exact cost

variable {m n : ℝ≥0∞}

/-- The target inherits normalization and finite expected cost. -/
theorem Improves.target (h : Improves I a b m) (ok : I.allowed s u) :
    Weight.IsProbability (u.law b s) ∧ exitWords (u.law b s) ≠ ∞ := by
  have mass := congrArg Weight.mass (h.same s u ok)
  rw [mass_pushforward, mass_pushforward] at mass
  exact ⟨mass.symm.trans (h.total s u ok),
    ne_top_of_le_ne_top (h.finite s u ok) (le_self_add.trans (h.bound s u ok))⟩

/-- Consecutive optimizations under the same interface add their savings. -/
theorem Improves.trans (first : Improves I a b m) (second : Improves I b c n) :
    Improves I a c (m + n) := by
  refine ⟨first.same.trans second.same, first.total, first.finite, ?_⟩
  intro s u ok
  rw [add_comm m n, ← add_assoc]
  exact (add_le_add (second.bound s u ok) le_rfl).trans (first.bound s u ok)

end

/-- Uniform weight on a finite ticket space, including dependent pairs. -/
def flat (A : Type) [Fintype A] : Weight A := fun _ => (Fintype.card A : ℝ≥0∞)⁻¹

variable {A B C X : Type} [Fintype A] [Fintype B]

/-- Expose independent uniform coordinates under a continuation. -/
theorem flat_product (f : A × B → Weight X) :
    Weight.bind (flat (A × B)) f =
    Weight.bind (flat A) (fun a => Weight.bind (flat B) (fun b => f (a,b))) := by
  funext x
  simp only [Weight.bind_apply, tsum_fintype, Fintype.sum_prod_type, flat, Fintype.card_prod,
    Nat.cast_mul, ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _))
      (Or.inl (ENNReal.natCast_ne_top _)), Finset.mul_sum, mul_assoc]

theorem flat_prob [Nonempty A] : Weight.IsProbability (flat A) := by
  simp only [Weight.IsProbability, Weight.mass_eq_tsum, tsum_fintype, flat,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero) (by simp)

theorem flat_fst [Fintype C] [Nonempty C] :
    pushforward (Prod.fst : B × C → B) (flat (B × C)) = flat B := by
  classical
  funext b
  rw [pushforward, Weight.bind_apply, tsum_fintype, Fintype.sum_prod_type]
  simp [flat, Weight.pure_apply, Fintype.card_prod, ENNReal.mul_inv, mul_left_comm,
    ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card C : ℝ≥0∞) ≠ 0)
      (by simp)]

/-- A proof-only coordinate can be projected away after matching the two
uniform inputs. A zero-sized coordinate could erase all probability mass. -/
theorem compress [Finite C] [Nonempty C] (e : A ≃ B × C) {R : A → B → Prop}
    (step : ∀ a, R a (e a).1) : Coupled R (flat A) (flat B) := by
  let := Fintype.ofFinite C
  have pair : Coupled (fun a z => R a z.1) (flat A) (flat (B × C)) :=
    coupled_bijection e (fun _ => by simp only [flat, Fintype.card_congr e]) (fun a _ => step a)
  have h := pair.pushforward id Prod.fst (S := R) (fun _ _ h => h)
  rw [flat_fst] at h
  simpa only [pushforward, id_eq, Weight.bind_pure] using h

/-- Change coordinates before a possibly randomized continuation. -/
theorem reindex (e : A ≃ B) (k : B → Weight X) :
    Weight.bind (flat A) (fun a => k (e a)) = Weight.bind (flat B) k := by
  have eq : pushforward e (flat A) = flat B :=
    pushforward_equiv e (fun _ => by simp only [flat, Fintype.card_congr e])
  rw [← bind_pushforward e _ k, eq]

/-- Remove an independent, nonempty coordinate when the reply is preserved. -/
theorem ticket_eq [Finite C] [Nonempty C] {f : A → X} {g : B → X}
    (e : A ≃ B × C) (same : ∀ a, f a = g (e a).1) :
    pushforward f (flat A) = pushforward g (flat B) :=
  coupled_eq_iff.mp ((compress e (R := fun a b => f a = g b) same).pushforward f g
    fun _ _ h => h)

end
end Kuno.Logic
