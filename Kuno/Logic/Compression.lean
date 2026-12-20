import Kuno.Logic.Judgment

/-!
# Eliminate a private finite draw

Factor the original ticket space as a new ticket and a discarded coordinate.
A bijection proves both uniformity of the new ticket and independence from
the discarded coordinate. The observation can retain any part of the history
for which the local simulation goes through.
-/

namespace Kuno.Logic
open RelOL RelOL.Prob
open Generic (Derives)
open scoped ENNReal
noncomputable section

/-- Uniform weight on a finite ticket space, including dependent pairs. -/
def flat (A : Type) [Fintype A] : Weight A := fun _ => (Fintype.card A : ℝ≥0∞)⁻¹

variable {A B C X Y : Type} [Fintype A] [Fintype B]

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

/-- State-dependent draw fusion with a local obligation on the public outputs. -/
theorem fuseTickets [Finite C] [Nonempty C] {R S : X → Y → Prop} {f : X → A → X} {g : Y → B → Y}
    (e : ∀ x y, R x y → A ≃ B × C)
    (step : ∀ x y (h : R x y) a, S (f x a) (g y (e x y h a).1)) :
    Derives (couple R) (Cmd.draw (fun _ => flat A) f) (Cmd.draw (fun _ => flat B) g)
      (couple S) := by
  apply Derives.couple_act
  intro x y h
  exact (compress (e x y h) (R := fun a b => S (f x a) (g y b))
    (step x y h)).pushforward _ _ fun _ _ rel => rel

/-- Close a draw proof at an observable reply, allowing different ticket types. -/
def Draws (f : A → X) (g : B → X) :=
  Derives (couple (Eq : X → X → Prop)) (Cmd.draw (fun _ => flat A) (fun _ => f))
    (Cmd.draw (fun _ => flat B) (fun _ => g)) (couple Eq)

theorem Draws.of_equiv [Finite C] [Nonempty C] {f : A → X} {g : B → X}
    (e : A ≃ B × C) (h : ∀ a, f a = g (e a).1) : Draws f g :=
  fuseTickets (fun _ _ _ => e) (fun _ _ _ => h)

theorem Draws.sound {f : A → X} {g : B → X} (proof : Draws f g) :
    pushforward f (flat A) = pushforward g (flat B) := by
  classical
  by_cases ne : Nonempty X
  · obtain ⟨x⟩ := ne
    have h := Derives.sound proof _ _ (Coupled.pure (rfl : x = x))
    simp only [Weight.outcome_bind, Weight.pure_bind] at h
    exact coupled_eq_iff.mp h
  · exact funext fun x => (ne ⟨x⟩).elim

end
end Kuno.Logic
