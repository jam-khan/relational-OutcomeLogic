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

variable {A B C X Y : Type} [Fintype A] [Fintype B]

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
