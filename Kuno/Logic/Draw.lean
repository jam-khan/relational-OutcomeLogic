import Kuno.Logic.Judgment

/-!
# Coupling the random inputs of unequal blocks

For a fixed buffer we permute two words before execution, keeping the suffix.
For fresh draws the unused half of the coupling is marginalized out. No
operational read is inserted into the optimized program.
-/

namespace Kuno.Logic
open Lang RelOL RelOL.Prob
open Generic (Executes)
open scoped ENNReal
noncomputable section

variable {w : ℕ} {g h : Shape} {α : Type}
private abbrev U (w : ℕ) := Fin (2 ^ w)
private def joint (w : ℕ) : Weight (U w × U w) :=
  fun p => uniform (2 ^ w) p.1 * uniform (2 ^ w) p.2

private theorem joint_bind (f : U w × U w → Weight α) :
    Weight.bind (joint w) f =
      Weight.bind (uniform (2 ^ w)) (fun i => Weight.bind (uniform (2 ^ w)) fun j => f (i,j)) := by
  funext y
  simp only [Weight.bind_apply, joint, tsum_fintype, Fintype.sum_prod_type, Finset.mul_sum,
    mul_assoc]

private theorem permute (e : Equiv.Perm (U w × U w)) :
    Coupled (fun p q => q = e p) (joint w) (joint w) :=
  coupled_bijection e (fun _ => rfl) (fun _ _ => rfl)

/-- Expose two iid words without unfolding the law of the whole buffer. -/
theorem inputs_pair {s : Store w g} {k : ℕ} (e : Equiv.Perm (U w × U w))
    {R : State w g → State w g → Prop}
    (rel : ∀ p : U w × U w, ∀ xs : Tape w,
      R { store := s, tape := p.1 :: p.2 :: xs }
        { store := s, tape := (e p).1 :: (e p).2 :: xs }) :
    Coupled R (inputs s (.finite (k + 2))) (inputs s (.finite (k + 2))) := by
  have split : inputs s (.finite (k + 2)) =
      Weight.bind (joint w) fun p =>
        pushforward (fun xs => ({ store := s, tape := p.1 :: p.2 :: xs } : State w g))
          (iid (uniform (2 ^ w)) k) := by
    rw [inputs, iid, iid, joint_bind]
    simp only [pushforward_bind, pushforward_pushforward]
  rw [split]
  apply (permute e).bind
  rintro p _ rfl
  exact coupled_same_draw fun xs _ => rel p xs

/-- Lift a coupling of trials to equal-length tapes, relating every pair of
corresponding words even if the sampler stops before the end. -/
theorem inputs_iid {s : Store w g} {k : ℕ}
    {D : U w → U w → Prop} (pair : Coupled D (uniform (2 ^ w)) (uniform (2 ^ w)))
    {R : State w g → State w g → Prop}
    (rel : ∀ xs ys, List.Forall₂ D xs ys →
      R { store := s, tape := xs } { store := s, tape := ys }) :
    Coupled R (inputs s (.finite k)) (inputs s (.finite k)) := by
  rw [inputs]
  exact (coupled_iid pair k).pushforward _ _ rel

/-- A fresh read acts only on a running state. -/
theorem read_exec (x : Slot g) (l : String) (es : List (Expr w g)) :
    Executes (interpret .fresh (.read x l es)) (fun s =>
      if s.active then pushforward (s.fill x) (uniform (2 ^ w)) else Weight.pure s) :=
  Executes.ite (g := fun s : State w g => s.active = true) Executes.act Executes.skip

/-- Read then transform the state deterministically, keeping the draw explicit. -/
theorem read_update {a : Stmt w g} {f : State w g → State w g}
    (x : Slot g) (l : String) (es : List (Expr w g)) (tail : Update .fresh a f) :
    Executes (interpret .fresh (.seq (.read x l es) a)) (fun s =>
      if s.active then pushforward (fun i => f (s.fill x i)) (uniform (2 ^ w))
      else Weight.pure (f s)) := by
  have cert := (read_exec x l es).seq tail
  have eq (s : State w g) :
      Weight.bind (if s.active then pushforward (s.fill x) (uniform (2 ^ w)) else Weight.pure s)
        (fun t => Weight.pure (f t)) =
      if s.active then pushforward (fun i => f (s.fill x i)) (uniform (2 ^ w))
      else Weight.pure (f s) := by
    split
    · rw [bind_pushforward]; rfl
    · rw [Weight.pure_bind]
  simp only [Weight.outcome_bind, eq] at cert
  exact cert

/-- Replace two live fresh reads with one. The local obligation compares
the two final states on every pair and the first word of its permutation. -/
theorem Align.fuse {x y : Slot g} {z : Slot h} {l m n : String}
    {es fs : List (Expr w g)} {gs : List (Expr w h)}
    {a : Stmt w g} {b : Stmt w h} {f : State w g → State w g} {k : State w h → State w h}
    {R S : State w g → State w h → Prop}
    (e : Equiv.Perm (U w × U w)) (left : Update .fresh a f) (right : Update .fresh b k)
    (live : ∀ s t, R s t → s.active = true ∧ t.active = true)
    (rel : ∀ s t, R s t → ∀ p : U w × U w,
      S (f ((s.fill x p.1).fill y p.2)) (k (t.fill z (e p).1))) :
    Align .fresh R (.seq (.read x l es) (.seq (.read y m fs) a)) (.seq (.read z n gs) b) S := by
  apply Executes.coupling ((read_exec x l es).seq (read_update y m fs left))
    (read_update z n gs right)
  intro s t st
  obtain ⟨hs, ht⟩ := live s t st
  have active (i : U w) : (s.fill x i).active = true := hs
  simp only [Weight.outcome_bind, hs, ht, ite_true, bind_pushforward, active]
  have proj := (permute e).pushforward (fun p => f ((s.fill x p.1).fill y p.2))
    (fun p => k (t.fill z p.1)) (S := S) (by rintro p _ rfl; exact rel s t st p)
  unfold pushforward at proj
  rw [joint_bind, joint_bind] at proj
  have one := uniform_prob (by positivity : 0 < 2 ^ w)
  simp only [Weight.bind_const_of_isProbability _ one] at proj
  exact proj

end
end Kuno.Logic
