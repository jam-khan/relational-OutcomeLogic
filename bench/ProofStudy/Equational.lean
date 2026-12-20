import ProofStudy.Observations

/-! A small, benchmark-only calculus. A certificate can rename tickets, discard
a nonempty independent coordinate, or compose two certificates. -/

namespace Kuno.Study.Equational
open RelOL RelOL.Prob Logic

inductive Rewrite {X : Type} : {A B : Type} → [Fintype A] → [Fintype B] →
    (A → X) → (B → X) → Prop where
  | rename {A B : Type} [Fintype A] [Fintype B] {f : A → X} {g : B → X}
      (e : A ≃ B) (same : ∀ a, f a = g (e a)) : Rewrite f g
  | drop {B C : Type} [Fintype B] [Fintype C] [Nonempty C] (g : B → X) :
      Rewrite (fun z : B × C => g z.1) g
  | trans {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
      {f : A → X} {g : B → X} {h : C → X} :
      Rewrite f g → Rewrite g h → Rewrite f h

variable {A B C X Y : Type} [Fintype A] [Fintype B] {f : A → X} {g : B → X}

theorem Rewrite.sound (rule : Rewrite f g) :
    pushforward f (flat A) = pushforward g (flat B) := by
  induction rule with
  | rename e same =>
    have eq := pushforward_equiv (μ := flat _) (ν := flat _) e
      (fun _ => by simp only [flat, Fintype.card_congr e])
    rw [funext same, ← pushforward_pushforward, eq]
  | @drop B C _ _ _ g =>
    rw [← pushforward_pushforward (Prod.fst : B × C → B) g, flat_fst]
  | trans _ _ left right => exact left.trans right

theorem Rewrite.erase [Finite C] [Nonempty C] (e : A ≃ B × C)
    (same : ∀ a, f a = g (e a).1) : Rewrite f g := by
  let := Fintype.ofFinite C
  exact (Rewrite.rename (g := fun z => g z.1) e same).trans (.drop g)

theorem Rewrite.bind (rule : Rewrite f g) (k : X → Weight Y) :
    Weight.bind (flat A) (fun a => k (f a)) = Weight.bind (flat B) (fun b => k (g b)) := by
  have eq := congrArg (fun μ => Weight.bind μ k) rule.sound
  simpa only [bind_pushforward] using eq

theorem shuffle : Shuffle.Laws := by
  constructor
  · intro a b f
    let g : Fin a × Fin b → Weight Shuffle.Rows := fun z => f z.1 z.2
    have rule : Rewrite (finProdFinEquiv.symm : Fin (a*b) ≃ Fin a × Fin b) id :=
      .rename finProdFinEquiv.symm (fun _ => rfl)
    exact (rule.bind g).trans (flat_product g)
  · intro i f
    have rule : Rewrite (Shuffle.insertEquiv (n := i)) id :=
      .rename Shuffle.insertEquiv (fun _ => rfl)
    exact rule.bind f

open Subset in
theorem subset : Subset.Laws := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i k f
    have rule : Rewrite (fun z : Space i k × Fin (i+1) => addOne i z.1 z.2)
        (fun t : Space (i+1) (k+1) => t.val) :=
      .erase (floydEquiv i k) (fun _ => rfl)
    simpa only [uniformSet, bind_pushforward, flat_product] using rule.bind f
  · intro i k le
    rw [uniformSet, pushforward_pushforward, uniformSet]
    apply Rewrite.sound
    exact .rename (complementEquiv le) (fun _ => rfl)
  · intro s ok f
    apply Rewrite.sound
    cases f
    · obtain ⟨p, hp⟩ := slotRelabel ok
      exact .rename p hp
    · exact .rename (Equiv.refl _) (append_set s)

theorem weighted : WeightedLaw := by
  intro a m d h
  let : Nonempty (Fin d) := ⟨⟨0, h.factor⟩⟩
  apply Rewrite.sound
  exact .erase (C := Fin d) finProdFinEquiv.symm (fun _ => rfl)

open Speculative in
theorem ranked : RankedLaw := by
  intro q p n bal
  let : Nonempty (Fin (width q p n)) := ⟨⟨0, by unfold width; omega⟩⟩
  apply Rewrite.sound
  exact .erase (trade bal) (match_reply bal)

open Speculative in
theorem publicProposal : PublicLaw := by
  intro q p n bal unique
  let : Nonempty (Fin (width q p n)) := ⟨⟨0, by unfold width; omega⟩⟩
  apply Rewrite.sound
  exact .erase (trade bal) (matchPublic bal unique)

theorem rejects : Counter.Invalid (fun f g => Rewrite f g) := by
  exact Counter.reject fun bad proof => bad.ne proof.sound

theorem compiled : Contracts := Proofs.compiled ⟨shuffle, subset, weighted, ranked⟩

end Kuno.Study.Equational
