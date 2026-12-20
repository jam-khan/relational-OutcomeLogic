import ProofStudy.Observations

/-! Rebuild each case from the existing pRelOL rules, including the local draw
certificates. Calling a finished sampler theorem would charge only a wrapper. -/

namespace Kuno.Study.Relational
open RelOL RelOL.Prob Logic

variable {A B X Y : Type} [Fintype A] [Fintype B]

theorem continueDraw {f : A → X} {g : B → X} (proof : Draws f g) (k : X → Weight Y) :
    Weight.bind (flat A) (fun a => k (f a)) = Weight.bind (flat B) (fun b => k (g b)) := by
  have eq := congrArg (fun μ => Weight.bind μ k) proof.sound
  simpa only [bind_pushforward] using eq

theorem shuffle : Shuffle.Laws := by
  constructor
  · intro a b f
    have law : Draws (finProdFinEquiv.symm : Fin (a*b) ≃ Fin a × Fin b) id :=
      Draws.of_equiv (finProdFinEquiv.symm.trans (Equiv.prodPUnit _).symm) (fun _ => rfl)
    let g : Fin a × Fin b → Weight Shuffle.Rows := fun z => f z.1 z.2
    exact (continueDraw law g).trans (flat_product g)
  · intro i f
    have law : Draws (Shuffle.insertEquiv (n := i)) id :=
      Draws.of_equiv (Shuffle.insertEquiv.trans (Equiv.prodPUnit _).symm) (fun _ => rfl)
    exact continueDraw law f

open Subset in
theorem subset : Subset.Laws := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i k f
    have law : Draws (fun z : Space i k × Fin (i+1) => addOne i z.1 z.2)
        (fun t : Space (i+1) (k+1) => t.val) :=
      Draws.of_equiv (floydEquiv i k) (fun _ => rfl)
    simpa only [uniformSet, bind_pushforward, flat_product] using continueDraw law f
  · intro i k le
    rw [uniformSet, pushforward_pushforward, uniformSet]
    apply Draws.sound
    exact Draws.of_equiv ((complementEquiv le).trans (Equiv.prodPUnit _).symm) (fun _ => rfl)
  · intro s ok f
    apply Draws.sound
    cases f
    · obtain ⟨p, hp⟩ := slotRelabel ok
      exact Draws.of_equiv (p.trans (Equiv.prodPUnit _).symm) hp
    · exact Draws.of_equiv (Equiv.prodPUnit _).symm (append_set s)

open Lang.Programs.Weighted in
theorem weighted : WeightedLaw := by
  intro a m d h
  exact (Draws.divide h.factor (m := m) (f := fun i => label a d (i / d))
    (g := label a d) (fun _ _ => rfl)).sound

open Speculative in
theorem ranked : RankedLaw := by
  intro q p n bal
  let : Nonempty (Fin (width q p n)) := ⟨⟨0, by unfold width; omega⟩⟩
  exact (Draws.of_equiv (trade bal) (match_reply bal)).sound

open Speculative in
theorem publicProposal : PublicLaw := by
  intro q p n bal unique
  let : Nonempty (Fin (width q p n)) := ⟨⟨0, by unfold width; omega⟩⟩
  apply Draws.sound
  exact Draws.of_equiv (trade bal) (matchPublic bal unique)

theorem rejects : Counter.Invalid (fun f g => Draws f g) := by
  exact Counter.reject fun bad proof => bad.ne proof.sound

theorem compiled : Contracts := Proofs.compiled ⟨shuffle, subset, weighted, ranked⟩

end Kuno.Study.Relational
