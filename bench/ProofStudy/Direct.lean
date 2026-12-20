import ProofStudy.Observations

/-! Ordinary Lean equalities of distributions. No commands or derivations. -/

namespace Kuno.Study.Direct
open RelOL RelOL.Prob Logic

variable {A B C : Type} [Fintype A] [Fintype B]

theorem uniformImage (e : A ≃ B) : pushforward e (flat A) = flat B :=
  pushforward_equiv e (fun _ => by simp only [flat, Fintype.card_congr e])

theorem marginal {X : Type} [Finite C] [Nonempty C] {f : A → X} {g : B → X}
    (e : A ≃ B × C) (same : ∀ a, f a = g (e a).1) :
    pushforward f (flat A) = pushforward g (flat B) := by
  let := Fintype.ofFinite C
  rw [funext same, ← pushforward_pushforward (fun a => (e a).1) g,
    ← pushforward_pushforward e Prod.fst, uniformImage, flat_fst]

theorem shuffle : Shuffle.Laws := by
  constructor
  · intro a b f
    let g : Fin a × Fin b → Weight Shuffle.Rows := fun z => f z.1 z.2
    have eq := congrArg (fun μ => Weight.bind μ g) (uniformImage finProdFinEquiv.symm)
    rw [bind_pushforward, flat_product g] at eq
    exact eq
  · intro i f
    have eq := congrArg (fun μ => Weight.bind μ f) (uniformImage Shuffle.insertEquiv)
    rw [bind_pushforward] at eq
    exact eq

open Subset in
theorem subset : Subset.Laws := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i k f
    have eq := marginal (f := fun z : Space i k × Fin (i+1) => addOne i z.1 z.2)
      (g := fun t : Space (i+1) (k+1) => t.val) (floydEquiv i k) (fun _ => rfl)
    simpa only [uniformSet, bind_pushforward, flat_product] using
      congrArg (fun μ => Weight.bind μ f) eq
  · intro i k le
    unfold uniformSet
    rw [← uniformImage (complementEquiv le), pushforward_pushforward, pushforward_pushforward]
    rfl
  · intro s ok f
    cases f
    · obtain ⟨p, hp⟩ := slotRelabel ok
      have eq := congrArg (pushforward (fun x : Fin (s.i+1) => replaceOne s.i s.a.toFinset x))
        (uniformImage p)
      rw [pushforward_pushforward] at eq
      simp only [hp]
      exact eq
    · simp only [append_set, choose, ite_true]

theorem weighted : WeightedLaw := by
  intro a m d h
  let : Nonempty (Fin d) := ⟨⟨0, h.factor⟩⟩
  exact marginal (C := Fin d) finProdFinEquiv.symm (fun _ => rfl)

open Speculative in
theorem ranked : RankedLaw := by
  intro q p n bal
  let : Nonempty (Fin (width q p n)) := ⟨⟨0, by unfold width; omega⟩⟩
  exact marginal (trade bal) (match_reply bal)

open Speculative in
theorem publicProposal : PublicLaw := by
  intro q p n bal unique
  let : Nonempty (Fin (width q p n)) := ⟨⟨0, by unfold width; omega⟩⟩
  exact marginal (trade bal) (matchPublic bal unique)

theorem rejects : Counter.Invalid (fun f g => pushforward f (flat _) = pushforward g (flat _)) := by
  exact Counter.reject fun bad => bad.ne

theorem compiled : Contracts := Proofs.compiled ⟨shuffle, subset, weighted, ranked⟩

end Kuno.Study.Direct
