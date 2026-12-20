import Kuno.Logic.Ranked

/-!
# Single-rank, delayed and packed speculative decisions

The caller supplies a uniformly sampled rank in the entire draft, not
a fixed public proposal. Equal histograms use a singleton recovery range.
-/

namespace Kuno.Speculative
open RelOL RelOL.Prob Logic
noncomputable section

abbrev total (q : ℕ → ℕ) (n : ℕ) := excess q (fun _ => 0) n

variable {q p : ℕ → ℕ} {n : ℕ}
variable (bal : ∑ i ∈ Finset.range n, q i = ∑ i ∈ Finset.range n, p i)

def packedRank (q p : ℕ → ℕ) (n : ℕ) :
    Fin (total q n * width q p n) ≃ Ticket q p n :=
  finProdFinEquiv.symm.trans ((Equiv.prodCongr (draftRanks q n) (Equiv.refl _)).trans
    (asPair q p n).symm)

def delayedStep (d : Decision q n) : Weight (Bool × Fin n) :=
  if d.2.val < p d.1 then Weight.pure (true, d.1) else
    pushforward (fun v => independent bal ⟨d.1, d.2, v⟩) (flat (Fin (width q p n)))

private theorem split (d : Decision q n) :
    pushforward (fun v => independent bal ⟨d.1, d.2, v⟩) (flat (Fin (width q p n))) =
      delayedStep bal d := by
  by_cases accept : d.2.val < p d.1
  · have : Nonempty (Fin (width q p n)) := ⟨⟨0, by unfold width; omega⟩⟩
    have keep (v : Fin (width q p n)) : independent bal ⟨d.1, d.2, v⟩ = (true, d.1) := by
      simp [independent, report, token, accept]
    simp only [delayedStep, accept, ite_true, pushforward, keep]
    exact Weight.bind_const_of_isProbability _ flat_prob _
  · simp [delayedStep, accept]

/-- Independent recovery may be delayed past the acceptance check. -/
theorem delay :
    Weight.bind (flat (Fin (total q n))) (fun r => delayedStep bal (draftRanks q n r)) =
      pushforward (independent bal) (flat (Ticket q p n)) := by
  have pair : Draws (independent bal) (fun z => independent bal ((asPair q p n).symm z)) :=
    Draws.of_equiv ((asPair q p n).trans (Equiv.prodPUnit _).symm) (fun _ => rfl)
  have first : Draws (draftRanks q n) id :=
    Draws.of_equiv ((draftRanks q n).trans (Equiv.prodPUnit _).symm) (fun _ => rfl)
  have same := congrArg (fun μ => Weight.bind μ (delayedStep bal)) first.sound
  simp only [bind_pushforward, id_eq] at same
  rw [same, pair.sound, pushforward, flat_product]
  exact congrArg (Weight.bind _) (funext fun d => (split bal d).symm)

/-- Both one-draw transforms preserve the joint law of acceptance and token.
A 64-bit implementation must additionally check the product before packing. -/
theorem recovery :
    let delayed := Weight.bind (flat (Fin (total q n)))
      (fun r => delayedStep bal (draftRanks q n r))
    let packed := pushforward (independent bal ∘ packedRank q p n) (flat _)
    let reuse := pushforward (ranked bal ∘ draftRanks q n) (flat _)
    delayed = packed ∧ delayed = reuse := by
  have pack : Draws (independent bal ∘ packedRank q p n) (independent bal) :=
    Draws.of_equiv ((packedRank q p n).trans (Equiv.prodPUnit _).symm) (fun _ => rfl)
  have reuse : Draws (ranked bal ∘ draftRanks q n) (ranked bal) :=
    Draws.of_equiv ((draftRanks q n).trans (Equiv.prodPUnit _).symm) (fun _ => rfl)
  exact ⟨(delay bal).trans pack.sound.symm,
    (delay bal).trans ((rankedProof bal).sound.trans reuse.sound.symm)⟩

end
end Kuno.Speculative
