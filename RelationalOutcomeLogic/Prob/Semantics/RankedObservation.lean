import RelationalOutcomeLogic.Prob.Semantics.Loop
import RelationalOutcomeLogic.Algebra.ENNReal.Sequencing

/-!
# Distribution-valued observations of ranked asynchronous executions

An observer reconstructs a distribution of program states from one scheduler
state. A genuine scheduler step reproduces one observed program step. A silent
step preserves the observer's entire distribution and strictly decreases a
natural rank. The full terminating observations agree, including when genuine
steps diverge. No normalization or deterministic observer is required.
-/

namespace RelOL.Prob

variable {α σ : Type*}

noncomputable section

/-- Local genuine or silent observer squares bound every finite scheduler
execution. The upper bound needs no progress or termination premise. -/
theorem bind_loopIter_le_observer
    (C : σ → Weight α) (P G : σ → Prop) (K : σ → Weight σ)
    (g : α → Prop) (k : α → Weight α)
    (hinv : ∀ s, P s → G s → ∀ t ∈ Weight.support (K s), P t)
    (hdone : ∀ s, P s → ¬G s → ∀ a ∈ Weight.support (C s), ¬g a)
    (hstep : ∀ s, P s → G s →
      ((∀ a ∈ Weight.support (C s), g a) ∧
        Weight.bind (K s) C = Weight.bind (C s) k) ∨
      Weight.bind (K s) C = C s)
    (n : Nat) (s : σ) (hs : P s) :
    Weight.bind (loopIter G K n s) C ≤ Weight.bind (C s) (loopSem g k) := by
  induction n generalizing s with
  | zero => simp only [loopIter_zero, Weight.zero_bind]; exact bot_le
  | succ n ih =>
    by_cases hG : G s
    · rw [loopIter_succ_pos hG, Weight.bind_assoc]
      calc
        Weight.bind (K s) (fun t => Weight.bind (loopIter G K n t) C) ≤
            Weight.bind (K s) (fun t => Weight.bind (C t) (loopSem g k)) :=
          Weight.bind_le_bind_on_support _ (fun t ht => ih t (hinv s hs hG t ht))
        _ = Weight.bind (Weight.bind (K s) C) (loopSem g k) :=
          (Weight.bind_assoc _ _ _).symm
        _ = Weight.bind (C s) (loopSem g k) := by
          rcases hstep s hs hG with ⟨hg, hmap⟩ | hmap
          · rw [hmap, Weight.bind_assoc]
            exact Weight.bind_congr_on_support _ fun a ha =>
              (loopSem_pos (hg a ha) k).symm
          · rw [hmap]
    · rw [loopIter_succ_neg hG, Weight.pure_bind]
      apply le_of_eq
      symm
      calc
        Weight.bind (C s) (loopSem g k) = Weight.bind (C s) Weight.pure :=
          Weight.bind_congr_on_support _ fun a ha => loopSem_neg (hdone s hs hG a ha) k
        _ = C s := Weight.bind_pure _

/-- Distributional observer correspondence with ranked silent progress. An
observer may retain hidden random samples; the square concerns their joint law,
rather than a pointwise coupling with an unchanged sampled state. -/
theorem bind_loopSem_ranked
    (C : σ → Weight α) (P G : σ → Prop) (K : σ → Weight σ)
    (g : α → Prop) (k : α → Weight α) (rank : σ → Nat)
    (hinv : ∀ s, P s → G s → ∀ t ∈ Weight.support (K s), P t)
    (hdone : ∀ s, P s → ¬G s → ∀ a ∈ Weight.support (C s), ¬g a)
    (hstep : ∀ s, P s → G s →
      ((∀ a ∈ Weight.support (C s), g a) ∧
        Weight.bind (K s) C = Weight.bind (C s) k) ∨
      (Weight.bind (K s) C = C s ∧
        ∀ t ∈ Weight.support (K s), rank t < rank s))
    (s : σ) (hs : P s) :
    Weight.bind (loopSem G K s) C = Weight.bind (C s) (loopSem g k) := by
  have lower : ∀ n s, P s →
      Weight.bind (C s) (loopIter g k n) ≤ Weight.bind (loopSem G K s) C := by
    intro n
    induction n with
    | zero =>
      intro s _
      simp only [loopIter, Weight.bind_zero]
      exact bot_le
    | succ n ih =>
      have aux : ∀ r s, rank s = r → P s →
          Weight.bind (C s) (loopIter g k (n + 1)) ≤ Weight.bind (loopSem G K s) C := by
        intro r
        induction r using Nat.strong_induction_on with
        | h r ihr =>
          intro s hrs hs
          by_cases hG : G s
          · rw [loopSem_pos hG, Weight.bind_assoc]
            rcases hstep s hs hG with ⟨hg, hmap⟩ | ⟨hmap, hdecr⟩
            · calc
                Weight.bind (C s) (loopIter g k (n + 1)) =
                    Weight.bind (C s) (fun a => Weight.bind (k a) (loopIter g k n)) :=
                  Weight.bind_congr_on_support _ fun a ha => loopIter_succ_pos (hg a ha) k n
                _ = Weight.bind (Weight.bind (C s) k) (loopIter g k n) :=
                  (Weight.bind_assoc _ _ _).symm
                _ = Weight.bind (K s) (fun t => Weight.bind (C t) (loopIter g k n)) := by
                  rw [← hmap, Weight.bind_assoc]
                _ ≤ Weight.bind (K s) (fun t => Weight.bind (loopSem G K t) C) :=
                  Weight.bind_le_bind_on_support _ fun t ht => ih t (hinv s hs hG t ht)
            · calc
                Weight.bind (C s) (loopIter g k (n + 1)) =
                    Weight.bind (K s) (fun t => Weight.bind (C t) (loopIter g k (n + 1))) := by
                  rw [← Weight.bind_assoc, hmap]
                _ ≤ Weight.bind (K s) (fun t => Weight.bind (loopSem G K t) C) := by
                  apply Weight.bind_le_bind_on_support
                  intro t ht
                  exact ihr (rank t) (by simpa only [hrs] using hdecr t ht)
                    t rfl (hinv s hs hG t ht)
          · rw [loopSem_neg hG, Weight.pure_bind]
            apply le_of_eq
            calc
              Weight.bind (C s) (loopIter g k (n + 1)) = Weight.bind (C s) Weight.pure :=
                Weight.bind_congr_on_support _ fun a ha =>
                  loopIter_succ_neg (hdone s hs hG a ha) k n
              _ = C s := Weight.bind_pure _
      exact fun s hs => aux (rank s) s rfl hs
  apply le_antisymm
  · rw [loopSem, Weight.bind_iSup_left _ (fun i j hij => loopIter_monotone G K hij s)]
    apply iSup_le
    intro n
    exact bind_loopIter_le_observer C P G K g k hinv hdone
      (fun t ht hG => (hstep t ht hG).elim Or.inl (fun h => Or.inr h.1)) n s hs
  · rw [loopSem_eq_iSup, Weight.bind_iSup_right _ _ (loopIter_monotone g k)]
    exact iSup_le fun n => lower n s hs

/-- A normalized phase whose every supported step strictly decreases a natural
rank terminates with mass one. The rank may be unbounded across initial states;
normalization is required only at active states satisfying the invariant. -/
theorem loopSem_probability_of_rank (P G : σ → Prop) (K : σ → Weight σ)
    (rank : σ → Nat)
    (hinv : ∀ s, P s → G s → ∀ t ∈ Weight.support (K s), P t)
    (hnormal : ∀ s, P s → G s → Weight.IsProbability (K s))
    (hdecr : ∀ s, P s → G s → ∀ t ∈ Weight.support (K s), rank t < rank s)
    (s : σ) (hs : P s) : Weight.IsProbability (loopSem G K s) := by
  have h := bind_loopSem_ranked (fun _ : σ => Weight.pure ()) P G K
    (fun _ : Unit => False) Weight.pure rank hinv
    (fun _ _ _ _ _ => id)
    (fun t ht hG => Or.inr ⟨Weight.bind_const_of_isProbability
      (K t) (hnormal t ht hG) (Weight.pure ()), hdecr t ht hG⟩) s hs
  simp only [Weight.pure_bind, loopSem_neg (g := fun _ : Unit => False) not_false] at h
  have hm := congrArg Weight.mass h
  rw [Weight.mass_bind_of_isProbability _ _ (fun _ _ => Weight.isProbability_pure ()),
    Weight.mass_pure] at hm
  exact hm

end

end RelOL.Prob
