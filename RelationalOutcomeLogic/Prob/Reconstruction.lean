import RelationalOutcomeLogic.Prob.Cost

universe u

/-!
# Almost-surely terminating silent phases

An observer maps each control state to a probability weight. Silent steps keep
the observation in expectation; visible steps advance the observed program. A
silent phase may run unboundedly long if it exits with mass one. Equality uses
the finite total mass of normalized observers: unbounded harmonic weights would
not pass to the limit. The result keeps nontermination mass.
-/

namespace RelOL.Prob

open scoped ENNReal

variable {σ α β : Type u}

noncomputable section

/-- A superharmonic weighted observation bounds the observation at every exit.
No normalization or termination premise is needed for this inequality. -/
theorem bind_loopSem_le_of_invariant (C : σ → Weight α) (P : σ → Prop)
    (g : σ → Prop) (k : σ → Weight σ)
    (hinv : ∀ s, P s → g s → ∀ t ∈ Weight.support (k s), P t)
    (hstep : ∀ s, P s → g s → Weight.bind (k s) C ≤ C s)
    (s : σ) (hs : P s) : Weight.bind (loopSem g k s) C ≤ C s := by
  have hfinite : ∀ n s, P s → Weight.bind (loopIter g k n s) C ≤ C s := by
    intro n
    induction n with
    | zero => intro s _; simp only [loopIter_zero, Weight.zero_bind]; exact bot_le
    | succ n ih =>
      intro s hs
      by_cases hg : g s
      · rw [loopIter_succ_pos hg, Weight.bind_assoc]
        exact (Weight.bind_le_bind_on_support (k s)
          (fun t ht => ih t (hinv s hs hg t ht))).trans (hstep s hs hg)
      · rw [loopIter_succ_neg hg, Weight.pure_bind]
  rw [loopSem, Weight.bind_iSup_left _ (fun _ _ hij => loopIter_monotone g k hij s)]
  exact iSup_le (fun n => hfinite n s hs)

private theorem probability_eq_of_le {μ ν : Weight α}
    (hμ : Weight.IsProbability μ) (hν : Weight.IsProbability ν) (hle : μ ≤ ν) : μ = ν := by
  apply le_antisymm hle
  intro a
  apply le_of_not_gt
  intro hlt
  have hfinite : (∑' a, μ a) ≠ ∞ := by
    change Weight.mass μ ≠ ∞
    rw [hμ]
    exact ENNReal.one_ne_top
  have hstrict := ENNReal.tsum_lt_tsum hfinite hle hlt
  change Weight.mass μ < Weight.mass ν at hstrict
  rw [hμ, hν] at hstrict
  exact (lt_irrefl _) hstrict

/-- A normalized harmonic observer is preserved by an almost-surely terminating
phase. Normalization supplies the finite-mass argument needed for equality. -/
theorem bind_silent_loopSem_eq (C : σ → Weight α) (P : σ → Prop)
    (τ : σ → Prop) (K : σ → Weight σ)
    (hinv : ∀ s, P s → τ s → ∀ t ∈ Weight.support (K s), P t)
    (hstep : ∀ s, P s → τ s → Weight.bind (K s) C = C s)
    (hCprob : ∀ s, P s → Weight.IsProbability (C s))
    (hphase : ∀ s, P s → Weight.IsProbability (loopSem τ K s))
    (s : σ) (hs : P s) : Weight.bind (loopSem τ K s) C = C s := by
  apply probability_eq_of_le
  · change Weight.mass (Weight.bind (loopSem τ K s) C) = 1
    rw [Weight.mass_bind_of_isProbability]
    · exact hphase s hs
    · intro t ht
      exact hCprob t (loopSem_support_invariant τ K P hinv s hs t ht).1
  · exact hCprob s hs
  · exact bind_loopSem_le_of_invariant C P τ K hinv
      (fun t ht hτ => (hstep t ht hτ).le) s hs

/-- Erase silent phases while retaining the exact law of the raw implementation
loop. Visible steps advance the observed program; silent steps may be random and
take arbitrarily long, with an almost-sure exit premise for each phase. -/
theorem bind_loopSem_of_silent_probability
    (C : σ → Weight α) (P : σ → Prop)
    (G τ : σ → Prop) (K : σ → Weight σ)
    (g : α → Prop) (k : α → Weight α)
    (hinv : ∀ s, P s → G s → ∀ t ∈ Weight.support (K s), P t)
    (hdone : ∀ s, P s → ¬G s → ∀ a ∈ Weight.support (C s), ¬g a)
    (hsilent : ∀ s, P s → τ s → G s ∧ Weight.bind (K s) C = C s)
    (hvisible : ∀ s, P s → G s → ¬τ s →
      (∀ a ∈ Weight.support (C s), g a) ∧
        Weight.bind (K s) C = Weight.bind (C s) k)
    (hCprob : ∀ s, P s → Weight.IsProbability (C s))
    (hphase : ∀ s, P s → Weight.IsProbability (loopSem τ K s))
    (s : σ) (hs : P s) :
    Weight.bind (loopSem G K s) C = Weight.bind (C s) (loopSem g k) := by
  have hτinv : ∀ t, P t → τ t → ∀ u ∈ Weight.support (K t), P u :=
    fun t ht hτ => hinv t ht (hsilent t ht hτ).1
  have hclosed : ∀ t, P t → Weight.bind (loopSem τ K t) C = C t :=
    bind_silent_loopSem_eq C P τ K hτinv (fun t ht hτ => (hsilent t ht hτ).2)
      hCprob hphase
  let W : σ → Weight α := fun t => Weight.bind (loopSem G K t) C
  have habsorb : ∀ t, P t → Weight.bind (loopSem τ K t) W ≤ W t := by
    apply bind_loopSem_le_of_invariant W P τ K hτinv
    intro t ht hτ
    change Weight.bind (K t) (fun u => Weight.bind (loopSem G K u) C) ≤
      Weight.bind (loopSem G K t) C
    rw [loopSem_pos (hsilent t ht hτ).1, Weight.bind_assoc]
  have hupper : ∀ n t, P t →
      Weight.bind (loopIter G K n t) C ≤ Weight.bind (C t) (loopSem g k) := by
    apply bind_loopIter_le_observer C P G K g k hinv hdone
    intro t ht hG
    by_cases hτ : τ t
    · exact Or.inr (hsilent t ht hτ).2
    · exact Or.inl (hvisible t ht hG hτ)
  have hlower : ∀ n t, P t → Weight.bind (C t) (loopIter g k n) ≤ W t := by
    intro n
    induction n with
    | zero => intro t _; exact (le_of_eq (Weight.bind_zero (C t))).trans bot_le
    | succ n ih =>
      intro t ht
      calc
        Weight.bind (C t) (loopIter g k (n + 1)) =
            Weight.bind (loopSem τ K t)
              (fun u => Weight.bind (C u) (loopIter g k (n + 1))) := by
          rw [← Weight.bind_assoc, hclosed t ht]
        _ ≤ Weight.bind (loopSem τ K t) W := by
          apply Weight.bind_le_bind_on_support
          intro u hu
          obtain ⟨hPu, hτu⟩ := loopSem_support_invariant τ K P hτinv t ht u hu
          by_cases hGu : G u
          · have hvis := hvisible u hPu hGu hτu
            calc
              Weight.bind (C u) (loopIter g k (n + 1)) =
                  Weight.bind (C u) (fun a => Weight.bind (k a) (loopIter g k n)) :=
                Weight.bind_congr_on_support _
                  (fun a ha => loopIter_succ_pos (hvis.1 a ha) k n)
              _ = Weight.bind (Weight.bind (K u) C) (loopIter g k n) := by
                rw [← Weight.bind_assoc, hvis.2]
              _ = Weight.bind (K u) (fun v => Weight.bind (C v) (loopIter g k n)) :=
                Weight.bind_assoc _ _ _
              _ ≤ Weight.bind (K u) W :=
                Weight.bind_le_bind_on_support _ (fun v hv => ih v (hinv u hPu hGu v hv))
              _ = W u := by
                dsimp only [W]
                rw [loopSem_pos hGu, Weight.bind_assoc]
          · calc
              Weight.bind (C u) (loopIter g k (n + 1)) = Weight.bind (C u) Weight.pure :=
                Weight.bind_congr_on_support _
                  (fun a ha => loopIter_succ_neg (hdone u hPu hGu a ha) k n)
              _ = W u := by
                dsimp only [W]
                rw [loopSem_neg hGu, Weight.pure_bind, Weight.bind_pure]
              _ ≤ W u := le_rfl
        _ ≤ W t := habsorb t ht
  apply le_antisymm
  · rw [loopSem, Weight.bind_iSup_left _ (fun _ _ hij => loopIter_monotone G K hij s)]
    exact iSup_le (fun n => hupper n s hs)
  · rw [loopSem_eq_iSup, Weight.bind_iSup_right _ _ (loopIter_monotone g k)]
    exact iSup_le (fun n => hlower n s hs)

/-- A finite expected-step potential discharges the phase-termination premise.
The potential is checked on the silent loop; visible steps need not decrease it. -/
theorem bind_loopSem_of_silent_potential
    (C : σ → Weight α) (P : σ → Prop)
    (G τ : σ → Prop) (K : σ → Weight σ)
    (g : α → Prop) (k : α → Weight α)
    (hinv : ∀ s, P s → G s → ∀ t ∈ Weight.support (K s), P t)
    (hdone : ∀ s, P s → ¬G s → ∀ a ∈ Weight.support (C s), ¬g a)
    (hsilent : ∀ s, P s → τ s → G s ∧ Weight.bind (K s) C = C s)
    (hvisible : ∀ s, P s → G s → ¬τ s →
      (∀ a ∈ Weight.support (C s), g a) ∧
        Weight.bind (K s) C = Weight.bind (C s) k)
    (hCprob : ∀ s, P s → Weight.IsProbability (C s))
    (hKprob : ∀ s, Weight.IsProbability (K s))
    (V : σ → ℝ≥0∞)
    (hVstep : ∀ s, τ s → 1 + Weight.expectation (K s) V ≤ V s)
    (hVfinite : ∀ s, P s → V s ≠ ∞)
    (s : σ) (hs : P s) :
    Weight.bind (loopSem G K s) C = Weight.bind (C s) (loopSem g k) :=
  bind_loopSem_of_silent_probability C P G τ K g k hinv hdone hsilent hvisible hCprob
    (fun t ht => loopSem_probability_of_potential τ K hKprob V hVstep t (hVfinite t ht)) s hs

/-- Local squares with an almost-surely completed silent phase. Normalized
observers prevent an unbounded harmonic quantity from escaping in the limit. -/
structure ProbabilisticObservation (C : σ → Weight α) (P G : σ → Prop)
    (K : σ → Weight σ) (g : α → Prop) (k : α → Weight α) where
  silent : σ → Prop
  done : ∀ s, P s → ¬G s → ∀ a ∈ Weight.support (C s), ¬g a
  stutter : ∀ s, P s → silent s → G s ∧ Weight.bind (K s) C = C s
  visible : ∀ s, P s → G s → ¬silent s →
    (∀ a ∈ Weight.support (C s), g a) ∧ Weight.bind (K s) C = Weight.bind (C s) k
  normalized : ∀ s, P s → Weight.IsProbability (C s)
  progress : ∀ s, P s → Weight.IsProbability (loopSem silent K s)

theorem ProbabilisticObservation.sound {C : σ → Weight α} {P G : σ → Prop}
    {K : σ → Weight σ} {g : α → Prop} {k : α → Weight α}
    (O : ProbabilisticObservation C P G K g k)
    (hinv : ∀ s, P s → G s → ∀ t ∈ Weight.support (K s), P t)
    (s : σ) (hs : P s) :
    Weight.bind (loopSem G K s) C = Weight.bind (C s) (loopSem g k) :=
  bind_loopSem_of_silent_probability C P G O.silent K g k hinv O.done
    O.stutter O.visible O.normalized O.progress s hs

/-- Mixed asynchronous reconstruction with almost-sure silent phases. Each
observer can select its own silent phase; these phases may be unbounded. -/
theorem quad_reconstruct_while_probabilistic
    (P G : σ → Prop) (K : σ → Weight σ)
    (C : σ → Weight α) (D : σ → Weight β)
    (g : α → Prop) (h : β → Prop) (k : α → Weight α) (l : β → Weight β)
    (B : α → Weight β)
    (hinv : ∀ s, P s → G s → ∀ t ∈ Weight.support (K s), P t)
    (left : ProbabilisticObservation C P G K g k)
    (right : ProbabilisticObservation D P G K h l)
    (hexit : ∀ s, P s → ¬G s → D s = Weight.bind (C s) B) :
    Generic.quad (reconstructionPair P C D) (loopSem g k) (loopSem h l)
      (Generic.lifted B) :=
  quad_reconstruction_of_observations P G K C D g h k l B hinv
    (left.sound hinv) (right.sound hinv) hexit

end

end RelOL.Prob
