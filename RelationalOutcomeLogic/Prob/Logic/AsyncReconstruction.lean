import RelationalOutcomeLogic.Generic.Distributional
import RelationalOutcomeLogic.Bridges.Probability
import RelationalOutcomeLogic.Prob.Semantics.RankedObservation
import RelationalOutcomeLogic.Prob.Semantics.ProbabilisticObservation

/-!
# Asynchronous distributional reconstruction

A common control state has two distribution-valued observations. Each program
may advance or wait independently. A waiting observation is preserved as a law;
the other observation may acquire fresh hidden randomness. There is no demand
to relate each sampled concrete state to an unchanged point state by equality.

Local observation squares and progress through silent phases determine both
full-loop observations. At scheduler exit a reconstruction kernel relates them.
The rule lifts this relation to arbitrary mixtures of initial control states.

Ranked phases work for raw weights. Almost-sure phases additionally use normalized
observers and phase losslessness: arbitrary unbounded harmonic weights would not
justify the limit step. Neither rule requires the entire computation to terminate.
-/

namespace RelOL.Prob

universe u
variable {σ α β : Type u}

noncomputable section

/-- Two outcomes are observations of the same distribution of valid control
states. Hidden state is represented by its conditional law in each observer. -/
def reconstructionPair (P : σ → Prop) (C : σ → Weight α) (D : σ → Weight β) :
    Generic.RAssn Weight α β := fun μ ν =>
  ∃ ω : Weight σ, (∀ s ∈ Weight.support ω, P s) ∧
    μ = Weight.bind ω C ∧ ν = Weight.bind ω D

theorem reconstructionPair_pure (P : σ → Prop) (C : σ → Weight α) (D : σ → Weight β)
    (s : σ) (hs : P s) : reconstructionPair P C D (C s) (D s) := by
  refine ⟨Weight.pure s, ?_, (Weight.pure_bind s C).symm, (Weight.pure_bind s D).symm⟩
  intro t ht
  have : t = s := by simpa only [Weight.support_pure, Set.mem_singleton_iff] using ht
  exact this ▸ hs

/-- Local visible/silent squares for one observer, with a rank on silent steps.
The two observers of a relational proof may use different ranks and step modes. -/
structure RankedObservation (C : σ → Weight α) (P G : σ → Prop)
    (K : σ → Weight σ) (g : α → Prop) (k : α → Weight α) where
  rank : σ → ℕ
  done : ∀ s, P s → ¬G s → ∀ a ∈ Weight.support (C s), ¬g a
  step : ∀ s, P s → G s →
    ((∀ a ∈ Weight.support (C s), g a) ∧ Weight.bind (K s) C = Weight.bind (C s) k) ∨
    (Weight.bind (K s) C = C s ∧ ∀ t ∈ Weight.support (K s), rank t < rank s)

theorem RankedObservation.sound {C : σ → Weight α} {P G : σ → Prop}
    {K : σ → Weight σ} {g : α → Prop} {k : α → Weight α}
    (O : RankedObservation C P G K g k)
    (hinv : ∀ s, P s → G s → ∀ t ∈ Weight.support (K s), P t)
    (s : σ) (hs : P s) :
    Weight.bind (loopSem G K s) C = Weight.bind (C s) (loopSem g k) :=
  bind_loopSem_ranked C P G K g k O.rank hinv O.done O.step s hs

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

private theorem quad_reconstruction_of_observations
    (P G : σ → Prop) (K : σ → Weight σ)
    (C : σ → Weight α) (D : σ → Weight β)
    (g : α → Prop) (h : β → Prop) (k : α → Weight α) (l : β → Weight β)
    (B : α → Weight β)
    (hinv : ∀ s, P s → G s → ∀ t ∈ Weight.support (K s), P t)
    (hL : ∀ s, P s → Weight.bind (loopSem G K s) C = Weight.bind (C s) (loopSem g k))
    (hR : ∀ s, P s → Weight.bind (loopSem G K s) D = Weight.bind (D s) (loopSem h l))
    (hexit : ∀ s, P s → ¬G s → D s = Weight.bind (C s) B) :
    Generic.quad (reconstructionPair P C D) (loopSem g k) (loopSem h l)
      (Generic.lifted B) := by
  rintro μ ν ⟨ω, hω, rfl, rfl⟩
  change Weight.bind (Weight.bind ω D) (loopSem h l) =
    Weight.bind (Weight.bind (Weight.bind ω C) (loopSem g k)) B
  simp only [Weight.bind_assoc]
  apply Weight.bind_congr_on_support
  intro s hs
  rw [← hR s (hω s hs)]
  rw [← Weight.bind_assoc, ← hL s (hω s hs), Weight.bind_assoc]
  apply Weight.bind_congr_on_support
  intro t ht
  obtain ⟨htP, htG⟩ := loopSem_support_invariant G K P hinv s (hω s hs) t ht
  exact hexit t htP htG

/-- Mixed asynchronous reconstruction from local ranked observation squares.
Both sides' terminal observations are conclusions, not scheduler premises. -/
theorem quad_reconstruct_while_ranked
    (P G : σ → Prop) (K : σ → Weight σ)
    (C : σ → Weight α) (D : σ → Weight β)
    (g : α → Prop) (h : β → Prop) (k : α → Weight α) (l : β → Weight β)
    (B : α → Weight β)
    (hinv : ∀ s, P s → G s → ∀ t ∈ Weight.support (K s), P t)
    (left : RankedObservation C P G K g k)
    (right : RankedObservation D P G K h l)
    (hexit : ∀ s, P s → ¬G s → D s = Weight.bind (C s) B) :
    Generic.quad (reconstructionPair P C D) (loopSem g k) (loopSem h l)
      (Generic.lifted B) :=
  quad_reconstruction_of_observations P G K C D g h k l B hinv
    (left.sound hinv) (right.sound hinv) hexit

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
