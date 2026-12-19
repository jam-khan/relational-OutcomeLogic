import RelationalOutcomeLogic.Generic.Loops

/-!
# Distributional reconstruction

`lifted B` relates a weight to its reconstruction through `B`. A ranked observation
relates a loop to a reference loop: visible steps match reference steps, and
silent steps preserve the observation while a rank decreases.
-/

universe u v

/-!
## Distributional invariants induced by a reconstruction kernel

`lifted B` relates an abstract outcome to the concrete outcome obtained by
sequencing it with `B`. Unlike a relation on individual states, it retains the
conditional law of hidden random state. For example, `B` can reconstruct a
pending random buffer conditional on an already emitted history.

The one-step rule requires a local commuting square. It lifts that square to
arbitrary input outcomes, so sequencing and bounded-recursion rules can consume
it without assuming the equality of complete executions. No normalization
assumption is necessary for this algebraic rule; a probabilistic application can
separately require its reconstruction kernels to be normalized.
-/

namespace RelOL.Generic

variable {M : Type u → Type v} [OutcomeModel M]
variable {α β γ δ : Type u}
open OutcomeModel

/-- The concrete outcome has the prescribed conditional reconstruction law. -/
def lifted (B : α → M β) : RAssn M α β := fun μ ν => ν = bind μ B

@[simp] theorem lifted_pure (B : α → M β) (a : α) :
    lifted B (pure a) (B a) := by
  simp only [lifted, OutcomeModel.pure_bind]

theorem lifted_add (B : α → M β) {μ₁ μ₂ : M α} {ν₁ ν₂ : M β}
    (h₁ : lifted B μ₁ ν₁) (h₂ : lifted B μ₂ ν₂) :
    lifted B (add μ₁ μ₂) (add ν₁ ν₂) := by
  change add ν₁ ν₂ = bind (add μ₁ μ₂) B
  rw [add_bind, h₁, h₂]

/-- A local reconstruction square is a relational judgment on every pair of
input outcomes satisfying the distributional invariant. -/
theorem quad_lifted {B : α → M β} {B' : γ → M δ}
    {k : α → M γ} {l : β → M δ}
    (hstep : ∀ a, bind (B a) l = bind (k a) B') :
    quad (lifted B) k l (lifted B') := by
  intro μ ν h
  change bind ν l = bind (bind μ k) B'
  rw [show ν = bind μ B from h, OutcomeModel.bind_assoc, OutcomeModel.bind_assoc]
  exact congrArg (bind μ) (funext hstep)

/-- The one-step premise is exactly the pure-input obligation of the lifted
judgment. Its conclusion, however, applies to arbitrary mixtures. -/
theorem quad_lifted_iff {B : α → M β} {B' : γ → M δ}
    {k : α → M γ} {l : β → M δ} :
    quad (lifted B) k l (lifted B') ↔
      ∀ a, bind (B a) l = bind (k a) B' := by
  constructor
  · intro h a
    have ha := h (pure a) (B a) (lifted_pure B a)
    simpa only [lifted, OutcomeModel.pure_bind] using ha
  · exact quad_lifted

/-- When the final states agree, a reconstruction judgment gives the abstract
result directly, without a final bind against the identity kernel. -/
theorem quad_lifted_pure_iff {B : α → M β} {k : α → M γ} {l : β → M γ} :
    quad (lifted B) k l (lifted OutcomeModel.pure) ↔ ∀ a, bind (B a) l = k a := by
  simp only [quad_lifted_iff, OutcomeModel.bind_pure]

/-- The same invariant with the concrete program on the left. -/
theorem quad_lifted_swap {B : α → M β} {B' : γ → M δ}
    {k : α → M γ} {l : β → M δ}
    (hstep : ∀ a, bind (B a) l = bind (k a) B') :
    quad (lifted B).swap l k (lifted B').swap :=
  quad_swap (quad_lifted hstep)

/-- Extend reconstruction across a branch that has already returned a result. -/
def extendReconstruction (B : α → M β) : Sum α γ → M (Sum β γ)
  | .inl a => bind (B a) (fun b => pure (.inl b))
  | .inr c => pure (.inr c)

/-- Continue a pending state, or retain an already returned result. -/
def dispatch (k : α → M γ) : Sum α γ → M γ
  | .inl a => k a
  | .inr c => pure c

/-- Branching consumes the continuation's specification. Returned outcomes do
not execute that continuation; pending outcomes retain their reconstruction law. -/
theorem quad_lifted_dispatch {B : α → M β}
    {k : α → M γ} {l : β → M γ}
    (h : quad (lifted B) k l (lifted (pure : γ → M γ))) :
    quad (lifted (extendReconstruction (γ := γ) B)) (dispatch k) (dispatch l)
      (lifted (pure : γ → M γ)) := by
  apply quad_lifted
  intro s
  cases s with
  | inl a =>
    simpa only [extendReconstruction, dispatch,
      OutcomeModel.bind_assoc, OutcomeModel.pure_bind] using
      (quad_lifted_iff.mp h) a
  | inr c => simp only [extendReconstruction, dispatch, OutcomeModel.pure_bind]

end RelOL.Generic

/-!
## Ranked observations of weighted loops

An observer `C` maps each scheduler state to a weight over program states. A
visible scheduler step commutes with one program step. A silent step keeps the
observation and decreases a natural rank. Then the scheduler loop and the
program loop have the same terminal observations, including divergence.

The asynchronous coupling rule, the lifted while rule and the reconstruction
rule are instances. No normalization or positivity of the scalar is needed.
-/

namespace RelOL.Algebra.Weighted

variable {κ : Type v} [Semiring κ] [CompleteLattice κ]
variable [SummationSemiring.{u} κ] [OmegaSummationSemiring.{u} κ]
variable {α σ τ : Type u}

open Generic (loopIter loopSem loopIter_monotone loopSem_eq_iSup)

private theorem zero_le' (μ : Weight κ α) : (0 : Weight κ α) ≤ μ := fun a => by
  rw [Pi.zero_apply, OmegaSummationSemiring.zero_eq_bot]
  exact bot_le

/-- Observer squares bound every finite scheduler run. No progress premise is used. -/
theorem bind_loopIter_le_observer
    (C : σ → Weight κ α) (P G : σ → Prop) (K : σ → Weight κ σ)
    (g : α → Prop) (k : α → Weight κ α)
    (hinv : ∀ s, P s → G s → ∀ t ∈ support (K s), P t)
    (hdone : ∀ s, P s → ¬ G s → ∀ a ∈ support (C s), ¬ g a)
    (hstep : ∀ s, P s → G s →
      ((∀ a ∈ support (C s), g a) ∧ bind (K s) C = bind (C s) k) ∨
      bind (K s) C = C s)
    (n : ℕ) (s : σ) (hs : P s) :
    bind (loopIter G K n s) C ≤ bind (C s) (loopSem g k) := by
  induction n generalizing s with
  | zero => rw [loopIter_zero, zero_bind]; exact zero_le' _
  | succ n ih =>
    by_cases hG : G s
    · rw [loopIter_succ_pos hG, bind_assoc]
      calc
        bind (K s) (fun t => bind (loopIter G K n t) C) ≤
            bind (K s) (fun t => bind (C t) (loopSem g k)) :=
          bind_le_bind_on_support _ (fun t ht => ih t (hinv s hs hG t ht))
        _ = bind (bind (K s) C) (loopSem g k) := (bind_assoc _ _ _).symm
        _ = bind (C s) (loopSem g k) := by
          rcases hstep s hs hG with ⟨hg, hmap⟩ | hmap
          · rw [hmap, bind_assoc]
            exact bind_congr_on_support _ fun a ha => (loopSem_pos (hg a ha) k).symm
          · rw [hmap]
    · rw [loopIter_succ_neg hG, pure_bind]
      refine le_of_eq (Eq.symm ?_)
      calc
        bind (C s) (loopSem g k) = bind (C s) pure :=
          bind_congr_on_support _ fun a ha => loopSem_neg (hdone s hs hG a ha) k
        _ = C s := bind_pure _

/-- Ranked observer correspondence: the scheduler loop and the program loop have
the same terminal observation. -/
theorem bind_loopSem_ranked
    (C : σ → Weight κ α) (P G : σ → Prop) (K : σ → Weight κ σ)
    (g : α → Prop) (k : α → Weight κ α) (rank : σ → ℕ)
    (hinv : ∀ s, P s → G s → ∀ t ∈ support (K s), P t)
    (hdone : ∀ s, P s → ¬ G s → ∀ a ∈ support (C s), ¬ g a)
    (hstep : ∀ s, P s → G s →
      ((∀ a ∈ support (C s), g a) ∧ bind (K s) C = bind (C s) k) ∨
      (bind (K s) C = C s ∧ ∀ t ∈ support (K s), rank t < rank s))
    (s : σ) (hs : P s) :
    bind (loopSem G K s) C = bind (C s) (loopSem g k) := by
  have lower : ∀ n s, P s → bind (C s) (loopIter g k n) ≤ bind (loopSem G K s) C := by
    intro n
    induction n with
    | zero =>
      intro s _
      exact (le_of_eq (bind_zero (C s))).trans (zero_le' _)
    | succ n ih =>
      have aux : ∀ r s, rank s = r → P s →
          bind (C s) (loopIter g k (n + 1)) ≤ bind (loopSem G K s) C := by
        intro r
        induction r using Nat.strong_induction_on with
        | ind r ihr =>
          intro s hrs hs
          by_cases hG : G s
          · rw [loopSem_pos hG, bind_assoc]
            rcases hstep s hs hG with ⟨hg, hmap⟩ | ⟨hmap, hdecr⟩
            · calc
                bind (C s) (loopIter g k (n + 1)) =
                    bind (C s) (fun a => bind (k a) (loopIter g k n)) :=
                  bind_congr_on_support _ fun a ha => loopIter_succ_pos (hg a ha) k n
                _ = bind (bind (C s) k) (loopIter g k n) := (bind_assoc _ _ _).symm
                _ = bind (K s) (fun t => bind (C t) (loopIter g k n)) := by
                  rw [← hmap, bind_assoc]
                _ ≤ bind (K s) (fun t => bind (loopSem G K t) C) :=
                  bind_le_bind_on_support _ fun t ht => ih t (hinv s hs hG t ht)
            · calc
                bind (C s) (loopIter g k (n + 1)) =
                    bind (K s) (fun t => bind (C t) (loopIter g k (n + 1))) := by
                  rw [← bind_assoc, hmap]
                _ ≤ bind (K s) (fun t => bind (loopSem G K t) C) := by
                  apply bind_le_bind_on_support
                  intro t ht
                  exact ihr (rank t) (by simpa only [hrs] using hdecr t ht)
                    t rfl (hinv s hs hG t ht)
          · rw [loopSem_neg hG, pure_bind]
            refine le_of_eq ?_
            calc
              bind (C s) (loopIter g k (n + 1)) = bind (C s) pure :=
                bind_congr_on_support _ fun a ha =>
                  loopIter_succ_neg (hdone s hs hG a ha) k n
              _ = C s := bind_pure _
      exact fun s hs => aux (rank s) s rfl hs
  apply le_antisymm
  · rw [Generic.loopSem, bind_iSup_left _ (fun i j hij => loopIter_monotone G K hij s)]
    exact iSup_le fun n => bind_loopIter_le_observer C P G K g k hinv hdone
      (fun t ht hG => (hstep t ht hG).elim Or.inl (fun h => Or.inr h.1)) n s hs
  · rw [loopSem_eq_iSup, bind_iSup_right _ _ (loopIter_monotone g k)]
    exact iSup_le fun n => lower n s hs

/-- A deterministic observer: removing rank-decreasing stutters preserves the
terminal projection. -/
theorem pushforward_loopSem (π : σ → τ) (P : σ → Prop)
    (G : σ → Prop) (K : σ → Weight κ σ) (g : τ → Prop) (k : τ → Weight κ τ)
    (rank : σ → ℕ)
    (hinv : ∀ s, P s → G s → ∀ t ∈ support (K s), P t)
    (hdone : ∀ s, P s → ¬ G s → ¬ g (π s))
    (hstep : ∀ s, P s → G s →
      (g (π s) ∧ pushforward π (K s) = k (π s)) ∨
      (pushforward π (K s) = pure (π s) ∧ ∀ t ∈ support (K s), rank t < rank s))
    (s : σ) (hs : P s) :
    pushforward π (loopSem G K s) = loopSem g k (π s) := by
  have h := bind_loopSem_ranked (fun t => pure (π t)) P G K g k rank hinv
    (fun t ht hG a ha => eq_of_mem_support_pure ha ▸ hdone t ht hG)
    (fun t ht hG => by
      rcases hstep t ht hG with ⟨hg, hmap⟩ | ⟨hmap, hdecr⟩
      · exact Or.inl ⟨fun a ha => eq_of_mem_support_pure ha ▸ hg,
          by simpa only [pushforward, pure_bind] using hmap⟩
      · exact Or.inr ⟨hmap, hdecr⟩) s hs
  simpa only [pushforward, pure_bind] using h

/-- Synchronous reconstruction: a commuting square and guard agreement on the
support of `B` lift to the full loops. -/
theorem bind_loopSem_reconstruction {β : Type u}
    (B : α → Weight κ β) (g : α → Prop) (h : β → Prop)
    (k : α → Weight κ α) (l : β → Weight κ β)
    (hguard : ∀ a b, b ∈ support (B a) → (g a ↔ h b))
    (hstep : ∀ a, g a → bind (B a) l = bind (k a) B) (a : α) :
    bind (B a) (loopSem h l) = bind (loopSem g k a) B :=
  (bind_loopSem_ranked B (fun _ => True) g k h l (fun _ => 0) (fun _ _ _ _ _ => trivial)
    (fun a _ ha b hb => fun hb' => ha ((hguard a b hb).mpr hb'))
    (fun a _ ha => Or.inl ⟨fun b hb => (hguard a b hb).mp ha, (hstep a ha).symm⟩)
    a trivial).symm

end RelOL.Algebra.Weighted

namespace RelOL.Generic

open Algebra Algebra.Weighted

variable {κ : Type v} [Semiring κ] [CompleteLattice κ]
variable [SummationSemiring.{u} κ] [OmegaSummationSemiring.{u} κ]
variable {σ α β : Type u}

/-- Semantic extension rule for a lifted invariant preserved by both loop bodies. -/
theorem quad_lifted_while
    (B : α → Weight κ β) (g : α → Prop) (h : β → Prop)
    (k : α → Weight κ α) (l : β → Weight κ β)
    (hguard : ∀ a b, b ∈ support (B a) → (g a ↔ h b))
    (hbody : quad (lifted B) k l (lifted B)) :
    quad (lifted B) (loopSem g k) (loopSem h l) (lifted B) :=
  quad_lifted (bind_loopSem_reconstruction B g h k l hguard
    (fun a _ => quad_lifted_iff.mp hbody a))

/-- Visible/silent squares for one observer, with a rank on silent steps. -/
structure RankedObservation (C : σ → Weight κ α) (P G : σ → Prop)
    (K : σ → Weight κ σ) (g : α → Prop) (k : α → Weight κ α) where
  rank : σ → ℕ
  done : ∀ s, P s → ¬ G s → ∀ a ∈ support (C s), ¬ g a
  step : ∀ s, P s → G s →
    ((∀ a ∈ support (C s), g a) ∧ bind (K s) C = bind (C s) k) ∨
    (bind (K s) C = C s ∧ ∀ t ∈ support (K s), rank t < rank s)

theorem RankedObservation.sound {C : σ → Weight κ α} {P G : σ → Prop}
    {K : σ → Weight κ σ} {g : α → Prop} {k : α → Weight κ α}
    (O : RankedObservation C P G K g k)
    (hinv : ∀ s, P s → G s → ∀ t ∈ support (K s), P t) (s : σ) (hs : P s) :
    bind (loopSem G K s) C = bind (C s) (loopSem g k) :=
  bind_loopSem_ranked C P G K g k O.rank hinv O.done O.step s hs

/-- Two outcomes observe the same weight of valid control states. -/
def reconstructionPair (P : σ → Prop) (C : σ → Weight κ α) (D : σ → Weight κ β) :
    RAssn (Weight κ) α β := fun μ ν =>
  ∃ ω : Weight κ σ, (∀ s ∈ support ω, P s) ∧ μ = bind ω C ∧ ν = bind ω D

omit [CompleteLattice κ] [OmegaSummationSemiring κ] in
theorem reconstructionPair_pure (P : σ → Prop) (C : σ → Weight κ α) (D : σ → Weight κ β)
    (s : σ) (hs : P s) : reconstructionPair P C D (C s) (D s) :=
  ⟨pure s, fun _ ht => eq_of_mem_support_pure ht ▸ hs,
    (pure_bind s C).symm, (pure_bind s D).symm⟩

omit [CompleteLattice κ] [OmegaSummationSemiring κ] in
/-- Specialize a reconstruction proof to the two views of one valid control state. -/
theorem quad_reconstruction_at {γ δ : Type u} {P : σ → Prop}
    {C : σ → Weight κ α} {D : σ → Weight κ β}
    {k : α → Weight κ γ} {l : β → Weight κ δ} {B : γ → Weight κ δ}
    (h : quad (reconstructionPair P C D) k l (lifted B)) (s : σ) (hs : P s) :
    bind (D s) l = bind (bind (C s) k) B :=
  h _ _ (reconstructionPair_pure P C D s hs)

omit [OmegaSummationSemiring κ] in
/-- Full-loop observations and a reconstruction kernel at exit give the rule. -/
theorem quad_reconstruction_of_observations
    (P G : σ → Prop) (K : σ → Weight κ σ)
    (C : σ → Weight κ α) (D : σ → Weight κ β)
    (g : α → Prop) (h : β → Prop) (k : α → Weight κ α) (l : β → Weight κ β)
    (B : α → Weight κ β)
    (hinv : ∀ s, P s → G s → ∀ t ∈ support (K s), P t)
    (hL : ∀ s, P s → bind (loopSem G K s) C = bind (C s) (loopSem g k))
    (hR : ∀ s, P s → bind (loopSem G K s) D = bind (D s) (loopSem h l))
    (hexit : ∀ s, P s → ¬ G s → D s = bind (C s) B) :
    quad (reconstructionPair P C D) (loopSem g k) (loopSem h l) (lifted B) := by
  rintro μ ν ⟨ω, hω, rfl, rfl⟩
  change bind (bind ω D) (loopSem h l) = bind (bind (bind ω C) (loopSem g k)) B
  simp only [Weighted.bind_assoc]
  apply bind_congr_on_support
  intro s hs
  rw [← hR s (hω s hs), ← Weighted.bind_assoc, ← hL s (hω s hs), Weighted.bind_assoc]
  apply bind_congr_on_support
  intro t ht
  obtain ⟨htP, htG⟩ := loopSem_support_invariant G K P hinv s (hω s hs) t ht
  exact hexit t htP htG

/-- Semantic extension rule for asynchronous reconstruction from two ranked
observers of one control loop. -/
theorem quad_reconstruct_while_ranked
    (P G : σ → Prop) (K : σ → Weight κ σ)
    (C : σ → Weight κ α) (D : σ → Weight κ β)
    (g : α → Prop) (h : β → Prop) (k : α → Weight κ α) (l : β → Weight κ β)
    (B : α → Weight κ β)
    (hinv : ∀ s, P s → G s → ∀ t ∈ support (K s), P t)
    (left : RankedObservation C P G K g k)
    (right : RankedObservation D P G K h l)
    (hexit : ∀ s, P s → ¬ G s → D s = bind (C s) B) :
    quad (reconstructionPair P C D) (loopSem g k) (loopSem h l) (lifted B) :=
  quad_reconstruction_of_observations P G K C D g h k l B hinv
    (left.sound hinv) (right.sound hinv) hexit

end RelOL.Generic
