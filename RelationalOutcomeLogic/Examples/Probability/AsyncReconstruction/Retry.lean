import RelationalOutcomeLogic.Examples.Probability.AsyncReconstruction.Prefetch

/-!
# History-dependent random retry before prefetching

An empty slot retries launch until a success coin allows a fresh token to be
sampled. Successful launch and commitment remain separate iterations of one flat
implementation loop. The reference still samples and commits in one iteration.

The launch probability may depend on the entire committed history. A reciprocal
potential proves almost-sure completion of each launch phase, without a uniform
positive lower bound on success probabilities. Self-supported failures rule out
a strictly decreasing natural rank when success probability is below one.
-/

namespace RelOL.Prob.AsyncReconstruction.Retry

open Prefetch
open scoped ENNReal

variable {α : Type*}

noncomputable section

attribute [local instance] Classical.propDecidable

/-- The scheduler retries an empty slot; successful launch hides a fresh token
in its reconstruction law. Commitment uses the ordinary prefetch transition. -/
def retryLatentStep (p : Model α) (θ : List α → ℝ≥0∞) (s : Latent α) : Weight (Latent α) :=
  if s.ready then latentStep p s else
    (1 - θ s.history) • Weight.pure s +
      θ s.history • Weight.pure ⟨s.remaining, s.history, true⟩

/-- One real implementation step: fail to launch, sample into the empty slot,
or commit the already sampled token. -/
def retryStep (p : Model α) (θ : List α → ℝ≥0∞) (s : State α) : Weight (State α) :=
  match s.pending with
  | none => (1 - θ s.history) • Weight.pure s + θ s.history • step p s
  | some _ => step p s

def silent (s : Latent α) : Prop := latentGuard s ∧ s.ready = false

def potential (θ : List α → ℝ≥0∞) (s : Latent α) : ℝ≥0∞ :=
  if silent s then (θ s.history)⁻¹ else 0

private theorem coin_sum (θ : List α → ℝ≥0∞) (hθ : ∀ h, θ h ≤ 1) (h : List α) :
    (1 - θ h) + θ h = 1 := tsub_add_cancel_of_le (hθ h)

/-- Every actual scheduler transition is normalized. -/
theorem retryLatentStep_probability (p : Model α) (θ : List α → ℝ≥0∞)
    (hp : ∀ h, Weight.IsProbability (p h)) (hθ : ∀ h, θ h ≤ 1)
    (s : Latent α) : Weight.IsProbability (retryLatentStep p θ s) := by
  cases hr : s.ready with
  | false =>
    simpa only [Weight.IsProbability, retryLatentStep, hr, Bool.false_eq_true, ↓reduceIte,
      Weight.mass_add, Weight.mass_smul, Weight.mass_pure, mul_one] using coin_sum θ hθ s.history
  | true =>
    simp only [retryLatentStep, hr, ↓reduceIte, latentStep]
    exact (hp s.history).bind (fun _ => Weight.isProbability_pure _)

theorem retryLatentStep_invariant (p : Model α) (θ : List α → ℝ≥0∞)
    (s : Latent α) (hs : latentInvariant s) (hg : latentGuard s)
    (t : Latent α) (ht : t ∈ Weight.support (retryLatentStep p θ s)) : latentInvariant t := by
  cases hr : s.ready with
  | true =>
    apply latentStep_invariant p s hs hg t
    simpa only [retryLatentStep, hr, ↓reduceIte] using ht
  | false =>
    simp only [retryLatentStep, hr, Bool.false_eq_true, ↓reduceIte,
      Weight.support_add, Set.mem_union] at ht
    rcases ht with ht | ht
    · have ht' := ((Weight.mem_support_smul_iff _ _ _).mp ht).2
      rw [Weight.support_pure, Set.mem_singleton_iff] at ht'
      exact ht' ▸ hs
    · have ht' := ((Weight.mem_support_smul_iff _ _ _).mp ht).2
      rw [Weight.support_pure, Set.mem_singleton_iff] at ht'
      subst t
      exact fun hz => False.elim (hg hz)

/-- Failure and launch both preserve the complete reference-state distribution. -/
theorem reference_retry (p : Model α) (θ : List α → ℝ≥0∞)
    (hθ : ∀ h, θ h ≤ 1) (s : Latent α) (hs : s.ready = false) :
    Weight.bind (retryLatentStep p θ s) referenceView = referenceView s := by
  simp only [retryLatentStep, hs, Bool.false_eq_true, ↓reduceIte,
    Weight.add_bind, Weight.smul_bind, Weight.pure_bind, referenceView]
  rw [← add_smul, coin_sum θ hθ s.history, one_smul]

/-- The concrete observation sees every retry as an actual implementation step. -/
theorem concrete_retry (p : Model α) (θ : List α → ℝ≥0∞) (s : Latent α) :
    Weight.bind (retryLatentStep p θ s) (concreteView p) =
      Weight.bind (concreteView p s) (retryStep p θ) := by
  cases hr : s.ready with
  | false =>
    simp only [retryLatentStep, hr, Bool.false_eq_true, ↓reduceIte,
      Weight.add_bind, Weight.smul_bind, Weight.pure_bind, concreteView,
      retryStep, step]
  | true =>
    simp only [retryLatentStep, hr, Bool.false_eq_true, ↓reduceIte, latentStep, concreteView,
      Weight.bind_assoc, Weight.pure_bind, retryStep, step]

/-- The local retry inequality pays one iteration and preserves the remaining
reciprocal success budget. No bound on the number of failures is assumed. -/
theorem phase_potential (p : Model α) (θ : List α → ℝ≥0∞)
    (hpos : ∀ h, 0 < θ h) (hθ : ∀ h, θ h ≤ 1)
    (s : Latent α) (hs : silent s) :
    1 + Weight.expectation (retryLatentStep p θ s) (potential θ) = potential θ s := by
  have hready : ¬silent (⟨s.remaining, s.history, true⟩ : Latent α) := by
    simp [silent]
  simp only [retryLatentStep, hs.2, Bool.false_eq_true, ↓reduceIte,
    Weight.expectation_add, Weight.expectation_smul, Weight.expectation_pure,
    potential, if_pos hs, if_neg hready, mul_zero, add_zero]
  have hfinite : θ s.history ≠ ∞ := ne_of_lt ((hθ s.history).trans_lt ENNReal.one_lt_top)
  calc
    1 + (1 - θ s.history) * (θ s.history)⁻¹ =
        θ s.history * (θ s.history)⁻¹ + (1 - θ s.history) * (θ s.history)⁻¹ := by
      rw [ENNReal.mul_inv_cancel (hpos s.history).ne' hfinite]
    _ = (θ s.history + (1 - θ s.history)) * (θ s.history)⁻¹ := (add_mul _ _ _).symm
    _ = (θ s.history)⁻¹ := by rw [add_comm, coin_sum θ hθ s.history, one_mul]

/-- Expected attempts in one active launch phase are bounded by the reciprocal
success probability at its current history. This is a per-phase guarantee. -/
theorem phase_expected_steps_le (p : Model α) (θ : List α → ℝ≥0∞)
    (hpos : ∀ h, 0 < θ h) (hθ : ∀ h, θ h ≤ 1)
    (s : Latent α) (hs : silent s) :
    costSem silent (retryLatentStep p θ) (fun _ => 1) (fun _ => 0) s ≤ (θ s.history)⁻¹ := by
  have h := costSem_le_of_potential silent (retryLatentStep p θ)
    (fun _ => 1) (fun _ => 0) (potential θ)
    (fun t ht => (phase_potential p θ hpos hθ t ht).le) (fun _ _ => zero_le) s
  simpa only [potential, if_pos hs] using h

/-- The generic finite-potential theorem proves every silent retry phase exits
almost surely, even when its duration has unbounded support. -/
theorem phase_probability (p : Model α) (θ : List α → ℝ≥0∞)
    (hp : ∀ h, Weight.IsProbability (p h))
    (hpos : ∀ h, 0 < θ h) (hθ : ∀ h, θ h ≤ 1)
    (s : Latent α) : Weight.IsProbability (loopSem silent (retryLatentStep p θ) s) := by
  apply loopSem_probability_of_potential silent (retryLatentStep p θ)
    (retryLatentStep_probability p θ hp hθ) (potential θ)
    (fun t ht => (phase_potential p θ hpos hθ t ht).le) s
  by_cases hs : silent s
  · simpa only [potential, if_pos hs] using ENNReal.inv_ne_top.mpr (hpos s.history).ne'
  · simp only [potential, if_neg hs, ne_eq, ENNReal.zero_ne_top, not_false_eq_true]

def referenceObservation (p : Model α) (θ : List α → ℝ≥0∞)
    (hp : ∀ h, Weight.IsProbability (p h))
    (hpos : ∀ h, 0 < θ h) (hθ : ∀ h, θ h ≤ 1) :
    ProbabilisticObservation referenceView latentInvariant latentGuard (retryLatentStep p θ)
      refGuard (refStep p) where
  silent := silent
  done := by
    intro t _ ht a ha
    exact fun hg => ht ((reference_guard t a ha).mp hg)
  stutter := fun s _ hs => ⟨hs.1, reference_retry p θ hθ s hs.2⟩
  visible := by
    intro s _ hg hsil
    have hr : s.ready = true := by
      cases h : s.ready
      · exact False.elim (hsil ⟨hg, h⟩)
      · rfl
    refine ⟨fun a ha => (reference_guard s a ha).mpr hg, ?_⟩
    simpa only [retryLatentStep, hr, ↓reduceIte] using reference_commit p s hr
  normalized := fun _ _ => Weight.isProbability_pure _
  progress := fun s _ => phase_probability p θ hp hpos hθ s

def concreteObservation (p : Model α) (θ : List α → ℝ≥0∞)
    (hp : ∀ h, Weight.IsProbability (p h)) :
    ProbabilisticObservation (concreteView p) latentInvariant latentGuard (retryLatentStep p θ)
      guard (retryStep p θ) where
  silent := fun _ => False
  done := by
    intro t _ ht a ha
    exact fun hg => ht ((concrete_guard p t a ha).mp hg)
  stutter := fun _ _ h => False.elim h
  visible := fun s _ hg _ =>
    ⟨fun a ha => (concrete_guard p s a ha).mpr hg, concrete_retry p θ s⟩
  normalized := by
    intro s _
    cases hr : s.ready with
    | false =>
      simp only [concreteView, hr, Bool.false_eq_true, ↓reduceIte]
      exact Weight.isProbability_pure _
    | true =>
      simp only [concreteView, hr, ↓reduceIte]
      exact (hp s.history).bind (fun _ => Weight.isProbability_pure _)
  progress := by
    intro s _
    rw [loopSem_neg (by simp)]
    exact Weight.isProbability_pure _

/-- The asynchronous reconstruction rule consumes only local observer squares
and the reciprocal phase potential, and concludes the full flat-loop relation. -/
theorem retry_quad (p : Model α) (θ : List α → ℝ≥0∞)
    (hp : ∀ h, Weight.IsProbability (p h))
    (hpos : ∀ h, 0 < θ h) (hθ : ∀ h, θ h ≤ 1) :
    Generic.quad (reconstructionPair latentInvariant referenceView (concreteView p))
      (loopSem refGuard (refStep p)) (loopSem guard (retryStep p θ)) (Generic.lifted emptyView) :=
  quad_reconstruct_while_probabilistic latentInvariant latentGuard (retryLatentStep p θ)
    referenceView (concreteView p) refGuard guard (refStep p) (retryStep p θ) emptyView
    (retryLatentStep_invariant p θ) (referenceObservation p θ hp hpos hθ)
    (concreteObservation p θ hp) (terminal_views p)

def run (p : Model α) (θ : List α → ℝ≥0∞) (n : Nat) (h : List α) : Weight (State α) :=
  loopSem guard (retryStep p θ) ⟨n, h, none⟩

theorem run_eq_reference (p : Model α) (θ : List α → ℝ≥0∞)
    (hp : ∀ h, Weight.IsProbability (p h))
    (hpos : ∀ h, 0 < θ h) (hθ : ∀ h, θ h ≤ 1)
    (n : Nat) (h : List α) :
    run p θ n h = Weight.bind (referenceRun p n h) emptyView := by
  let s : Latent α := ⟨n, h, false⟩
  have hs : latentInvariant s := fun _ => rfl
  have hh := retry_quad p θ hp hpos hθ (referenceView s) (concreteView p s)
    (reconstructionPair_pure latentInvariant referenceView (concreteView p) s hs)
  simpa only [Generic.lifted, Generic.weight_bind_eq, referenceView, concreteView,
    s, Bool.false_eq_true, ↓reduceIte, Weight.pure_bind, run, referenceRun] using hh

theorem run_probability (p : Model α) (θ : List α → ℝ≥0∞)
    (hp : ∀ h, Weight.IsProbability (p h))
    (hpos : ∀ h, 0 < θ h) (hθ : ∀ h, θ h ≤ 1)
    (n : Nat) (h : List α) : Weight.IsProbability (run p θ n h) := by
  rw [run_eq_reference p θ hp hpos hθ]
  exact (referenceRun_probability p hp n h).bind (fun _ => Weight.isProbability_pure _)

/-- A positive failure probability puts the current state in its own successor
support, so no strictly decreasing natural rank can justify this silent step. -/
theorem no_strict_silent_rank (p : Model α) (θ : List α → ℝ≥0∞)
    (s : Latent α) (hs : silent s) (hθ : θ s.history < 1) :
    ¬∃ rank : Latent α → Nat,
      ∀ t ∈ Weight.support (retryLatentStep p θ s), rank t < rank s := by
  have hself : s ∈ Weight.support (retryLatentStep p θ s) := by
    simp only [retryLatentStep, hs.2, Bool.false_eq_true, ↓reduceIte,
      Weight.support_add, Set.mem_union]
    left
    apply (Weight.mem_support_smul_iff _ _ _).mpr
    refine ⟨(tsub_pos_iff_lt.mpr hθ).ne', ?_⟩
    simp only [Weight.support_pure, Set.mem_singleton_iff]
  rintro ⟨rank, h⟩
  exact (Nat.lt_irrefl _) (h s hself)

/-- If launch never succeeds, an initially active empty slot has no terminating
outcome. Positive phase progress is therefore essential to the refinement. -/
theorem run_zero_success (p : Model α) (n : Nat) (h : List α) (hn : n ≠ 0) :
    run p (fun _ => 0) n h = 0 := by
  have hiter : ∀ fuel, loopIter guard (retryStep p (fun _ => 0)) fuel
      (⟨n, h, none⟩ : State α) = 0 := by
    intro fuel
    induction fuel with
    | zero => rfl
    | succ fuel ih =>
      rw [loopIter_succ_pos (show guard (⟨n, h, none⟩ : State α) from hn)]
      simpa only [retryStep, tsub_zero, one_smul, zero_smul, add_zero, Weight.pure_bind]
        using ih
  simp only [run, loopSem, hiter, iSup_const]

end

end RelOL.Prob.AsyncReconstruction.Retry
