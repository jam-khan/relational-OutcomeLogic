import RelationalOutcomeLogic.Prob.Reconstruction

/-!
# Prefetching

Asynchronous reconstruction relates a reference sampler to prefetching
implementations with hidden, history-dependent samples.
-/

/-!
## Flat-loop prefetching with hidden, history-dependent samples

The reference loop samples and commits one token per iteration. The implementation
uses separate launch and commit iterations. A latent scheduler has no concrete
sample at its launch transition: the reconstruction law of its ready phase holds
that hidden sample. The launch is silent in the reference view and genuinely
probabilistic in the implementation view.

The reconstruction distribution depends on the committed history. No completed
program equality is assumed by the local squares.
-/

namespace RelOL.Prob.AsyncReconstruction.Prefetch

variable {α : Type}

/-- A next-token weighted kernel; exact equivalence does not need normalization. -/
abbrev Model (α : Type) := List α → Weight α

structure RefState (α : Type) where
  remaining : Nat
  history : List α

structure State (α : Type) where
  remaining : Nat
  history : List α
  pending : Option α

/-- A proof scheduler records whether a sample is hidden, without recording it. -/
structure Latent (α : Type) where
  remaining : Nat
  history : List α
  ready : Bool

def refGuard (s : RefState α) : Prop := s.remaining ≠ 0

def guard (s : State α) : Prop := s.remaining ≠ 0

def latentGuard (s : Latent α) : Prop := s.remaining ≠ 0

/-- Exits have no outstanding hidden sample. -/
def latentInvariant (s : Latent α) : Prop := s.remaining = 0 → s.ready = false

def referenceRank (s : Latent α) : Nat := if s.ready then 0 else 1

noncomputable section

/-- The ordinary sample-and-commit iteration. -/
def refStep (p : Model α) (s : RefState α) : Weight (RefState α) :=
  Weight.bind (p s.history) (fun x => Weight.pure ⟨s.remaining - 1, s.history ++ [x]⟩)

/-- The implementation's single flat-loop body. Launching changes no committed
state; committing uses the saved token and clears the slot. -/
def step (p : Model α) (s : State α) : Weight (State α) :=
  match s.pending with
  | none => Weight.bind (p s.history) (fun x => Weight.pure ⟨s.remaining, s.history, some x⟩)
  | some x => Weight.pure ⟨s.remaining - 1, s.history ++ [x], none⟩

def latentStep (p : Model α) (s : Latent α) : Weight (Latent α) :=
  if s.ready then
    Weight.bind (p s.history) (fun x => Weight.pure ⟨s.remaining - 1, s.history ++ [x], false⟩)
  else Weight.pure ⟨s.remaining, s.history, true⟩

def referenceView (s : Latent α) : Weight (RefState α) :=
  Weight.pure ⟨s.remaining, s.history⟩

/-- Ready states reconstruct a fresh hidden sample under the current history. -/
def concreteView (p : Model α) (s : Latent α) : Weight (State α) :=
  if s.ready then
    Weight.bind (p s.history) (fun x => Weight.pure ⟨s.remaining, s.history, some x⟩)
  else Weight.pure ⟨s.remaining, s.history, none⟩

/-- Terminal reconstruction has an empty pending slot. -/
def emptyView (s : RefState α) : Weight (State α) :=
  Weight.pure ⟨s.remaining, s.history, none⟩

/-- Each local scheduler transition preserves the no-pending-at-exit invariant. -/
theorem latentStep_invariant (p : Model α) (s : Latent α)
    (_hs : latentInvariant s) (hg : latentGuard s)
    (t : Latent α) (ht : t ∈ Weight.support (latentStep p s)) : latentInvariant t := by
  cases hr : s.ready with
  | false =>
    have ht' : t = ⟨s.remaining, s.history, true⟩ := by
      simpa only [latentStep, hr, Bool.false_eq_true, ↓reduceIte,
        Weight.support_pure, Set.mem_singleton_iff] using ht
    subst t
    intro hzero
    exact False.elim (hg hzero)
  | true =>
    simp only [latentStep, hr, ↓reduceIte] at ht
    obtain ⟨x, _, hx⟩ := (Weight.mem_support_bind_iff _ _ _).mp ht
    have ht' : t = ⟨s.remaining - 1, s.history ++ [x], false⟩ := by
      simpa only [Weight.support_pure, Set.mem_singleton_iff] using hx
    subst t
    intro _
    rfl

/-- Launch preserves the reference distribution exactly while decreasing rank. -/
theorem reference_launch (p : Model α) (s : Latent α) (hs : s.ready = false) :
    Weight.bind (latentStep p s) referenceView = referenceView s ∧
      ∀ t ∈ Weight.support (latentStep p s), referenceRank t < referenceRank s := by
  constructor
  · simp only [latentStep, hs, Bool.false_eq_true, ↓reduceIte,
      Weight.pure_bind, referenceView]
  · intro t ht
    have ht' : t = ⟨s.remaining, s.history, true⟩ := by
      simpa only [latentStep, hs, Bool.false_eq_true, ↓reduceIte,
        Weight.support_pure, Set.mem_singleton_iff] using ht
    subst t
    simp [referenceRank, hs]

/-- Committing a reconstructed sample is a genuine reference iteration. -/
theorem reference_commit (p : Model α) (s : Latent α) (hs : s.ready = true) :
    Weight.bind (latentStep p s) referenceView = Weight.bind (referenceView s) (refStep p) := by
  simp only [latentStep, hs, ↓reduceIte, referenceView, Weight.bind_assoc, Weight.pure_bind]
  rfl

/-- Both launch and commit are genuine iterations of the flat implementation.
The launch square reconstructs the random pending value; it does not equate a
sampled state to a deterministic reference state. -/
theorem concrete_step (p : Model α) (s : Latent α) :
    Weight.bind (latentStep p s) (concreteView p) = Weight.bind (concreteView p s) (step p) := by
  cases hr : s.ready <;>
    simp only [latentStep, concreteView, hr, Bool.false_eq_true, ↓reduceIte,
      Weight.bind_assoc, Weight.pure_bind, step]

/-- Exit observations agree through the deterministic terminal reconstruction. -/
theorem terminal_views (p : Model α) (s : Latent α) (hs : latentInvariant s)
    (hg : ¬latentGuard s) : concreteView p s = Weight.bind (referenceView s) emptyView := by
  have hz : s.remaining = 0 := by simpa only [latentGuard, ne_eq, not_not] using hg
  simp only [concreteView, hs hz, Bool.false_eq_true, ↓reduceIte,
    referenceView, Weight.pure_bind, emptyView]

/-- A reference observer retains the scheduler's remaining budget. -/
theorem reference_guard (s : Latent α) (t : RefState α)
    (ht : t ∈ Weight.support (referenceView s)) : refGuard t ↔ latentGuard s := by
  have ht' : t = ⟨s.remaining, s.history⟩ := by
    simpa only [referenceView, Weight.support_pure, Set.mem_singleton_iff] using ht
  subst t
  rfl

/-- Concrete reconstruction also retains the remaining budget, including its
ready phase's randomly sampled token. -/
theorem concrete_guard (p : Model α) (s : Latent α) (t : State α)
    (ht : t ∈ Weight.support (concreteView p s)) : guard t ↔ latentGuard s := by
  cases hr : s.ready with
  | false =>
    have ht' : t = ⟨s.remaining, s.history, none⟩ := by
      simpa only [concreteView, hr, Bool.false_eq_true, ↓reduceIte,
        Weight.support_pure, Set.mem_singleton_iff] using ht
    subst t
    rfl
  | true =>
    simp only [concreteView, hr, ↓reduceIte] at ht
    obtain ⟨x, _, hx⟩ := (Weight.mem_support_bind_iff _ _ _).mp ht
    have ht' : t = ⟨s.remaining, s.history, some x⟩ := by
      simpa only [Weight.support_pure, Set.mem_singleton_iff] using hx
    subst t
    rfl

/-- Local rule premises for the reference observer. A launch is the only silent
phase; its rank decreases from one to zero. -/
def referenceObservation (p : Model α) :
    RankedObservation referenceView latentInvariant latentGuard (latentStep p)
      refGuard (refStep p) where
  rank := referenceRank
  done := by
    intro t _ ht a ha
    exact fun hg => ht ((reference_guard t a ha).mp hg)
  step := by
    intro t _ ht
    cases hr : t.ready with
    | false => exact Or.inr (reference_launch p t hr)
    | true =>
      exact Or.inl ⟨fun a ha => (reference_guard t a ha).mpr ht,
        reference_commit p t hr⟩

/-- Every scheduler phase presents one actual implementation iteration, so this
observer needs no silent-phase decrease. -/
def concreteObservation (p : Model α) :
    RankedObservation (concreteView p) latentInvariant latentGuard (latentStep p)
      guard (step p) where
  rank := fun _ => 0
  done := by
    intro t _ ht a ha
    exact fun hg => ht ((concrete_guard p t a ha).mp hg)
  step := by
    intro t _ ht
    exact Or.inl ⟨fun a ha => (concrete_guard p t a ha).mpr ht, concrete_step p t⟩

/-- Flat-loop refinement from the asynchronous reconstruction rule. The proof
supplies local launch/commit squares and a rank, not a whole-loop equality. -/
theorem prefetch_quad (p : Model α) :
    Generic.quad (reconstructionPair latentInvariant referenceView (concreteView p))
      (loopSem refGuard (refStep p)) (loopSem guard (step p)) (Generic.lifted emptyView) :=
  quad_reconstruct_while_ranked latentInvariant latentGuard (latentStep p)
    referenceView (concreteView p) refGuard guard (refStep p) (step p) emptyView
    (latentStep_invariant p) (referenceObservation p) (concreteObservation p)
    (terminal_views p)

/-- The reference run samples and commits directly. -/
def referenceRun (p : Model α) (n : Nat) (h : List α) : Weight (RefState α) :=
  loopSem refGuard (refStep p) ⟨n, h⟩

/-- The implementation starts with an empty pending slot. -/
def run (p : Model α) (n : Nat) (h : List α) : Weight (State α) :=
  loopSem guard (step p) ⟨n, h, none⟩

/-- The entire flat implementation has the exact reference distribution and
returns with no pending sample, for every history-dependent weighted model. -/
theorem run_eq_reference (p : Model α) (n : Nat) (h : List α) :
    run p n h = Weight.bind (referenceRun p n h) emptyView := by
  let s : Latent α := ⟨n, h, false⟩
  have hs : latentInvariant s := fun _ => rfl
  have hh := prefetch_quad p (referenceView s) (concreteView p s)
    (reconstructionPair_pure latentInvariant referenceView (concreteView p) s hs)
  simpa only [Generic.lifted, Weight.outcome_bind, referenceView, concreteView,
    s, Bool.false_eq_true, ↓reduceIte, Weight.pure_bind, run, referenceRun] using hh

/-- Token observations agree, independently of the different numbers of launch
and commit iterations. -/
theorem run_history (p : Model α) (n : Nat) (h : List α) :
    pushforward State.history (run p n h) = pushforward RefState.history (referenceRun p n h) := by
  rw [run_eq_reference]
  simp only [pushforward, Weight.bind_assoc, emptyView, Weight.pure_bind]

/-- A normalized token model yields a normalized finite-budget reference run. -/
theorem referenceRun_probability (p : Model α) (hp : ∀ h, Weight.IsProbability (p h))
    (n : Nat) (h : List α) : Weight.IsProbability (referenceRun p n h) := by
  induction n generalizing h with
  | zero =>
    rw [referenceRun, loopSem_neg (by simp [refGuard])]
    exact Weight.isProbability_pure _
  | succ n ih =>
    rw [referenceRun, loopSem_pos (by simp [refGuard]), refStep, Weight.bind_assoc]
    simp only [Weight.pure_bind, Nat.add_sub_cancel]
    exact (hp h).bind (fun x => ih (h ++ [x]))

/-- Normalization transfers through the rule-derived full reconstruction. -/
theorem run_probability (p : Model α) (hp : ∀ h, Weight.IsProbability (p h))
    (n : Nat) (h : List α) : Weight.IsProbability (run p n h) := by
  rw [run_eq_reference]
  exact (referenceRun_probability p hp n h).bind (fun _ => Weight.isProbability_pure _)

end

end RelOL.Prob.AsyncReconstruction.Prefetch

/-!
## History-dependent random retry before prefetching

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

variable {α : Type}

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
  simpa only [Generic.lifted, Weight.outcome_bind, referenceView, concreteView,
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
