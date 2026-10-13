import RelationalOutcomeLogic.Prob.Logic.AsyncReconstruction
import RelationalOutcomeLogic.Prob.Coupling.Observation

/-!
# Flat-loop prefetching with hidden, history-dependent samples

The reference loop samples and commits one token per iteration. The implementation
uses separate launch and commit iterations. A latent scheduler has no concrete
sample at its launch transition: the reconstruction law of its ready phase holds
that hidden sample. The launch is silent in the reference view and genuinely
probabilistic in the implementation view.

The reconstruction distribution depends on the committed history. No completed
program equality is assumed by the local squares.
-/

namespace RelOL.Prob.AsyncReconstruction.Prefetch

variable {α : Type*}

/-- A next-token weighted kernel; exact equivalence does not need normalization. -/
abbrev Model (α : Type*) := List α → Weight α

structure RefState (α : Type*) where
  remaining : Nat
  history : List α

structure State (α : Type*) where
  remaining : Nat
  history : List α
  pending : Option α

/-- A proof scheduler records whether a sample is hidden, without recording it. -/
structure Latent (α : Type*) where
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
  simpa only [Generic.lifted, Generic.weight_bind_eq, referenceView, concreteView,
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
