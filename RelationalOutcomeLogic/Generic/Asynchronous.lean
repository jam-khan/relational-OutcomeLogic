import RelationalOutcomeLogic.Generic.Coupling
import RelationalOutcomeLogic.Generic.Reconstruction

/-!
# Asynchronous loop couplings

An asynchronous schedule lets either loop step alone while a rank decreases. Its
product loop couples the two loops. The synchronous rule is the special case in
which every step is joint.
-/

universe u v

/-!
## Ranked asynchronous loop couplings

A scheduler selects left, right, or joint steps. Unilateral steps decrease a natural
rank on every supported successor; joint steps may reset it. A single chosen joint
kernel defines the product execution. Its projections are proved equal to the two
original loops, including when joint execution diverges. No uniform rank bound or
global termination assumption is required. The synchronous rule is the case
where every step is joint.
-/

namespace RelOL

/-- Which program a scheduler advances. -/
inductive AsyncMode where
  | left
  | right
  | both
  | done
  deriving DecidableEq

/-- Reverse the two programs while preserving joint execution and exit. -/
def AsyncMode.swap : AsyncMode → AsyncMode
  | .left => .right
  | .right => .left
  | .both => .both
  | .done => .done

@[simp] theorem AsyncMode.swap_swap (m : AsyncMode) : m.swap.swap = m := by
  cases m <;> rfl

end RelOL

namespace RelOL.Algebra.Weighted

variable {κ : Type v} [Semiring κ] [CompleteLattice κ]
variable [SummationSemiring.{u} κ] [OmegaSummationSemiring.{u} κ]
variable {α β σ τ : Type u}

open Generic (loopIter loopSem loopIter_monotone)

/-- A mixed alignment whose unilateral phases cannot stutter forever. -/
structure AsyncSchedule (R : α → β → Prop) (g : α → Prop) (h : β → Prop)
    (k : α → Weight κ α) (l : β → Weight κ β) where
  mode : α × β → AsyncMode
  rank : α × β → ℕ
  guards : ∀ a b, R a b → match mode (a, b) with
    | .left => g a
    | .right => h b
    | .both => g a ∧ h b
    | .done => ¬ g a ∧ ¬ h b
  left : ∀ a b, R a b → mode (a, b) = .left →
    Coupled (fun x y => R x y ∧ rank (x, y) < rank (a, b)) (k a) (Weighted.pure b)
  right : ∀ a b, R a b → mode (a, b) = .right →
    Coupled (fun x y => R x y ∧ rank (x, y) < rank (a, b)) (Weighted.pure a) (l b)
  both : ∀ a b, R a b → mode (a, b) = .both → Coupled R (k a) (l b)

namespace AsyncSchedule

variable {R : α → β → Prop} {g : α → Prop} {h : β → Prop}
  {k : α → Weight κ α} {l : β → Weight κ β}

/-- Choose the local joint once; every finite product approximation uses this kernel. -/
noncomputable def kernel (S : AsyncSchedule R g h k l) : α × β → Weight κ (α × β) := by
  classical
  exact fun p => if hp : R p.1 p.2 then
    if hm : S.mode p = .left then (S.left p.1 p.2 hp hm).choose else
    if hm : S.mode p = .right then (S.right p.1 p.2 hp hm).choose else
    if hm : S.mode p = .both then (S.both p.1 p.2 hp hm).choose else 0
    else 0

omit [CompleteLattice κ] [OmegaSummationSemiring κ] in
theorem kernel_left (S : AsyncSchedule R g h k l) {a : α} {b : β}
    (hab : R a b) (hm : S.mode (a, b) = .left) :
    IsCoupling (fun x y => R x y ∧ S.rank (x, y) < S.rank (a, b))
      (k a) (Weighted.pure b) (S.kernel (a, b)) := by
  classical
  dsimp only [kernel]
  rw [dite_eq_left hab, dite_eq_left hm]
  exact (S.left a b hab hm).choose_spec

omit [CompleteLattice κ] [OmegaSummationSemiring κ] in
theorem kernel_right (S : AsyncSchedule R g h k l) {a : α} {b : β}
    (hab : R a b) (hm : S.mode (a, b) = .right) :
    IsCoupling (fun x y => R x y ∧ S.rank (x, y) < S.rank (a, b))
      (Weighted.pure a) (l b) (S.kernel (a, b)) := by
  classical
  dsimp only [kernel]
  rw [dite_eq_left hab, dite_eq_right (by simp [hm]), dite_eq_left hm]
  exact (S.right a b hab hm).choose_spec

omit [CompleteLattice κ] [OmegaSummationSemiring κ] in
theorem kernel_both (S : AsyncSchedule R g h k l) {a : α} {b : β}
    (hab : R a b) (hm : S.mode (a, b) = .both) :
    IsCoupling R (k a) (l b) (S.kernel (a, b)) := by
  classical
  dsimp only [kernel]
  rw [dite_eq_left hab, dite_eq_right (by simp [hm]), dite_eq_right (by simp [hm]), dite_eq_left hm]
  exact (S.both a b hab hm).choose_spec

omit [CompleteLattice κ] [OmegaSummationSemiring κ] in
theorem kernel_invariant (S : AsyncSchedule R g h k l) {p : α × β}
    (hp : R p.1 p.2) (hactive : S.mode p ≠ .done)
    {q : α × β} (hq : q ∈ Weighted.support (S.kernel p)) : R q.1 q.2 := by
  cases hm : S.mode p with
  | left => exact ((S.kernel_left hp hm).supported q.1 q.2 hq).1
  | right => exact ((S.kernel_right hp hm).supported q.1 q.2 hq).1
  | both => exact (S.kernel_both hp hm).supported q.1 q.2 hq
  | done => exact (hactive hm).elim

end AsyncSchedule

namespace AsyncSchedule

variable {R : α → β → Prop} {g : α → Prop} {h : β → Prop}
  {k : α → Weight κ α} {l : β → Weight κ β}

omit [CompleteLattice κ] [OmegaSummationSemiring κ] in
theorem kernel_step_left (S : AsyncSchedule R g h k l) {p : α × β}
    (hp : R p.1 p.2) (hactive : S.mode p ≠ .done) :
    (g p.1 ∧ pushforward Prod.fst (S.kernel p) = k p.1) ∨
    (pushforward Prod.fst (S.kernel p) = Weighted.pure p.1 ∧
      ∀ q ∈ Weighted.support (S.kernel p), S.rank q < S.rank p) := by
  have hg := S.guards p.1 p.2 hp
  cases hm : S.mode p with
  | left =>
      refine Or.inl ⟨by simpa only [hm] using hg, ?_⟩
      rw [pushforward_fst]
      exact (S.kernel_left hp hm).margL_eq
  | right =>
      refine Or.inr ⟨?_, fun q hq => ((S.kernel_right hp hm).supported q.1 q.2 hq).2⟩
      rw [pushforward_fst]
      exact (S.kernel_right hp hm).margL_eq
  | both =>
      have hguards : g p.1 ∧ h p.2 := by simpa only [hm] using hg
      refine Or.inl ⟨hguards.1, ?_⟩
      rw [pushforward_fst]
      exact (S.kernel_both hp hm).margL_eq
  | done => exact (hactive hm).elim

omit [CompleteLattice κ] [OmegaSummationSemiring κ] in
theorem kernel_step_right (S : AsyncSchedule R g h k l) {p : α × β}
    (hp : R p.1 p.2) (hactive : S.mode p ≠ .done) :
    (h p.2 ∧ pushforward Prod.snd (S.kernel p) = l p.2) ∨
    (pushforward Prod.snd (S.kernel p) = Weighted.pure p.2 ∧
      ∀ q ∈ Weighted.support (S.kernel p), S.rank q < S.rank p) := by
  have hg := S.guards p.1 p.2 hp
  cases hm : S.mode p with
  | left =>
      refine Or.inr ⟨?_, fun q hq => ((S.kernel_left hp hm).supported q.1 q.2 hq).2⟩
      rw [pushforward_snd]
      exact (S.kernel_left hp hm).margR_eq
  | right =>
      refine Or.inl ⟨by simpa only [hm] using hg, ?_⟩
      rw [pushforward_snd]
      exact (S.kernel_right hp hm).margR_eq
  | both =>
      have hguards : g p.1 ∧ h p.2 := by simpa only [hm] using hg
      refine Or.inl ⟨hguards.2, ?_⟩
      rw [pushforward_snd]
      exact (S.kernel_both hp hm).margR_eq
  | done => exact (hactive hm).elim

/-- The selected scheduler's actual product loop has exactly the original terminal marginals. -/
theorem isCoupling_loop (S : AsyncSchedule R g h k l) {a : α} {b : β} (hab : R a b) :
    IsCoupling (fun x y => R x y ∧ ¬ g x ∧ ¬ h y)
      (loopSem g k a) (loopSem h l b)
      (loopSem (fun p => S.mode p ≠ .done) S.kernel (a, b)) := by
  classical
  let G : α × β → Prop := fun p => S.mode p ≠ .done
  have hinv : ∀ p, R p.1 p.2 → G p →
      ∀ q ∈ Weighted.support (S.kernel p), R q.1 q.2 :=
    fun _ hp hactive _ hq => S.kernel_invariant hp hactive hq
  have hdone : ∀ p, R p.1 p.2 → ¬ G p → ¬ g p.1 ∧ ¬ h p.2 := by
    intro p hp hstop
    have hm : S.mode p = .done := not_not.mp hstop
    simpa only [hm] using S.guards p.1 p.2 hp
  refine ⟨?_, ?_, ?_⟩
  · have hproj := pushforward_loopSem Prod.fst (fun p => R p.1 p.2)
      G S.kernel g k S.rank hinv (fun p hp he => (hdone p hp he).1)
      (fun _ hp hactive => S.kernel_step_left hp hactive) (a, b) hab
    simpa only [pushforward_fst] using hproj
  · have hproj := pushforward_loopSem Prod.snd (fun p => R p.1 p.2)
      G S.kernel h l S.rank hinv (fun p hp he => (hdone p hp he).2)
      (fun _ hp hactive => S.kernel_step_right hp hactive) (a, b) hab
    simpa only [pushforward_snd] using hproj
  · intro x y hxy
    have hexit := loopSem_support_invariant G S.kernel (fun p => R p.1 p.2)
      hinv (a, b) hab (x, y) hxy
    exact ⟨hexit.1, hdone (x, y) hexit.1 hexit.2⟩

end AsyncSchedule

/-- Mixed asynchronous loop soundness from local couplings and well-founded stuttering. -/
theorem coupled_loop_async {R : α → β → Prop} {g : α → Prop} {h : β → Prop}
    {k : α → Weight κ α} {l : β → Weight κ β} (S : AsyncSchedule R g h k l)
    {a : α} {b : β} (hab : R a b) :
    Coupled (fun x y => R x y ∧ ¬ g x ∧ ¬ h y) (loopSem g k a) (loopSem h l b) :=
  ⟨_, S.isCoupling_loop hab⟩

/-- Reverse a schedule, turning left-only phases into right-only phases. -/
def AsyncSchedule.swap {R : α → β → Prop} {g : α → Prop} {h : β → Prop}
    {k : α → Weight κ α} {l : β → Weight κ β} (S : AsyncSchedule R g h k l) :
    AsyncSchedule (fun b a => R a b) h g l k where
  mode p := (S.mode (p.2, p.1)).swap
  rank p := S.rank (p.2, p.1)
  guards := by
    intro b a hab
    have hs := S.guards a b hab
    cases hm : S.mode (a, b) <;> simp_all [AsyncMode.swap]
  left := by
    intro b a hab hm
    change (S.mode (a, b)).swap = .left at hm
    have hm' : S.mode (a, b) = .right := by
      have hs := congrArg AsyncMode.swap hm
      rw [AsyncMode.swap_swap] at hs
      simpa only [AsyncMode.swap] using hs
    exact (S.right a b hab hm').swap
  right := by
    intro b a hab hm
    change (S.mode (a, b)).swap = .right at hm
    have hm' : S.mode (a, b) = .left := by
      have hs := congrArg AsyncMode.swap hm
      rw [AsyncMode.swap_swap] at hs
      simpa only [AsyncMode.swap] using hs
    exact (S.left a b hab hm').swap
  both := by
    intro b a hab hm
    change (S.mode (a, b)).swap = .both at hm
    have hm' : S.mode (a, b) = .both := by
      have hs := congrArg AsyncMode.swap hm
      rw [AsyncMode.swap_swap] at hs
      simpa only [AsyncMode.swap] using hs
    exact (S.both a b hab hm').swap

end RelOL.Algebra.Weighted

namespace RelOL.Generic

open Algebra

variable {K : Type v} [Semiring K] [CompleteLattice K]
variable [SummationSemiring.{u} K] [OmegaSummationSemiring.{u} K]
variable {α β : Type u}

/-- A ranked mixed schedule proves exact-coupling pRHL for arbitrary ordered scalar instances. -/
theorem prhl_while_async {R : α → β → Prop} {g : α → Prop} {h : β → Prop}
    {k : α → Weighted.Weight K α} {l : β → Weighted.Weight K β}
    (S : Weighted.AsyncSchedule R g h k l) :
    prhl R (loopSem g k) (loopSem h l) (fun a b => R a b ∧ ¬ g a ∧ ¬ h b) :=
  fun _ _ hab => Weighted.coupled_loop_async S hab

/-- Semantic extension rule for asynchronous loops. A ranked schedule proves
the terminal marginals directly, allowing different numbers of body steps. -/
theorem quad_couple_while_async {R : α → β → Prop} {g : α → Prop} {h : β → Prop}
    {k : α → Weighted.Weight K α} {l : β → Weighted.Weight K β}
    (S : Weighted.AsyncSchedule R g h k l) :
    quad (couple R) (loopSem g k) (loopSem h l)
      (couple (fun a b => R a b ∧ ¬ g a ∧ ¬ h b)) :=
  prhl_iff_quad.mp (prhl_while_async S)

end RelOL.Generic

/-!
## Synchronous loop couplings

The synchronous rule is the asynchronous rule with a schedule whose every step
is joint. No normalization or losslessness assumption is used, and either loop
may diverge.
-/

namespace RelOL.Algebra.Weighted

variable {κ : Type v} [Semiring κ] [CompleteLattice κ]
variable [SummationSemiring.{u} κ] [OmegaSummationSemiring.{u} κ]
variable {α β : Type u}

omit [CompleteLattice κ] [OmegaSummationSemiring κ] in
/-- The schedule that always steps both programs while the guards hold. -/
noncomputable def AsyncSchedule.sync {R : α → β → Prop} (g : α → Prop) (h : β → Prop)
    {k : α → Weight κ α} {l : β → Weight κ β}
    (hsync : ∀ a b, R a b → (g a ↔ h b))
    (hbody : ∀ a b, R a b → g a → Coupled R (k a) (l b)) :
    AsyncSchedule R g h k l := by
  classical
  exact {
    mode := fun p => if g p.1 then .both else .done
    rank := fun _ => 0
    guards := fun a b hab => by
      by_cases ha : g a
      · simpa [ha] using (hsync a b hab).mp ha
      · simpa [ha] using fun hb => ha ((hsync a b hab).mpr hb)
    left := fun a b _ hm => by by_cases ha : g a <;> simp [ha] at hm
    right := fun a b _ hm => by by_cases ha : g a <;> simp [ha] at hm
    both := fun a b hab hm => hbody a b hab (by by_contra ha; simp [ha] at hm) }

/-- Synchronous relational loop soundness, allowing divergence and raw weights. -/
theorem coupled_loop {R : α → β → Prop}
    (g : α → Prop) (h : β → Prop) (k : α → Weight κ α) (l : β → Weight κ β)
    (hsync : ∀ a b, R a b → (g a ↔ h b))
    (hbody : ∀ a b, R a b → g a → Coupled R (k a) (l b))
    {a : α} {b : β} (hab : R a b) :
    Coupled (fun x y => R x y ∧ ¬ g x ∧ ¬ h y)
      (Generic.loopSem g k a) (Generic.loopSem h l b) :=
  coupled_loop_async (AsyncSchedule.sync g h hsync hbody) hab

end RelOL.Algebra.Weighted

namespace RelOL.Generic

open Algebra

variable {K : Type v} [Semiring K] [CompleteLattice K]
variable [SummationSemiring.{u} K] [OmegaSummationSemiring.{u} K]
variable {α β : Type u}

/-- The synchronous pRHL while rule over every ordered summation-semiring instance. -/
theorem prhl_while {R : α → β → Prop}
    (g : α → Prop) (h : β → Prop)
    (k : α → Weighted.Weight K α) (l : β → Weighted.Weight K β)
    (hsync : ∀ a b, R a b → (g a ↔ h b))
    (hbody : prhl (fun a b => R a b ∧ g a) k l R) :
    prhl R (loopSem g k) (loopSem h l) (fun a b => R a b ∧ ¬ g a ∧ ¬ h b) :=
  fun _ _ hab => Weighted.coupled_loop g h k l hsync (fun a b hr hg => hbody a b ⟨hr, hg⟩) hab

/-- Semantic extension rule for synchronized couplings, using the joint schedule. -/
theorem quad_couple_while {R : α → β → Prop}
    (g : α → Prop) (h : β → Prop)
    (k : α → Weighted.Weight K α) (l : β → Weighted.Weight K β)
    (hsync : ∀ a b, R a b → (g a ↔ h b))
    (hbody : quad (couple (fun a b => R a b ∧ g a)) k l (couple R)) :
    quad (couple R) (loopSem g k) (loopSem h l)
      (couple (fun a b => R a b ∧ ¬ g a ∧ ¬ h b)) :=
  prhl_iff_quad.mp (prhl_while g h k l hsync (prhl_iff_quad.mpr hbody))

end RelOL.Generic
