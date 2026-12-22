import Kuno.Sampling.Semantics

/-!
# Distributional refinement

An index describes the information shared at a program boundary. Each side
reconstructs its live state from that index, possibly using private randomness.
A refinement gives one abstract transition that explains both implementations.
Boundary rows have mass one. The transition may lose mass through divergence.
-/

namespace Kuno.Sampling
open Lang RelOL
open RelOL.Prob hiding Cmd

noncomputable section

variable {A B C α β γ δ ε ζ X : Type}

/-- Two conditional state laws for each legal index. Put side conditions on
the index type so that even an unreachable row cannot erase mass. -/
structure Boundary (A α β : Type) where
  left : A → Weight α
  right : A → Weight β
  left_prob : ∀ a, Weight.IsProbability (left a)
  right_prob : ∀ a, Weight.IsProbability (right a)

namespace Boundary

/-- Each index determines both states without any private randomness. -/
def points (f : A → α) (g : A → β) : Boundary A α β where
  left a := Weight.pure (f a)
  right a := Weight.pure (g a)
  left_prob _ := Weight.isProbability_pure _
  right_prob _ := Weight.isProbability_pure _

/-- A known pair of starting states, possibly in different local frames. -/
def fixed (x : α) (y : β) : Boundary Unit α β := points (fun _ => x) (fun _ => y)

/-- The reference state is the index. Only the implementation needs a
distribution to reconstruct its private state. -/
def reconstruct (r : α → Weight β) (prob : ∀ a, Weight.IsProbability (r a)) :
    Boundary α α β where
  left := Weight.pure
  right := r
  left_prob := Weight.isProbability_pure
  right_prob := prob

/-- Restrict the indices when reconstruction is meaningful only on legal
states, for example a uniform ticket in a positive reservoir. -/
def reconstructOn (ok : α → Prop) (r : α → Weight β)
    (prob : ∀ a, ok a → Weight.IsProbability (r a)) : Boundary {a // ok a} α β where
  left a := Weight.pure a.val
  right a := r a.val
  left_prob _ := Weight.isProbability_pure _
  right_prob a := prob a.val a.property

/-- A single distribution on indices must explain both marginals. -/
def Matches (I : Boundary A α β) : RAssn α β := fun μ ν =>
  ∃ d : Weight A, Weight.IsSubprob d ∧ μ = Weight.bind d I.left ∧ ν = Weight.bind d I.right

/-- Re-express a boundary by sampling its old index. The same mixing law
must work on both sides, including the probability of entering each case. -/
def mix (I : Boundary A α β) (d : C → Weight A) (prob : ∀ c, Weight.IsProbability (d c)) :
    Boundary C α β where
  left c := Weight.bind (d c) I.left
  right c := Weight.bind (d c) I.right
  left_prob c := (prob c).bind I.left_prob
  right_prob c := (prob c).bind I.right_prob

/-- Each row is an admissible input, via the point mass at its index. -/
theorem row (I : Boundary A α β) (a : A) : I.Matches (I.left a) (I.right a) :=
  ⟨Weight.pure a, Weight.isSubprob_pure _, (Weight.pure_bind ..).symm, (Weight.pure_bind ..).symm⟩

/-- No mixture can hide unequal termination probabilities. -/
theorem Matches.mass_eq {I : Boundary A α β} {μ : Weight α} {ν : Weight β}
    (h : I.Matches μ ν) : Weight.mass μ = Weight.mass ν := by
  obtain ⟨d, _, rfl, rfl⟩ := h
  rw [Weight.mass_bind_of_isProbability d _ (fun a _ => I.left_prob a),
    Weight.mass_bind_of_isProbability d _ (fun a _ => I.right_prob a)]

/-- Check the public view once per exit index, including any visible private data. -/
def Agrees (O : Boundary B γ δ) (f : γ → X) (g : δ → X) : Prop :=
  ∀ b, pushforward f (O.left b) = pushforward g (O.right b)

/-- A common observation on each row remains common after mixing. -/
theorem Matches.observe {O : Boundary B γ δ} {μ : Weight γ} {ν : Weight δ}
    (h : O.Matches μ ν) {f : γ → X} {g : δ → X} (agree : O.Agrees f g) :
    pushforward f μ = pushforward g ν := by
  obtain ⟨d, _, rfl, rfl⟩ := h
  rw [pushforward_bind, pushforward_bind]
  exact congrArg (Weight.bind d) (funext agree)

end Boundary

-- Restrict a law to legal indices without renormalizing or choosing a default.
private theorem restrict_support {ok : α → Prop} {μ : Weight α}
    (valid : ∀ x ∈ Weight.support μ, ok x) :
    pushforward (Subtype.val : {x // ok x} → α) (fun x => μ x.val) = μ := by
  funext x
  by_cases good : ok x
  · exact pushforward_point _ Subtype.val_injective ⟨x, good⟩
  · rw [show μ x = 0 from not_ne_iff.mp (fun h => good (valid x h))]
    by_contra hit
    obtain ⟨z, _, eq⟩ := Weight.exists_support_of_bind_ne_zero
      (fun z : {x // ok x} => μ z.val) (fun z => Weight.pure z.val) x hit
    exact good ((Algebra.Weighted.eq_of_mem_support_pure eq).symm ▸ z.property)

/-- Running either implementation from its input row gives the same law
as taking the abstract step and reconstructing that side's output row. -/
structure Refines (I : Boundary A α β) (p : α → Weight γ) (q : β → Weight δ)
    (O : Boundary B γ δ) (k : A → Weight B) : Prop where
  subprob : ∀ a, Weight.IsSubprob (k a)
  left : ∀ a, Weight.bind (I.left a) p = Weight.bind (k a) O.left
  right : ∀ a, Weight.bind (I.right a) q = Weight.bind (k a) O.right

namespace Refines

variable {I : Boundary A α β} {O : Boundary B γ δ} {p : α → Weight γ}
  {q : β → Weight δ} {k : A → Weight B}

/-- For a real program the left equation already bounds the witness.
In particular, use `Cmd.subprob` without proving termination. -/
theorem ofRows (valid : ∀ s, Weight.IsSubprob (p s))
    (left : ∀ a, Weight.bind (I.left a) p = Weight.bind (k a) O.left)
    (right : ∀ a, Weight.bind (I.right a) q = Weight.bind (k a) O.right) :
    Refines I p q O k := by
  refine ⟨fun a => ?_, left, right⟩
  have bound := (I.left_prob a).isSubprob.bind valid
  rw [left a, Weight.IsSubprob, Weight.mass_bind_of_isProbability _ _ (fun b _ => O.left_prob b)]
    at bound
  exact bound

/-- Transport all input mixtures. The output mixture uses the same witness
on both sides, even if the implementations consume different numbers of words. -/
theorem quad (h : Refines I p q O k) : Prob.quad I.Matches p q O.Matches := by
  rintro _ _ ⟨d, hd, rfl, rfl⟩
  refine ⟨Weight.bind d k, hd.bind h.subprob, ?_, ?_⟩
  · simp only [Weight.outcome_bind, Weight.bind_assoc, h.left]
  · simp only [Weight.outcome_bind, Weight.bind_assoc, h.right]

/-- Choose the common transition independently at each legal input. -/
theorem exists_iff_rows : (∃ k, Refines I p q O k) ↔
    ∀ a, O.Matches (Weight.bind (I.left a) p) (Weight.bind (I.right a) q) := by
  constructor
  · rintro ⟨k, h⟩ a
    exact ⟨k a, h.subprob a, h.left a, h.right a⟩
  · intro rows
    obtain ⟨k, hk⟩ := Classical.axiomOfChoice rows
    exact ⟨k, fun a => (hk a).1, fun a => (hk a).2.1, fun a => (hk a).2.2⟩

/-- Row witnesses are equivalent to the pRelOL semantic quadruple for these
boundaries. The converse tests the quadruple on point masses at the indices. -/
theorem exists_iff_quad : (∃ k, Refines I p q O k) ↔ Prob.quad I.Matches p q O.Matches := by
  constructor
  · rintro ⟨k, h⟩
    exact h.quad
  · exact fun step => exists_iff_rows.mpr fun a => step _ _ (I.row a)

/-- Sequence two certificates that agree on the entire intermediate boundary. -/
theorem seq {T : Boundary C ε ζ} {r : γ → Weight ε} {s : δ → Weight ζ}
    {l : B → Weight C} (first : Refines I p q O k) (second : Refines O r s T l) :
    Refines I (fun x => Weight.bind (p x) r) (fun y => Weight.bind (q y) s) T
      (fun a => Weight.bind (k a) l) := by
  refine ⟨fun a => (first.subprob a).bind second.subprob, fun a => ?_, fun a => ?_⟩
  · rw [← Weight.bind_assoc, first.left, Weight.bind_assoc, Weight.bind_assoc]
    exact congrArg (Weight.bind (k a)) (funext second.left)
  · rw [← Weight.bind_assoc, first.right, Weight.bind_assoc, Weight.bind_assoc]
    exact congrArg (Weight.bind (k a)) (funext second.right)

/-- Split on a shared law of cases. Only positive-weight cases need proofs.
Within a case each side can resolve its own guard on its row's support. -/
theorem ofCases (d : C → Weight A) (prob : ∀ c, Weight.IsProbability (d c))
    {step : C → A → Weight B}
    (valid : ∀ c, ∀ a ∈ Weight.support (d c), Weight.IsSubprob (step c a))
    (left : ∀ c, ∀ a ∈ Weight.support (d c),
      Weight.bind (I.left a) p = Weight.bind (step c a) O.left)
    (right : ∀ c, ∀ a ∈ Weight.support (d c),
      Weight.bind (I.right a) q = Weight.bind (step c a) O.right) :
    Refines (I.mix d prob) p q O (fun c => Weight.bind (d c) (step c)) := by
  refine ⟨fun c => (prob c).isSubprob.bind_of_support (valid c), fun c => ?_, fun c => ?_⟩
  · simp only [Boundary.mix, Weight.bind_assoc]
    exact Weight.bind_congr_on_support _ (left c)
  · simp only [Boundary.mix, Weight.bind_assoc]
    exact Weight.bind_congr_on_support _ (right c)

/-- A single proof on all rows suffices for any initial mixture. -/
theorem cases (d : C → Weight A) (prob : ∀ c, Weight.IsProbability (d c))
    (h : Refines I p q O k) :
    Refines (I.mix d prob) p q O (fun c => Weight.bind (d c) k) :=
  ofCases d prob (step := fun _ => k) (fun _ a _ => h.subprob a)
    (fun _ a _ => h.left a) (fun _ a _ => h.right a)

/-- Change the output representation. Both old rows must be mixtures of the
new rows under the same kernel. Input changes use `cases` in the other direction. -/
theorem change {T : Boundary C γ δ} (h : Refines I p q O k)
    (d : B → Weight C) (prob : ∀ b, Weight.IsProbability (d b))
    (left : ∀ b, O.left b = Weight.bind (d b) T.left)
    (right : ∀ b, O.right b = Weight.bind (d b) T.right) :
    Refines I p q T (fun a => Weight.bind (k a) d) := by
  refine ⟨fun a => (h.subprob a).bind (fun b => (prob b).isSubprob), fun a => ?_, fun a => ?_⟩
  · rw [h.left, Weight.bind_assoc]
    exact congrArg (Weight.bind (k a)) (funext left)
  · rw [h.right, Weight.bind_assoc]
    exact congrArg (Weight.bind (k a)) (funext right)

/-- Synchronized loops may carry random private state on both sides. A guard
must be determined by the index on the support of each row. Only live rows
need a body proof. The least fixed points preserve divergence as missing mass. -/
theorem loop {l : α → Weight α} {r : β → Weight β} {step : A → Weight A}
    {g : α → Prop} {h : β → Prop} {guard : A → Prop}
    (valid : ∀ a, Weight.IsSubprob (step a))
    (gl : ∀ a x, x ∈ Weight.support (I.left a) → (guard a ↔ g x))
    (gr : ∀ a y, y ∈ Weight.support (I.right a) → (guard a ↔ h y))
    (left : ∀ a, guard a → Weight.bind (I.left a) l = Weight.bind (step a) I.left)
    (right : ∀ a, guard a → Weight.bind (I.right a) r = Weight.bind (step a) I.right) :
    Refines I (loopSem g l) (loopSem h r) I (loopSem guard step) :=
  ⟨loopSem_isSubprob _ _ valid, bind_loopSem_reconstruction _ _ _ _ _ gl left,
    bind_loopSem_reconstruction _ _ _ _ _ gr right⟩

/-- Close a certificate from a pair of legal starting states. -/
theorem observe (h : Refines I p q O k) {s : α} {t : β}
    (init : I.Matches (Weight.pure s) (Weight.pure t))
    {f : γ → X} {g : δ → X} (post : O.Agrees f g) :
    pushforward f (p s) = pushforward g (q t) := by
  have out := h.quad _ _ init
  simp only [Weight.outcome_bind, Weight.pure_bind] at out
  exact out.observe post

/-- When the reference states are the indices, the reference program is
the only possible abstract transition. -/
theorem reconstruct_unique {r : α → Weight β} {s : γ → Weight δ}
    {hr : ∀ a, Weight.IsProbability (r a)} {hs : ∀ b, Weight.IsProbability (s b)}
    {l : α → Weight γ}
    (h : Refines (.reconstruct r hr) p q (.reconstruct s hs) l) : l = p := by
  funext a
  simpa only [Boundary.reconstruct, Weight.pure_bind, Weight.bind_pure] using (h.left a).symm

/-- With the reference as the abstract transition, the only nontrivial
obligation is the familiar one-sided reconstruction square. -/
theorem reconstruct_iff {r : α → Weight β} {s : γ → Weight δ}
    (hr : ∀ a, Weight.IsProbability (r a)) (hs : ∀ b, Weight.IsProbability (s b))
    (hp : ∀ x, Weight.IsSubprob (p x)) :
    Refines (.reconstruct r hr) p q (.reconstruct s hs) p ↔
      Prob.quad (lifted r) p q (lifted s) := by
  rw [quad_lifted_iff]
  exact ⟨fun h => h.right, fun step =>
    ⟨hp, fun a => (Weight.pure_bind a p).trans (Weight.bind_pure _).symm, step⟩⟩

/-- Transfer a reconstruction equation on legal inputs. It suffices to
preserve the exit invariant on the support of the reference execution. -/
theorem reconstructOn {P : α → Prop} {Q : γ → Prop} {r : α → Weight β} {s : γ → Weight δ}
    {hr : ∀ a, P a → Weight.IsProbability (r a)} {hs : ∀ b, Q b → Weight.IsProbability (s b)}
    (valid : ∀ a, P a → Weight.IsSubprob (p a))
    (preserve : ∀ a, P a → ∀ b ∈ Weight.support (p a), Q b)
    (step : ∀ a, P a → Weight.bind (r a) q = Weight.bind (p a) s) :
    Refines (.reconstructOn P r hr) p q (.reconstructOn Q s hs) (fun a b => p a.val b.val) := by
  have recover (a : {x // P x}) := restrict_support (preserve a.val a.property)
  refine ⟨fun a => ?_, fun a => ?_, fun a => ?_⟩
  · rw [Weight.IsSubprob, ← mass_pushforward Subtype.val, recover a]
    exact valid a.val a.property
  · exact (Weight.pure_bind a.val p).trans (recover a).symm
  · refine (step a.val a.property).trans ?_
    conv_lhs => rw [← recover a, bind_pushforward]
    rfl

end Refines

/-! ## Recovering state relations and closing sampler proofs -/

namespace Boundary

/-- Index the two point masses by a pair of related states. -/
def related (R : α → β → Prop) : Boundary {xy : α × β // R xy.1 xy.2} α β :=
  points (fun xy => xy.val.1) (fun xy => xy.val.2)

/-- Mixtures of related point masses are exactly couplings of subdistributions.
The subtype of legal indices may be empty, including for two diverging runs. -/
theorem matches_related_iff {R : α → β → Prop} {μ : Weight α} {ν : Weight β}
    (hm : Weight.IsSubprob μ) : (related R).Matches μ ν ↔ Coupled R μ ν := by
  constructor
  · rintro ⟨d, _, rfl, rfl⟩
    exact coupled_same_draw (μ := d) (f := fun z => z.val.1) (g := fun z => z.val.2)
      fun z _ => z.property
  · rintro ⟨joint, pair⟩
    let d : Weight {xy : α × β // R xy.1 xy.2} := fun xy => joint xy.val
    have recover : pushforward Subtype.val d = joint :=
      restrict_support (fun xy h => pair.supported xy.1 xy.2 h)
    refine ⟨d, ?_, ?_, ?_⟩
    · rwa [Weight.IsSubprob, ← mass_pushforward Subtype.val, recover,
        ← mass_margL, pair.margL_eq]
    · rw [← pair.margL_eq, ← pushforward_fst, ← recover, pushforward_pushforward]
      rfl
    · rw [← pair.margR_eq, ← pushforward_snd, ← recover, pushforward_pushforward]
      rfl

end Boundary

variable {w : Nat} {g h : Shape}

/-- The point-state fragment is precisely Kuno's existing command judgment,
even for programs with different frame shapes and partial termination. -/
theorem relates_iff_refines {R S : State w g → State w h → Prop} {p : Cmd w g} {q : Cmd w h} :
    Relates R p q S ↔
      ∃ k, Refines (.related R) p.run q.run (.related S) k := by
  rw [Refines.exists_iff_rows]
  change Relates R p q S ↔ ∀ a : {xy : State w g × State w h // R xy.1 xy.2},
    (Boundary.related S).Matches (Weight.bind (Weight.pure a.val.1) p.run)
      (Weight.bind (Weight.pure a.val.2) q.run)
  simp only [Weight.pure_bind, Boundary.matches_related_iff (p.subprob _)]
  exact ⟨fun step a => step _ _ a.property, fun step s t r => step ⟨(s,t), r⟩⟩

/-- Close a refinement under a fresh sampler contract. Initial rows must be
established by the actual caller, and the observation is checked at every exit. -/
theorem Contract.Equivalent.ofRefines {c : Contract w g X} {p q : Program w g}
    {I : Boundary A (State w g) (State w g)} {O : Boundary B (State w g) (State w g)}
    {k : A → Weight B} (body : Refines I p.body.run q.body.run O k)
    (init : ∀ s, c.allowed s → I.Matches (Weight.pure { store := s }) (Weight.pure { store := s }))
    (post : O.Agrees (fun x => c.observe x.result) (fun y => c.observe y.result)) :
    c.Equivalent p q := by
  intro s ok
  change pushforward c.observe (pushforward State.result _) =
    pushforward c.observe (pushforward State.result _)
  rw [pushforward_pushforward, pushforward_pushforward]
  exact body.observe (init s ok) post

end
end Kuno.Sampling
