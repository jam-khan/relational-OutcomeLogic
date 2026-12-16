import RelationalOutcomeLogic.Generic.Coupling
import RelationalOutcomeLogic.Generic.Reconstruction

/-!
# Derivations of relational outcome judgments

`Derives P c d Q` records a proof over command syntax. Only the primitive action
rule inspects kernels. In particular, fuel requires proofs about smaller commands,
and the while rule requires a derivation for each round of the body.

`Derives.sound` interprets a proof as a semantic quadruple. The lemmas after
soundness build new derivations using the constructors. Semantic extensions
such as asynchronous loop simulation have separate validity theorems.
-/

universe u v

namespace RelOL.Generic

open OutcomeModel

/-- The core calculus. State types are indices so that symmetry can exchange them.
Indexed splitting requires a way of combining outcomes that commutes with every
continuation. Existential witnesses can range over pairs of input outcomes. -/
inductive Derives {M : Type u → Type v} [OutcomeModel M] [∀ α, CompleteLattice (M α)] :
    {α β : Type u} → RAssn M α β → Cmd M α → Cmd M β → RAssn M α β → Prop where
  /-- Strengthen the precondition and weaken the postcondition. -/
  | consequence {α β : Type u} {P P' Q Q' : RAssn M α β} {c : Cmd M α} {d : Cmd M β}
      (pre : entail P' P) (proof : Derives P c d Q) (post : entail Q Q') :
      Derives P' c d Q'
  /-- Exchange the two programs and both assertions. -/
  | symm {α β : Type u} {P Q : RAssn M α β} {c : Cmd M α} {d : Cmd M β}
      (proof : Derives P c d Q) : Derives P.swap d c Q.swap
  /-- Compose through an intermediate assertion. -/
  | seq {α β : Type u} {P Q S : RAssn M α β} {c c' : Cmd M α} {d d' : Cmd M β}
      (first : Derives P c d Q) (second : Derives Q c' d' S) :
      Derives P (.seq c c') (.seq d d') S
  /-- Combine two additive pieces of the inputs and outputs. -/
  | split {α β : Type u} {P P' Q Q' : RAssn M α β} {c : Cmd M α} {d : Cmd M β}
      (first : Derives P c d Q) (second : Derives P' c d Q') :
      Derives (oplus P P') c d (oplus Q Q')
  /-- Split an indexed family, including infinite families. -/
  | splitFam {α β ι : Type u} {P Q : ι → RAssn M α β} {c : Cmd M α} {d : Cmd M β}
      {L : (ι → M α) → M α} {R : (ι → M β) → M β}
      (left : ∀ (k : α → M α) f, bind (L f) k = L (fun i => bind (f i) k))
      (right : ∀ (l : β → M β) f, bind (R f) l = R (fun i => bind (f i) l))
      (proofs : ∀ i, Derives (P i) c d (Q i)) :
      Derives (oplusFam L R P) c d (oplusFam L R Q)
  /-- Hide a shared witness. -/
  | ex {α β : Type u} {ι : Type v} {P Q : ι → RAssn M α β} {c : Cmd M α} {d : Cmd M β}
      (proofs : ∀ i, Derives (P i) c d (Q i)) :
      Derives (fun x y => ∃ i, P i x y) c d (fun x y => ∃ i, Q i x y)
  /-- Retain both conclusions about the same executions. -/
  | conj {α β : Type u} {P P' Q Q' : RAssn M α β} {c : Cmd M α} {d : Cmd M β}
      (first : Derives P c d Q) (second : Derives P' c d Q') :
      Derives (fun x y => P x y ∧ P' x y) c d (fun x y => Q x y ∧ Q' x y)
  /-- Any programs establish truth. -/
  | top {α β : Type u} (P : RAssn M α β) (c : Cmd M α) (d : Cmd M β) :
      Derives P c d rtop
  /-- An impossible precondition suffices for any conclusion. -/
  | bot {α β : Type u} (c : Cmd M α) (d : Cmd M β) (Q : RAssn M α β) :
      Derives rbot c d Q
  /-- Pair independently proved exact runs, even for different command shapes. -/
  | pair {α β : Type u} {x x' : M α} {y y' : M β} {c : Cmd M α} {d : Cmd M β}
      (left : Derives (exactly x x) c c (exactly x' x'))
      (right : Derives (exactly y y) d d (exactly y' y')) :
      Derives (exactly x y) c d (exactly x' y')
  /-- Skip preserves the current assertion. -/
  | skip {α β : Type u} (P : RAssn M α β) : Derives P .skip .skip P
  /-- Discharge the local obligation for two primitive kernels. -/
  | act {α β : Type u} {P Q : RAssn M α β} {k : α → M α} {l : β → M β}
      (step : ∀ x y, P x y → Q (bind x k) (bind y l)) :
      Derives P (.act k) (.act l) Q
  /-- Add the outputs of the two branches on each side. -/
  | choice {α β : Type u} {P Q Q' : RAssn M α β} {c c' : Cmd M α} {d d' : Cmd M β}
      (first : Derives P c d Q) (second : Derives P c' d' Q') :
      Derives P (.choice c c') (.choice d d') (oplus Q Q')
  /-- Select the true branch on the left support. -/
  | ite_left_pos {α β : Type u} {P Q : RAssn M α β} {g : α → Prop}
      {c c' : Cmd M α} {d : Cmd M β} (guard : ∀ x y, P x y → SupportedIn g x)
      (branch : Derives P c d Q) : Derives P (.ite g c c') d Q
  /-- Select the false branch on the left support. -/
  | ite_left_neg {α β : Type u} {P Q : RAssn M α β} {g : α → Prop}
      {c c' : Cmd M α} {d : Cmd M β} (guard : ∀ x y, P x y → SupportedIn (fun a => ¬ g a) x)
      (branch : Derives P c' d Q) : Derives P (.ite g c c') d Q
  /-- Each round splits the remaining outcomes into continuing and exiting pieces. -/
  | while_fam {α β : Type u} {φ ψ : ℕ → RAssn M α β} {Q : RAssn M α β}
      {g : α → Prop} {h : β → Prop} {c : Cmd M α} {d : Cmd M β}
      (active : ∀ n x y, φ n x y → SupportedIn g x ∧ SupportedIn h y)
      (exits : ∀ n x y, ψ n x y →
        SupportedIn (fun a => ¬ g a) x ∧ SupportedIn (fun b => ¬ h b) y)
      (body : ∀ n, Derives (φ n) c d (oplus (φ (n + 1)) (ψ (n + 1))))
      (conv : SumConverges ψ Q) :
      Derives (oplus (φ 0) (ψ 0)) (.while g c) (.while h d) Q
  /-- Preserve a witness from finite unfoldings while allowing further outcomes. -/
  | fuel {α β : Type u} {P Q : RAssn M α β} {g : α → Prop} {h : β → Prop}
      {c : Cmd M α} {d : Cmd M β} (n m : ℕ)
      (trial : Derives P (Cmd.truncate g c n) (Cmd.truncate h d m) (oplus Q rtop)) :
      Derives P (.while g c) (.while h d) (oplus Q rtop)

namespace Derives

variable {M : Type u → Type v} [OutcomeModel M] [∀ α, CompleteLattice (M α)]
variable {α β : Type u} {P P' Q Q' : RAssn M α β} {c c' : Cmd M α} {d d' : Cmd M β}

/-- Every derivation establishes a valid quadruple in any iteration model. -/
theorem sound [IterationModel M] (proof : Derives P c d Q) : quad P (sem c) (sem d) Q := by
  induction proof with
  | consequence pre _ post ih => exact quad_consequence pre ih post
  | symm _ ih => exact quad_swap ih
  | seq _ _ ih ih' => exact Cmd.quad_seq ih ih'
  | split _ _ ih ih' => exact quad_split ih ih'
  | splitFam left right _ ih => exact quadSem_splitFam (left _) (right _) ih
  | ex _ ih => exact quadSem_exists ih
  | conj _ _ ih ih' => exact quadSem_conj ih ih'
  | top P _ _ => exact quad_rtop P _ _
  | bot _ _ _ => exact quadSem_rbot _ _ _
  | pair _ _ ih ih' =>
    rintro _ _ ⟨rfl, rfl⟩
    exact ⟨(ih _ _ (exactly_self _ _)).1, (ih' _ _ (exactly_self _ _)).2⟩
  | skip P => exact Cmd.quad_skip P
  | act step => exact step
  | choice _ _ ih ih' => exact Cmd.quad_choice ih ih'
  | ite_left_pos guard _ ih => exact Cmd.quad_ite_left_pos guard ih
  | ite_left_neg guard _ ih => exact Cmd.quad_ite_left_neg guard ih
  | while_fam active exits _ conv ih => exact Cmd.quad_while_fam active exits ih conv
  | fuel n m _ ih =>
    apply Cmd.quad_while_fuel n m
    rwa [sem_truncate, sem_truncate] at ih

/-! ## Derived rules -/

/-- It suffices to give a derivation for each pair of inputs satisfying `P`. -/
theorem of_exact (proofs : ∀ x y, P x y → Derives (exactly x y) c d Q) :
    Derives P c d Q := by
  let Input := {p : M α × M β // P p.1 p.2}
  refine consequence ?_ (ex (ι := Input) (P := fun p => exactly p.val.1 p.val.2)
    (Q := fun _ => Q) (fun p => proofs _ _ p.property)) ?_
  · exact fun x y hp => ⟨⟨(x, y), hp⟩, rfl, rfl⟩
  · exact fun _ _ h => h.elim fun _ hq => hq

/-- A primitive action pair determines the exact output from fixed inputs. -/
theorem act_exact (x : M α) (y : M β) (k : α → M α) (l : β → M β) :
    Derives (exactly x y) (.act k) (.act l) (exactly (bind x k) (bind y l)) := by
  apply act
  rintro _ _ ⟨rfl, rfl⟩
  exact exactly_self _ _

/-- A left action against skip leaves the passive input intact. -/
theorem act_left {k : α → M α} (step : ∀ x y, P x y → Q (bind x k) y) :
    Derives P (.act k) .skip Q := by
  refine of_exact fun x y hp => consequence (entail_refl _)
    (pair (act_exact x x k k) (skip (exactly y y))) ?_
  rintro a b ⟨ha, hb⟩
  rw [ha, hb]
  exact step x y hp

/-- Add the active outputs once each and keep exactly one copy of the passive outcome. -/
theorem choice_left_exact {x u v : M α} (y : M β)
    (first : Derives (exactly x x) c c (exactly u u))
    (second : Derives (exactly x x) c' c' (exactly v v)) :
    Derives (exactly x y) (.choice c c') .skip (exactly (add u v) y) := by
  have both := first.choice second
  rw [oplus_exactly] at both
  exact pair both (skip _)

/-- When both guards hold on the supports, run the two true branches. -/
theorem ite_pos {g : α → Prop} {h : β → Prop}
    (guards : ∀ x y, P x y → SupportedIn g x ∧ SupportedIn h y)
    (branch : Derives P c d Q) :
    Derives P (.ite g c c') (.ite h d d') Q :=
  ite_left_pos (fun x y hp => (guards x y hp).1)
    (ite_left_pos (g := h) (fun y x hp => (guards x y hp).2) branch.symm).symm

/-- When both guards fail on the supports, run the two false branches. -/
theorem ite_neg {g : α → Prop} {h : β → Prop}
    (guards : ∀ x y, P x y →
      SupportedIn (fun a => ¬ g a) x ∧ SupportedIn (fun b => ¬ h b) y)
    (branch : Derives P c' d' Q) :
    Derives P (.ite g c c') (.ite h d d') Q :=
  ite_left_neg (fun x y hp => (guards x y hp).1)
    (ite_left_neg (g := h) (fun y x hp => (guards x y hp).2) branch.symm).symm

/-- Split by guard value and reassemble the results of both branches. -/
theorem ite {g : α → Prop} {h : β → Prop}
    (pos : ∀ x y, P x y → SupportedIn g x ∧ SupportedIn h y)
    (neg : ∀ x y, P' x y →
      SupportedIn (fun a => ¬ g a) x ∧ SupportedIn (fun b => ¬ h b) y)
    (yes : Derives P c d Q) (no : Derives P' c' d' Q') :
    Derives (oplus P P') (.ite g c c') (.ite h d d') (oplus Q Q') :=
  split (ite_pos pos yes) (ite_neg neg no)

/-- A commuting square for primitive actions preserves a reconstruction law. -/
theorem lifted_act {B B' : α → M β} {k : α → M α} {l : β → M β}
    (step : ∀ a, bind (B a) l = bind (k a) B') :
    Derives (lifted B) (.act k) (.act l) (lifted B') :=
  act (quad_lifted step)

section Weighted

open Algebra

variable {K : Type v} [Semiring K] [SummationSemiring.{u} K] [CompleteLattice K]

/-- Indexed splitting for weighted outcomes follows from interchange of sums. -/
theorem split_weights {ι : Type u} {P Q : ι → RAssn (Weighted.Weight K) α β}
    {c : Cmd (Weighted.Weight K) α} {d : Cmd (Weighted.Weight K) β}
    (proofs : ∀ i, Derives (P i) c d (Q i)) :
    Derives (oplusFam Weighted.sumWeights Weighted.sumWeights P) c d
      (oplusFam Weighted.sumWeights Weighted.sumWeights Q) :=
  splitFam Weighted.sumWeights_bind Weighted.sumWeights_bind proofs

/-- Statewise couplings suffice for a derivation between primitive actions. -/
theorem couple_act {R S : α → β → Prop}
    {k : α → Weighted.Weight K α} {l : β → Weighted.Weight K β}
    (step : ∀ a b, R a b → Weighted.Coupled S (k a) (l b)) :
    Derives (couple R) (.act k) (.act l) (couple S) :=
  act (quad_couple step)

/-- Combine the branch couplings by adding their joint weights. -/
theorem couple_choice {R S : α → β → Prop}
    {c c' : Cmd (Weighted.Weight K) α} {d d' : Cmd (Weighted.Weight K) β}
    (first : Derives (couple R) c d (couple S))
    (second : Derives (couple R) c' d' (couple S)) :
    Derives (couple R) (.choice c c') (.choice d d') (couple S) :=
  consequence (entail_refl _) (choice first second) (couple_split S)

end Weighted

end Derives

end RelOL.Generic
