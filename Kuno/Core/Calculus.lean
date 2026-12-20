import Kuno.Core.Relations

/-! # The relational outcome calculus -/

/-! ## Commands and interpretation -/

section
universe u v

namespace RelOL.Generic

/-- Commands over an outcome model `M` and a state type `α`. -/
inductive Cmd (M : Type u → Type v) (α : Type u) : Type (max u v) where
  | skip
  | act (k : α → M α)
  | seq (c d : Cmd M α)
  | ite (g : α → Prop) (c d : Cmd M α)
  | choice (c d : Cmd M α)
  | while (g : α → Prop) (c : Cmd M α)

variable {M : Type u → Type v} [OutcomeModel M] [∀ α, CompleteLattice (M α)]
variable {α β : Type u}
open OutcomeModel

attribute [local instance] Classical.propDecidable

/-- Deterministic update. -/
def Cmd.assign (f : α → α) : Cmd M α := .act fun a => OutcomeModel.pure (f a)

/-- The outcome of a command from one state; `empty` is divergence. -/
noncomputable def sem : Cmd M α → α → M α
  | .skip => OutcomeModel.pure
  | .act k => k
  | .seq c d => fun a => bind (sem c a) (sem d)
  | .ite g c d => fun a => if g a then sem c a else sem d a
  | .choice c d => fun a => add (sem c a) (sem d a)
  | .while g c => loopSem g (sem c)

@[simp] theorem sem_skip : sem (.skip : Cmd M α) = OutcomeModel.pure := rfl
@[simp] theorem sem_act (k : α → M α) : sem (.act k) = k := rfl
@[simp] theorem sem_assign (f : α → α) (a : α) :
    sem (.assign f : Cmd M α) a = OutcomeModel.pure (f a) := rfl
@[simp] theorem sem_seq (c d : Cmd M α) (a : α) :
    sem (.seq c d) a = bind (sem c a) (sem d) := rfl
@[simp] theorem sem_choice (c d : Cmd M α) (a : α) :
    sem (.choice c d) a = add (sem c a) (sem d a) := rfl
@[simp] theorem sem_while (g : α → Prop) (c : Cmd M α) :
    sem (.while g c) = loopSem g (sem c) := rfl

@[simp] theorem sem_ite_pos {g : α → Prop} {a : α} (h : g a) (c d : Cmd M α) :
    sem (.ite g c d) a = sem c a := ite_eq_left h

@[simp] theorem sem_ite_neg {g : α → Prop} {a : α} (h : ¬ g a) (c d : Cmd M α) :
    sem (.ite g c d) a = sem d a := ite_eq_right h

/-- Unfold a loop for at most `n` guard tests. Running out of fuel gives no outcome. -/
def Cmd.truncate (g : α → Prop) (c : Cmd M α) : ℕ → Cmd M α
  | 0 => .act fun _ => OutcomeModel.empty
  | n + 1 => .ite g (.seq c (truncate g c n)) .skip

/-- Syntactic truncation implements the semantic loop approximants. -/
theorem sem_truncate (g : α → Prop) (c : Cmd M α) (n : ℕ) :
    sem (Cmd.truncate g c n) = loopIter g (sem c) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext a
    by_cases ha : g a
    · rw [Cmd.truncate, sem_ite_pos ha, sem_seq, ih, loopIter_succ_pos ha]
    · rw [Cmd.truncate, sem_ite_neg ha, sem_skip, loopIter_succ_neg ha]

theorem bind_sem_ite_pos {g : α → Prop} {x : M α} (hx : SupportedIn g x) (c d : Cmd M α) :
    bind x (sem (.ite g c d)) = bind x (sem c) :=
  bind_congr_of_supportedIn hx fun _ ha => sem_ite_pos ha c d

theorem bind_sem_ite_neg {g : α → Prop} {x : M α} (hx : SupportedIn (fun a => ¬ g a) x)
    (c d : Cmd M α) : bind x (sem (.ite g c d)) = bind x (sem d) :=
  bind_congr_of_supportedIn hx fun _ ha => sem_ite_neg ha c d

section Loops

variable [IterationModel M]

theorem sem_while_pos {g : α → Prop} {a : α} (h : g a) (c : Cmd M α) :
    sem (.while g c) a = bind (sem c a) (sem (.while g c)) := loopSem_pos h _

theorem sem_while_neg {g : α → Prop} {a : α} (h : ¬ g a) (c : Cmd M α) :
    sem (.while g c) a = OutcomeModel.pure a := loopSem_neg h _

end Loops

namespace Cmd

variable {P P₁ P₂ : RAssn M α β} {Q Q₁ Q₂ S : RAssn M α β}

/-- Skip rule. -/
theorem quad_skip (P : RAssn M α β) : quad P (sem .skip) (sem .skip) P :=
  Generic.quad_skip P

/-- Sequencing rule. -/
theorem quad_seq {c₁ c₂ : Cmd M α} {d₁ d₂ : Cmd M β}
    (h₁ : quad P (sem c₁) (sem d₁) Q) (h₂ : quad Q (sem c₂) (sem d₂) S) :
    quad P (sem (.seq c₁ c₂)) (sem (.seq d₁ d₂)) S := Generic.quad_seq h₁ h₂

/-- Both sides branch together; this is where `oplus` is introduced. -/
theorem quad_choice {c₁ c₂ : Cmd M α} {d₁ d₂ : Cmd M β}
    (h₁ : quad P (sem c₁) (sem d₁) Q₁) (h₂ : quad P (sem c₂) (sem d₂) Q₂) :
    quad P (sem (.choice c₁ c₂)) (sem (.choice d₁ d₂)) (oplus Q₁ Q₂) :=
  Generic.quad_choice h₁ h₂

/-- One-sided conditional: only the left guard is decided. -/
theorem quad_ite_left_pos {g : α → Prop} {c₁ c₂ : Cmd M α} {d : Cmd M β}
    (hg : ∀ x y, P x y → SupportedIn g x) (hc : quad P (sem c₁) (sem d) Q) :
    quad P (sem (.ite g c₁ c₂)) (sem d) Q := by
  intro x y hxy
  change Q (bind x (sem (.ite g c₁ c₂))) (bind y (sem d))
  rw [bind_sem_ite_pos (hg x y hxy)]
  exact hc x y hxy

/-- One-sided conditional rule when the left guard fails on the support. -/
theorem quad_ite_left_neg {g : α → Prop} {c₁ c₂ : Cmd M α} {d : Cmd M β}
    (hg : ∀ x y, P x y → SupportedIn (fun a => ¬ g a) x) (hc : quad P (sem c₂) (sem d) Q) :
    quad P (sem (.ite g c₁ c₂)) (sem d) Q := by
  intro x y hxy
  change Q (bind x (sem (.ite g c₁ c₂))) (bind y (sem d))
  rw [bind_sem_ite_neg (hg x y hxy)]
  exact hc x y hxy

variable [IterationModel M]

/-- Evidence of a postcondition on finite unfoldings survives extra loop outcomes. -/
theorem quad_while_fuel {g : α → Prop} {h : β → Prop} {c : Cmd M α} {d : Cmd M β}
    (n m : ℕ) (trial : quad P (loopIter g (sem c) n) (loopIter h (sem d) m) (oplus Q rtop)) :
    quad P (sem (.while g c)) (sem (.while h d)) (oplus Q rtop) :=
  fun x y hp => oplus_top_mono (trial x y hp)
    (Suboutcome.bind_right x (loopIter_suboutcome g (sem c) n))
    (Suboutcome.bind_right y (loopIter_suboutcome h (sem d) m))

/-- Outcome-family while rule. `φ n` holds of the outcomes still looping after `n` rounds and `ψ n`
of those leaving at round `n`; the exits sum to `Q`. -/
theorem quad_while_fam {g : α → Prop} {h : β → Prop} {c : Cmd M α} {d : Cmd M β}
    {φ ψ : ℕ → RAssn M α β}
    (hφ : ∀ n x y, φ n x y → SupportedIn g x ∧ SupportedIn h y)
    (hψ : ∀ n x y, ψ n x y →
      SupportedIn (fun a => ¬ g a) x ∧ SupportedIn (fun b => ¬ h b) y)
    (hbody : ∀ n, quad (φ n) (sem c) (sem d) (oplus (φ (n + 1)) (ψ (n + 1))))
    (hconv : SumConverges ψ Q) :
    quad (oplus (φ 0) (ψ 0)) (sem (.while g c)) (sem (.while h d)) Q :=
  Generic.quad_while_fam g h (sem c) (sem d) hφ hψ hbody hconv

end Cmd

end RelOL.Generic
end

/-! ## Coupling judgments -/

section
universe u v

namespace RelOL.Generic

open Algebra

variable {K : Type v} [Semiring K] [SummationSemiring.{u} K]
variable {α β γ δ ε ζ : Type u}

/-- An exact coupling assertion, including its joint's support restriction. -/
def couple (R : α → β → Prop) : RAssn (Weighted.Weight K) α β := Weighted.Coupled R

/-- The statewise coupling judgment underlying semantic probabilistic RHL. -/
def prhl (R : α → β → Prop) (k : α → Weighted.Weight K γ) (l : β → Weighted.Weight K δ)
    (S : γ → δ → Prop) : Prop := ∀ a b, R a b → Weighted.Coupled S (k a) (l b)

theorem couple_mono {R S : α → β → Prop} (h : ∀ a b, R a b → S a b) :
    entail (couple (K := K) R) (couple S) := fun _ _ hc => hc.mono h

theorem couple_split (R : α → β → Prop) :
    entail (oplus (couple (K := K) R) (couple R)) (couple R) := by
  rintro _ _ ⟨μ₁, μ₂, ν₁, ν₂, rfl, rfl, h₁, h₂⟩
  exact Weighted.Coupled.add h₁ h₂

/-- Exact equivalence, not merely one sound direction of an embedding. -/
theorem prhl_iff_quad {R : α → β → Prop} {S : γ → δ → Prop}
    {k : α → Weighted.Weight K γ} {l : β → Weighted.Weight K δ} :
    prhl R k l S ↔ quad (couple R) k l (couple S) := by
  constructor
  · intro h μ ν hμν
    exact Weighted.Coupled.bind hμν k l h
  · intro h a b hab
    have hout := h (Weighted.pure a) (Weighted.pure b) (Weighted.Coupled.pure hab)
    simpa only [couple, OutcomeModel.bind, Weighted.outcomeModel, Weighted.pure_bind] using hout

/-- Pointwise couplings of the kernels give a quadruple between coupling assertions. -/
theorem quad_couple {R : α → β → Prop} {S : γ → δ → Prop}
    {k : α → Weighted.Weight K γ} {l : β → Weighted.Weight K δ}
    (h : ∀ a b, R a b → Weighted.Coupled S (k a) (l b)) :
    quad (couple R) k l (couple S) := prhl_iff_quad.mp h

end RelOL.Generic
end

/-! ## Derivations and soundness -/

section
universe u v w

namespace RelOL.Generic

open OutcomeModel

/-- The core calculus. State types are indices so that symmetry can exchange them.
Indexed splitting requires a way of combining outcomes that commutes with every
continuation. Existential witnesses can range over pairs of input outcomes. -/
inductive Derives {M : Type u → Type v} [OutcomeModel M] [∀ α, CompleteLattice (M α)] :
    {α β : Type u} → RAssn M α β → Cmd M α → Cmd M β → RAssn M α β → Prop where
  /-- Logical consequence from a family of proofs of the same command pair.
  For arbitrary inputs and outputs, use each proved implication whose premise
  holds. The side condition refers only to assertions. -/
  | adapt {α β : Type u} {ι : Type v} {A B : ι → RAssn M α β}
      {P Q : RAssn M α β} {c : Cmd M α} {d : Cmd M β}
      (proofs : ∀ i, Derives (A i) c d (B i))
      (logic : ∀ x y, P x y → ∀ x' y', (∀ i, A i x y → B i x' y') → Q x' y') :
      Derives P c d Q
  /-- Exchange the two programs and both assertions. -/
  | symm {α β : Type u} {P Q : RAssn M α β} {c : Cmd M α} {d : Cmd M β}
      (proof : Derives P c d Q) : Derives P.swap d c Q.swap
  /-- Compose through an intermediate assertion. -/
  | seq {α β : Type u} {P Q S : RAssn M α β} {c c' : Cmd M α} {d d' : Cmd M β}
      (first : Derives P c d Q) (second : Derives Q c' d' S) :
      Derives P (.seq c c') (.seq d d') S
  /-- Split an indexed family, including infinite families. -/
  | splitFam {α β ι : Type u} {P Q : ι → RAssn M α β} {c : Cmd M α} {d : Cmd M β}
      {L : (ι → M α) → M α} {R : (ι → M β) → M β}
      (left : ∀ (k : α → M α) f, bind (L f) k = L (fun i => bind (f i) k))
      (right : ∀ (l : β → M β) f, bind (R f) l = R (fun i => bind (f i) l))
      (proofs : ∀ i, Derives (P i) c d (Q i)) :
      Derives (oplusFam L R P) c d (oplusFam L R Q)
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
  /-- Select the left branch determined by a guard on the whole left support. -/
  | branch {α β : Type u} {P Q : RAssn M α β} {g : α → Prop}
      {c c' : Cmd M α} {d : Cmd M β} (take : Bool)
      (guard : ∀ x y, P x y → SupportedIn (if take then g else fun a => ¬ g a) x)
      (proof : Derives P (if take then c else c') d Q) : Derives P (.ite g c c') d Q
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
  | adapt _ logic ih => exact fun x y h => logic x y h _ _ (fun i => ih i x y)
  | symm _ ih => exact quad_swap ih
  | seq _ _ ih ih' => exact Cmd.quad_seq ih ih'
  | splitFam left right _ ih => exact quadSem_splitFam (left _) (right _) ih
  | pair _ _ ih ih' =>
    exact quad_exactly_iff.mpr ⟨(quad_exactly_iff.mp ih).1, (quad_exactly_iff.mp ih').2⟩
  | skip P => exact Cmd.quad_skip P
  | act step => exact step
  | choice _ _ ih ih' => exact Cmd.quad_choice ih ih'
  | branch take guard _ ih =>
    cases take
    · exact Cmd.quad_ite_left_neg guard ih
    · exact Cmd.quad_ite_left_pos guard ih
  | while_fam active exits _ conv ih => exact Cmd.quad_while_fam active exits ih conv
  | fuel n m _ ih =>
    apply Cmd.quad_while_fuel n m
    rwa [sem_truncate, sem_truncate] at ih

/-- Ordinary consequence uses one previously proved judgment. -/
theorem consequence (pre : entail P' P) (proof : Derives P c d Q) (post : entail Q Q') :
    Derives P' c d Q' :=
  adapt (ι := PUnit) (A := fun _ => P) (B := fun _ => Q) (fun _ => proof)
    (fun x y h a b use => post a b (use PUnit.unit (pre x y h)))

private def two {γ : Type*} (a b : γ) (i : ULift.{w} Bool) : γ :=
  if i.down then a else b

/-- Use both implications on the same input and output pair. -/
theorem conj (first : Derives P c d Q) (second : Derives P' c d Q') :
    Derives (fun x y => P x y ∧ P' x y) c d (fun x y => Q x y ∧ Q' x y) := by
  refine adapt (A := two P P') (B := two Q Q') ?_
    (fun _ _ h _ _ use => ⟨use ⟨true⟩ h.1, use ⟨false⟩ h.2⟩)
  rintro ⟨_ | _⟩
  · exact second
  · exact first

/-- Binary splitting is indexed splitting with exactly two summands. -/
theorem split (first : Derives P c d Q) (second : Derives P' c d Q') :
    Derives (oplus P P') c d (oplus Q Q') := by
  refine consequence ?_ (splitFam (P := two P P') (Q := two Q Q')
    (L := fun f => add (f ⟨true⟩) (f ⟨false⟩)) (R := fun f => add (f ⟨true⟩) (f ⟨false⟩))
    (fun k _ => add_bind _ _ k) (fun k _ => add_bind _ _ k) ?_) ?_
  · rintro _ _ ⟨x, x', y, y', rfl, rfl, h, h'⟩
    refine ⟨two x x', two y y', rfl, rfl, ?_⟩
    rintro ⟨_ | _⟩
    · exact h'
    · exact h
  · rintro ⟨_ | _⟩
    · exact second
    · exact first
  · rintro _ _ ⟨f, g, rfl, rfl, h⟩
    exact oplus_intro (h ⟨true⟩) (h ⟨false⟩)

/-- Change just the precondition. -/
theorem pre (imp : entail P' P) (proof : Derives P c d Q) : Derives P' c d Q :=
  consequence imp proof (entail_refl _)

/-- Change just the postcondition. -/
theorem post (proof : Derives P c d Q) (imp : entail Q Q') : Derives P c d Q' :=
  consequence (entail_refl _) proof imp

/-- Skip leaves one assertion entailment. -/
theorem skip_of_entail (imp : entail P Q) : Derives P .skip .skip Q := (skip P).post imp

/-- Prove two properties of the same outputs independently. -/
theorem both_post (left : Derives P c d Q) (right : Derives P c d Q') :
    Derives P c d (both Q Q') :=
  pre (fun _ _ hp => ⟨hp, hp⟩) (conj left right)

/-- It suffices to give a derivation for each pair of inputs satisfying `P`. -/
theorem of_exact (proofs : ∀ x y, P x y → Derives (exactly x y) c d Q) :
    Derives P c d Q := by
  let Input := {p : M α × M β // P p.1 p.2}
  exact adapt (ι := Input) (A := fun p => exactly p.val.1 p.val.2) (B := fun _ => Q)
    (fun p => proofs _ _ p.property)
    (fun x y hp _ _ use => use ⟨(x, y), hp⟩ (exactly_self x y))

/-- A primitive action pair determines the exact output from fixed inputs. -/
theorem act_exact (x : M α) (y : M β) (k : α → M α) (l : β → M β) :
    Derives (exactly x y) (.act k) (.act l) (exactly (bind x k) (bind y l)) :=
  act (quad_exactly_iff.mpr (exactly_self _ _))

/-- On known inputs a primitive pair needs only a proof about its two outputs. -/
theorem act_from_exact {x : M α} {y : M β} {k : α → M α} {l : β → M β}
    (step : Q (bind x k) (bind y l)) : Derives (exactly x y) (.act k) (.act l) Q :=
  (act_exact x y k l).post (exactly_entail_iff.mpr step)

/-- A left action against skip leaves the passive input intact. -/
theorem act_left {k : α → M α} (step : entail P (fun x y => Q (bind x k) y)) :
    Derives P (.act k) .skip Q :=
  of_exact fun x y hp => (pair (act_exact x x k k) (skip (exactly y y))).post
    (exactly_entail_iff.mpr (step x y hp))

/-- A commuting square for primitive actions preserves a reconstruction law. -/
theorem lifted_act {B B' : α → M β} {k : α → M α} {l : β → M β}
    (step : ∀ a, bind (B a) l = bind (k a) B') :
    Derives (lifted B) (.act k) (.act l) (lifted B') :=
  act (quad_lifted step)

/-- Take the true branch on the left. -/
theorem ite_left_pos {g : α → Prop} (guard : ∀ x y, P x y → SupportedIn g x)
    (branch : Derives P c d Q) : Derives P (.ite g c c') d Q :=
  Derives.branch true guard branch

/-- Take the false branch on the left. -/
theorem ite_left_neg {g : α → Prop} (guard : ∀ x y, P x y → SupportedIn (fun a => ¬ g a) x)
    (branch : Derives P c' d Q) : Derives P (.ite g c c') d Q :=
  Derives.branch false guard branch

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

/-- An invariant splits into running and exiting outcomes. Only the running
part needs a body proof. The exit assertion must combine across all rounds. -/
theorem while_split {g : α → Prop} {h : β → Prop} {I A E : RAssn M α β}
    (partition : entail I (oplus A E))
    (active : entail A (onSupport g h))
    (exits : entail E (onSupport (fun a => ¬ g a) (fun b => ¬ h b)))
    (body : Derives A c d I) (conv : SumConverges (fun _ => E) Q) :
    Derives I (.while g c) (.while h d) Q :=
  pre partition (while_fam (φ := fun _ => A) (ψ := fun _ => E)
    (fun _ => active) (fun _ => exits) (fun _ => body.post partition) conv)

/-- Invariant rule for a sum-closed exit assertion. The closure instance
discharges the last premise of `while_split`. -/
theorem while_closed {g : α → Prop} {h : β → Prop} {I A E : RAssn M α β} [SumClosed E]
    (partition : entail I (oplus A E))
    (active : entail A (onSupport g h))
    (exits : entail E (onSupport (fun a => ¬ g a) (fun b => ¬ h b)))
    (body : Derives A c d I) : Derives I (.while g c) (.while h d) E :=
  while_split partition active exits body SumClosed.converges

/-- A loop with known active and exit layers returns the sums of the exits.
Each premise about the programs concerns just the bodies. -/
theorem while_exact {g : α → Prop} {h : β → Prop}
    (m e : ℕ → M α) (m' e' : ℕ → M β)
    (active : ∀ n, SupportedIn g (m n) ∧ SupportedIn h (m' n))
    (exits : ∀ n, SupportedIn (fun a => ¬ g a) (e n) ∧ SupportedIn (fun b => ¬ h b) (e' n))
    (body : ∀ n, Derives (exactly (m n) (m' n)) c d
      (exactly (add (m (n + 1)) (e (n + 1))) (add (m' (n + 1)) (e' (n + 1))))) :
    Derives (exactly (add (m 0) (e 0)) (add (m' 0) (e' 0))) (.while g c) (.while h d)
      (exactly (osum e) (osum e')) := by
  rw [← oplus_exactly]
  refine while_fam (φ := fun n => exactly (m n) (m' n)) (ψ := fun n => exactly (e n) (e' n))
    ?_ ?_ ?_ (SumConverges.exactly e e')
  · rintro n _ _ ⟨rfl, rfl⟩
    exact active n
  · rintro n _ _ ⟨rfl, rfl⟩
    exact exits n
  · intro n
    rw [oplus_exactly]
    exact body n

section Weighted

open Algebra

variable {K : Type v} [Semiring K] [SummationSemiring.{u} K] [CompleteLattice K]

/-- Statewise couplings suffice for a derivation between primitive actions. -/
theorem couple_act {R S : α → β → Prop}
    {k : α → Weighted.Weight K α} {l : β → Weighted.Weight K β}
    (step : ∀ a b, R a b → Weighted.Coupled S (k a) (l b)) :
    Derives (couple R) (.act k) (.act l) (couple S) :=
  act (quad_couple step)

/-- Reduce deterministic updates to a relation on the updated states. -/
theorem couple_assign {R S : α → β → Prop} {f : α → α} {g : β → β}
    (step : ∀ a b, R a b → S (f a) (g b)) :
    Derives (couple (K := K) R) (.assign f) (.assign g) (couple S) :=
  couple_act fun a b h => Weighted.Coupled.pure (step a b h)

end Weighted

end Derives

end RelOL.Generic
end

/-! ## Single-program executions -/

section
universe u v

namespace RelOL.Generic

open OutcomeModel

variable {M : Type u → Type v} [OutcomeModel M] [∀ α, CompleteLattice (M α)]
  {α β : Type u} {c d : Cmd M α} {k l : α → M α}

/-- Every exact input is taken to its image under the supplied kernel. -/
def Executes (c : Cmd M α) (k : α → M α) : Prop :=
  ∀ x, Derives (exactly x x) c c (exactly (bind x k) (bind x k))

namespace Executes

/-- Derivations at individual states determine a certificate on every input.
Indexed splitting combines the rows by binding the original input to them. -/
theorem of_pure (rows : ∀ a, Derives (exactly (OutcomeModel.pure a) (OutcomeModel.pure a)) c c
    (exactly (k a) (k a))) : Executes c k := by
  intro x
  refine Derives.consequence (exactly_entail_iff.mpr ?_)
    (Derives.splitFam (L := bind x) (R := bind x)
      (fun l f => OutcomeModel.bind_assoc x f l) (fun l f => OutcomeModel.bind_assoc x f l) rows) ?_
  · have id := (OutcomeModel.bind_pure x).symm
    exact ⟨OutcomeModel.pure, OutcomeModel.pure, id, id, fun _ => exactly_self _ _⟩
  · rintro _ _ ⟨f, g, rfl, rfl, h⟩
    exact ⟨congrArg (bind x) (funext fun a => (h a).1),
      congrArg (bind x) (funext fun a => (h a).2)⟩

/-- Skipping returns the input unchanged. -/
theorem skip : Executes (.skip : Cmd M α) OutcomeModel.pure := by
  intro x
  rw [OutcomeModel.bind_pure]
  exact .skip _

/-- A primitive command supplies its own kernel. -/
theorem act : Executes (.act k) k := fun x => .act_exact x x k k

/-- Compose kernels in program order. -/
theorem seq (first : Executes c k) (second : Executes d l) :
    Executes (.seq c d) (fun a => bind (k a) l) := by
  intro x
  rw [← OutcomeModel.bind_assoc]
  exact .seq (first x) (second _)

/-- Choice adds both outcomes, with no normalization. -/
theorem choice (left : Executes c k) (right : Executes d l) :
    Executes (.choice c d) (fun a => add (k a) (l a)) := by
  intro x
  rw [bind_add, ← oplus_exactly]
  exact .choice (left x) (right x)

/-- Branch on each input state separately and recombine the two outputs. -/
theorem ite {g : α → Prop} [DecidablePred g] (yes : Executes c k) (no : Executes d l) :
    Executes (.ite g c d) (fun a => if g a then k a else l a) := by
  apply of_pure
  intro a
  by_cases ha : g a
  · rw [ite_eq_left ha]
    refine .ite_pos ?_ (by simpa only [OutcomeModel.pure_bind] using yes (OutcomeModel.pure a))
    rintro _ _ ⟨rfl, rfl⟩
    simp [SupportedIn, filter, ha]
  · rw [ite_eq_right ha]
    refine .ite_neg ?_ (by simpa only [OutcomeModel.pure_bind] using no (OutcomeModel.pure a))
    rintro _ _ ⟨rfl, rfl⟩
    simp [SupportedIn, filter, ha]

/-- Reduce a paired judgment to one implication on the computed outcomes. -/
theorem derive {P Q : RAssn M α β} {e : Cmd M β} {j : β → M β}
    (left : Executes c k) (right : Executes e j)
    (check : ∀ x y, P x y → Q (bind x k) (bind y j)) : Derives P c e Q :=
  .of_exact fun x y hp => (Derives.pair (left x) (right y)).post
    (exactly_entail_iff.mpr (check x y hp))

open Algebra in
/-- For coupling assertions it suffices to check related pairs of states. -/
theorem coupling {K : Type v} [Semiring K] [SummationSemiring.{u} K] [CompleteLattice K]
    {a : Cmd (Weighted.Weight K) α} {b : Cmd (Weighted.Weight K) β}
    {f : α → Weighted.Weight K α} {h : β → Weighted.Weight K β}
    {R S : α → β → Prop} (left : Executes a f) (right : Executes b h)
    (check : ∀ x y, R x y → Weighted.Coupled S (f x) (h y)) :
    Derives (couple R) a b (couple S) :=
  derive left right (quad_couple check)

end Executes

end RelOL.Generic
end
