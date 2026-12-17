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

/-- Read a command proof at two concrete starting states. -/
theorem sound_at [IterationModel M] (proof : Derives P c d Q) {a : α} {b : β}
    (start : P (pure a) (pure b)) : Q (sem c a) (sem d b) := by
  simpa only [OutcomeModel.pure_bind] using proof.sound _ _ start

/-! ## Structural rules

`adapt` uses implications on the same pair of outcomes. `splitFam` is the
separate principle that transports an additive decomposition. -/

/-- Ordinary consequence uses one previously proved judgment. -/
theorem consequence (pre : entail P' P) (proof : Derives P c d Q) (post : entail Q Q') :
    Derives P' c d Q' :=
  adapt (ι := PUnit) (A := fun _ => P) (B := fun _ => Q) (fun _ => proof)
    (fun x y h a b use => post a b (use PUnit.unit (pre x y h)))

/-- With no premises, a logical implication between arbitrary inputs and outputs suffices. -/
private theorem vacuous (h : ∀ x y, P x y → ∀ a b, Q a b) : Derives P c d Q :=
  adapt (ι := PEmpty) (A := fun _ => P) (B := fun _ => Q) (fun i => nomatch i)
    (fun x y hp a b _ => h x y hp a b)

/-- A true postcondition holds for every pair of commands. -/
theorem top (P : RAssn M α β) (c : Cmd M α) (d : Cmd M β) : Derives P c d rtop :=
  vacuous fun _ _ _ _ _ => trivial

/-- An impossible precondition suffices for every conclusion. -/
theorem bot (c : Cmd M α) (d : Cmd M β) (Q : RAssn M α β) : Derives rbot c d Q :=
  vacuous fun _ _ h => h.elim

/-- Hide the witness used to select a proof. -/
theorem ex {ι : Type v} {P Q : ι → RAssn M α β}
    (proofs : ∀ i, Derives (P i) c d (Q i)) :
    Derives (fun x y => ∃ i, P i x y) c d (fun x y => ∃ i, Q i x y) :=
  adapt proofs fun _ _ ⟨i, hi⟩ _ _ use => ⟨i, use i hi⟩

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

/-! ## Actions and exact inputs -/

omit [∀ α, CompleteLattice (M α)] in
/-- A guard established by each reachable continuation holds after sequencing. -/
private theorem supported_bind {A B : α → Prop} {x : M α} {k : α → M α}
    (hx : SupportedIn A x) (step : ∀ a, A a → SupportedIn B (k a)) :
    SupportedIn B (bind x k) := by
  unfold SupportedIn filter
  rw [OutcomeModel.bind_assoc]
  exact bind_congr_of_supportedIn hx step

/-- Support reasoning for primitive actions reduces to the individual states
allowed by the two input guards. -/
theorem act_support {A A' : α → Prop} {B B' : β → Prop} {k : α → M α} {l : β → M β}
    (left : ∀ a, A a → SupportedIn A' (k a))
    (right : ∀ b, B b → SupportedIn B' (l b)) :
    Derives (onSupport A B) (.act k) (.act l) (onSupport A' B') :=
  act fun _ _ hp => ⟨supported_bind hp.1 left, supported_bind hp.2 right⟩

/-- Work backward through a pair of final actions. -/
theorem seq_act {k : α → M α} {l : β → M β}
    (first : Derives P c d (fun x y => Q (bind x k) (bind y l))) :
    Derives P (.seq c (.act k)) (.seq d (.act l)) Q :=
  seq first (act fun _ _ h => h)

/-- It suffices to give a derivation for each pair of inputs satisfying `P`. -/
theorem of_exact (proofs : ∀ x y, P x y → Derives (exactly x y) c d Q) :
    Derives P c d Q := by
  let Input := {p : M α × M β // P p.1 p.2}
  exact adapt (ι := Input) (A := fun p => exactly p.val.1 p.val.2) (B := fun _ => Q)
    (fun p => proofs _ _ p.property)
    (fun x y hp _ _ use => use ⟨(x, y), hp⟩ (exactly_self x y))

/-- Use one derivation per possible shared witness, keeping a common conclusion. -/
theorem cases_existsA {ι : Sort*} {A : ι → RAssn M α β}
    (proofs : ∀ i, Derives (A i) c d Q) : Derives (existsA A) c d Q := by
  refine of_exact fun x y h => ?_
  obtain ⟨i, hi⟩ := h
  exact pre (exactly_entail_iff.mpr hi) (proofs i)

/-- Reason by cases on input alternatives. -/
theorem cases_disj (left : Derives P c d Q) (right : Derives P' c d Q) :
    Derives (disj P P') c d Q := by
  refine of_exact fun x y h => ?_
  rcases h with hp | hp
  · exact pre (exactly_entail_iff.mpr hp) left
  · exact pre (exactly_entail_iff.mpr hp) right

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

/-- A right action against skip keeps the left input intact. -/
theorem act_right {l : β → M β} (step : entail P (fun x y => Q x (bind y l))) :
    Derives P .skip (.act l) Q :=
  (act_left (P := P.swap) (Q := Q.swap) (fun y x => step x y)).symm

/-- A commuting square for primitive actions preserves a reconstruction law. -/
theorem lifted_act {B B' : α → M β} {k : α → M α} {l : β → M β}
    (step : ∀ a, bind (B a) l = bind (k a) B') :
    Derives (lifted B) (.act k) (.act l) (lifted B') :=
  act (quad_lifted step)

/-! ## Choice and conditionals -/

/-- Add the active outputs once each and keep exactly one copy of the passive outcome. -/
theorem choice_left_exact {x u v : M α} (y : M β)
    (first : Derives (exactly x x) c c (exactly u u))
    (second : Derives (exactly x x) c' c' (exactly v v)) :
    Derives (exactly x y) (.choice c c') .skip (exactly (add u v) y) := by
  have both := first.choice second
  rw [oplus_exactly] at both
  exact pair both (skip _)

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

/-! ## Loops -/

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

omit [∀ α, CompleteLattice (M α)] in
private theorem supported_filter {A : α → Prop} {x : M α} (hx : SupportedIn A x)
    (g : α → Prop) : SupportedIn (fun a => A a ∧ g a) (filter g x) := by
  classical
  apply supported_bind hx
  intro a ha
  by_cases hg : g a <;> simp [SupportedIn, filter, ha, hg]

/-- Independent support invariants need no agreement of the two loop guards.
Filtering splits each side into active and exiting pieces. Sum closure keeps
the invariant and the negated guards on every terminating outcome. -/
theorem while_support [IterationModel M] {A g : α → Prop} {B h : β → Prop}
    (body : Derives (onSupport (fun a => A a ∧ g a) (fun b => B b ∧ h b))
      c d (onSupport A B)) :
    Derives (onSupport A B) (.while g c) (.while h d)
      (onSupport (fun a => A a ∧ ¬ g a) (fun b => B b ∧ ¬ h b)) := by
  refine while_closed ?_ (onSupport_mono (fun _ x => x.2) (fun _ y => y.2))
    (onSupport_mono (fun _ x => x.2) (fun _ y => y.2)) body
  intro x y hin
  exact ⟨_, _, _, _, (filter_partition g x).symm, (filter_partition h y).symm,
    ⟨supported_filter hin.1 g, supported_filter hin.2 h⟩,
    ⟨supported_filter hin.1 _, supported_filter hin.2 _⟩⟩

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

/-! ## Weighted outcomes -/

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

/-- Reduce deterministic updates to a relation on the updated states. -/
theorem couple_assign {R S : α → β → Prop} {f : α → α} {g : β → β}
    (step : ∀ a b, R a b → S (f a) (g b)) :
    Derives (couple (K := K) R) (.assign f) (.assign g) (couple S) :=
  couple_act fun a b h => Weighted.Coupled.pure (step a b h)

/-- Infer the intermediate relation for two final assignments by substitution. -/
theorem seq_couple_assign {P : RAssn (Weighted.Weight K) α β} {S : α → β → Prop}
    {c : Cmd (Weighted.Weight K) α} {d : Cmd (Weighted.Weight K) β}
    {f : α → α} {g : β → β}
    (first : Derives P c d (couple fun a b => S (f a) (g b))) :
    Derives P (.seq c (.assign f)) (.seq d (.assign g)) (couple S) :=
  seq first (couple_assign fun _ _ h => h)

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
