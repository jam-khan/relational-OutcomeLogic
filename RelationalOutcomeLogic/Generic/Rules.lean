import RelationalOutcomeLogic.Generic.Assertions

/-!
# Judgments and structural rules

`quadSem F G P Q` relates two outcome transformers, and `quad P k l Q` is its
instance for the Kleisli extensions of two kernels. The structural rules hold in
every outcome model; `finiteCases` splits a judgment into finitely many pieces.
-/

universe u v

/-! ## Shared relational judgments over outcome transformers and state kernels -/

namespace RelOL.Generic

variable {M : Type u → Type v} [OutcomeModel M]
variable {α β γ δ : Type u}
open OutcomeModel

/-- Quadruple over outcome transformers: `F` and `G` map pairs satisfying `P` to pairs satisfying
`Q`. -/
def quadSem (F : M α → M γ) (G : M β → M δ)
    (P : RAssn M α β) (Q : RAssn M γ δ) : Prop :=
  ∀ x y, P x y → Q (F x) (G y)

/-- A judgment over state kernels, lifted by the model's sequencing operation. -/
def quad (P : RAssn M α β) (k : α → M γ) (l : β → M δ)
    (Q : RAssn M γ δ) : Prop := quadSem (fun x => bind x k) (fun y => bind y l) P Q

end RelOL.Generic

/-!
## Structural rules over any additive outcome model

These proofs are shared by the set, probability, and semiring instances. The
splitting rule depends only on additive sequencing; it does not assume that a
state-level relation is closed under merging or that outcomes are idempotent.
-/

namespace RelOL.Generic

variable {M : Type u → Type v} [OutcomeModel M]
variable {α β γ δ ε ζ : Type u}
open OutcomeModel

omit [OutcomeModel M] in
/-- From an exact precondition, a quadruple is evaluation. -/
@[simp] theorem quadSem_exactly_iff (F : M α → M γ) (G : M β → M δ)
    (x : M α) (y : M β) (Q : RAssn M γ δ) :
    quadSem F G (exactly x y) Q ↔ Q (F x) (G y) := by
  constructor
  · intro h
    exact h x y ⟨rfl, rfl⟩
  · rintro h _ _ ⟨rfl, rfl⟩
    exact h

/-- An exact pair of input outcomes reduces verification to their two binds. -/
theorem quad_exactly_iff {x : M α} {y : M β} {k : α → M γ} {l : β → M δ}
    {Q : RAssn M γ δ} :
    quad (exactly x y) k l Q ↔ Q (bind x k) (bind y l) :=
  quadSem_exactly_iff _ _ _ _ _

/-- A pair of fixed starting states only requires checking the two kernel results. -/
theorem quad_pure_iff {a : α} {b : β} {k : α → M γ} {l : β → M δ}
    {Q : RAssn M γ δ} :
    quad (exactly (OutcomeModel.pure a) (OutcomeModel.pure b)) k l Q ↔ Q (k a) (l b) := by
  rw [quad_exactly_iff, OutcomeModel.pure_bind, OutcomeModel.pure_bind]

/-- A shared starting state with an input condition, such as a fuel bound. -/
def guardedInput (ok : Prop) (s : α) : RAssn M α α :=
  fun μ ν => ok ∧ exactly (OutcomeModel.pure s) (OutcomeModel.pure s) μ ν

/-- Expose the input condition and evaluate both kernels at the shared state. -/
theorem quad_guardedInput_iff {ok : Prop} {s : α} {k : α → M γ} {l : α → M δ}
    {Q : RAssn M γ δ} :
    quad (guardedInput ok s) k l Q ↔ (ok → Q (k s) (l s)) := by
  constructor
  · exact fun h hok => quad_pure_iff.mp (fun μ ν heq => h μ ν ⟨hok, heq⟩)
  · exact fun h μ ν ⟨hok, heq⟩ => quad_pure_iff.mpr (h hok) μ ν heq

omit [OutcomeModel M] in
/-- Consequence rule. -/
theorem quadSem_consequence {F : M α → M γ} {G : M β → M δ}
    {P P' : RAssn M α β} {Q Q' : RAssn M γ δ}
    (hP : entail P' P) (h : quadSem F G P Q) (hQ : entail Q Q') :
    quadSem F G P' Q' := fun x y hx => hQ _ _ (h x y (hP x y hx))

omit [OutcomeModel M] in
/-- Sequencing rule. -/
theorem quadSem_seq {F : M α → M γ} {G : M β → M δ}
    {H : M γ → M ε} {I : M δ → M ζ}
    {P : RAssn M α β} {Q : RAssn M γ δ} {S : RAssn M ε ζ}
    (h : quadSem F G P Q) (h' : quadSem H I Q S) :
    quadSem (H ∘ F) (I ∘ G) P S := fun x y hx => h' _ _ (h x y hx)

omit [OutcomeModel M] in
/-- Symmetry rule. -/
theorem quadSem_swap {F : M α → M γ} {G : M β → M δ}
    {P : RAssn M α β} {Q : RAssn M γ δ} (h : quadSem F G P Q) :
    quadSem G F P.swap Q.swap := fun y x hxy => h x y hxy

omit [OutcomeModel M] in
/-- True rule. -/
theorem quadSem_rtop (F : M α → M γ) (G : M β → M δ) (P : RAssn M α β) :
    quadSem F G P rtop := fun _ _ _ => trivial

omit [OutcomeModel M] in
/-- False rule. -/
theorem quadSem_rbot (F : M α → M γ) (G : M β → M δ) (Q : RAssn M γ δ) :
    quadSem F G rbot Q := fun _ _ h => h.elim

omit [OutcomeModel M] in
/-- Conjunction rule. -/
theorem quadSem_conj {F : M α → M γ} {G : M β → M δ}
    {P P' : RAssn M α β} {Q Q' : RAssn M γ δ} (h : quadSem F G P Q) (h' : quadSem F G P' Q') :
    quadSem F G (fun x y => P x y ∧ P' x y) (fun x y => Q x y ∧ Q' x y) :=
  fun x y hxy => ⟨h x y hxy.1, h' x y hxy.2⟩

omit [OutcomeModel M] in
/-- Disjunction rule. -/
theorem quadSem_disj {F : M α → M γ} {G : M β → M δ}
    {P P' : RAssn M α β} {Q Q' : RAssn M γ δ} (h : quadSem F G P Q) (h' : quadSem F G P' Q') :
    quadSem F G (disj P P') (disj Q Q') :=
  fun x y hxy => hxy.imp (h x y) (h' x y)

omit [OutcomeModel M] in
/-- Existential rule. -/
theorem quadSem_exists {ι : Sort*} {F : M α → M γ} {G : M β → M δ}
    {P : ι → RAssn M α β} {Q : ι → RAssn M γ δ} (h : ∀ i, quadSem F G (P i) (Q i)) :
    quadSem F G (fun x y => ∃ i, P i x y) (fun x y => ∃ i, Q i x y) :=
  fun x y ⟨i, hi⟩ => ⟨i, h i x y hi⟩

/-- Split rule for additive transformers. -/
theorem quadSem_split {F : M α → M γ} {G : M β → M δ}
    (hF : ∀ x y, F (add x y) = add (F x) (F y))
    (hG : ∀ x y, G (add x y) = add (G x) (G y))
    {P P' : RAssn M α β} {Q Q' : RAssn M γ δ}
    (h : quadSem F G P Q) (h' : quadSem F G P' Q') :
    quadSem F G (oplus P P') (oplus Q Q') := by
  rintro _ _ ⟨x₁, x₂, y₁, y₂, rfl, rfl, h₁, h₂⟩
  rw [hF, hG]
  exact oplus_intro (h _ _ h₁) (h' _ _ h₂)

omit [OutcomeModel M] in
/-- Indexed splitting transports a family of proofs through transformers
that preserve the chosen ways of combining pieces. -/
theorem quadSem_splitFam {ι : Type*} {F : M α → M γ} {G : M β → M δ}
    {a : (ι → M α) → M α} {b : (ι → M β) → M β}
    {a' : (ι → M γ) → M γ} {b' : (ι → M δ) → M δ}
    {P : ι → RAssn M α β} {Q : ι → RAssn M γ δ}
    (hF : ∀ f, F (a f) = a' (fun i => F (f i)))
    (hG : ∀ g, G (b g) = b' (fun i => G (g i)))
    (h : ∀ i, quadSem F G (P i) (Q i)) :
    quadSem F G (oplusFam a b P) (oplusFam a' b' Q) := by
  rintro _ _ ⟨f, g, rfl, rfl, hfg⟩
  rw [hF, hG]
  exact ⟨_, _, rfl, rfl, fun i => h i _ _ (hfg i)⟩

/-- Consequence rule. -/
theorem quad_consequence {k : α → M γ} {l : β → M δ}
    {P P' : RAssn M α β} {Q Q' : RAssn M γ δ}
    (hP : entail P' P) (h : quad P k l Q) (hQ : entail Q Q') :
    quad P' k l Q' := quadSem_consequence hP h hQ

/-- Skip rule. -/
theorem quad_skip (P : RAssn M α β) : quad P pure pure P := by
  intro x y h
  simpa using h

/-- Sequencing rule. -/
theorem quad_seq {k : α → M γ} {l : β → M δ}
    {k' : γ → M ε} {l' : δ → M ζ}
    {P : RAssn M α β} {Q : RAssn M γ δ} {S : RAssn M ε ζ}
    (h : quad P k l Q) (h' : quad Q k' l' S) :
    quad P (fun a => bind (k a) k') (fun b => bind (l b) l') S := by
  intro x y hx
  simpa only [OutcomeModel.bind_assoc] using h' _ _ (h x y hx)

/-- Symmetry rule. -/
theorem quad_swap {k : α → M γ} {l : β → M δ}
    {P : RAssn M α β} {Q : RAssn M γ δ} (h : quad P k l Q) :
    quad P.swap l k Q.swap := quadSem_swap h

/-- Split rule: quadruples combine over `⊕`. -/
theorem quad_split {k : α → M γ} {l : β → M δ}
    {P P' : RAssn M α β} {Q Q' : RAssn M γ δ}
    (h : quad P k l Q) (h' : quad P' k l Q') :
    quad (oplus P P') k l (oplus Q Q') :=
  quadSem_split (fun x y => add_bind x y k) (fun x y => add_bind x y l) h h'

/-- True rule. -/
theorem quad_rtop (P : RAssn M α β) (k : α → M γ) (l : β → M δ) : quad P k l rtop :=
  fun _ _ _ => trivial

/-- Left divergence is preserved by every pair of kernels. -/
theorem quad_empty_left (k : α → M γ) (l : β → M δ) :
    quad (fun x _ => x = empty) k l (fun x _ => x = empty) := by
  rintro _ _ rfl
  exact empty_bind k

/-- Empty outcomes stay empty. -/
theorem quad_empty (k : α → M γ) (l : β → M δ) : quad emp k l emp := by
  rintro _ _ ⟨rfl, rfl⟩
  simp [emp]

/-- Aborting on both sides gives empty outcomes. -/
theorem quad_abort (P : RAssn M α β) :
    quad P (fun _ => (empty : M γ)) (fun _ => (empty : M δ)) emp := by
  intro x y _
  simp [emp]

/-- Prove two properties of the same run using the respective input assumptions. -/
theorem quad_both {k : α → M γ} {l : β → M δ}
    {P P' : RAssn M α β} {Q Q' : RAssn M γ δ}
    (h : quad P k l Q) (h' : quad P' k l Q') :
    quad (both P P') k l (both Q Q') :=
  quadSem_conj h h'

/-- Combining kernels adds output pieces without duplicating the input assertion. -/
theorem quad_choice {k k' : α → M γ} {l l' : β → M δ}
    {P : RAssn M α β} {Q Q' : RAssn M γ δ}
    (h : quad P k l Q) (h' : quad P k' l' Q') :
    quad P (fun a => add (k a) (k' a)) (fun b => add (l b) (l' b)) (oplus Q Q') := by
  intro x y hx
  dsimp
  rw [bind_add, bind_add]
  exact oplus_intro (h _ _ hx) (h' _ _ hx)

/-- Disjunction rule on preconditions. -/
theorem quad_disj {k : α → M γ} {l : β → M δ}
    {P P' : RAssn M α β} {Q : RAssn M γ δ}
    (h : quad P k l Q) (h' : quad P' k l Q) :
    quad (disj P P') k l Q := by
  rintro x y (hx | hx)
  · exact h x y hx
  · exact h' x y hx

end RelOL.Generic

/-!
## Finite additive outcome cases

`finiteCases P n` keeps each of the first `n` outcome pieces, including empty
ones. It is an iterated `oplus`, not a disjunction. Additive transformers carry
every case through at once.
-/

namespace RelOL.Generic

variable {M : Type u → Type v} [OutcomeModel M]
variable {α β γ δ : Type u}
open OutcomeModel

/-- A finite additive decomposition with individually specified pieces. -/
def finiteCases (P : ℕ → RAssn M α β) : ℕ → RAssn M α β
  | 0 => emp
  | n + 1 => oplus (finiteCases P n) (P n)

theorem finiteCases_intro (P : ℕ → RAssn M α β) (n : ℕ) (x : ℕ → M α) (y : ℕ → M β)
    (h : ∀ i < n, P i (x i) (y i)) : finiteCases P n (psum x n) (psum y n) := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih => exact oplus_intro (ih fun i hi => h i (by omega)) (h n (by omega))

theorem finiteCases_mono {P Q : ℕ → RAssn M α β} (n : ℕ)
    (h : ∀ i < n, entail (P i) (Q i)) : entail (finiteCases P n) (finiteCases Q n) := by
  induction n with
  | zero => exact entail_refl _
  | succ n ih => exact oplus_mono (ih fun i hi => h i (by omega)) (h n (by omega))

/-- Additive transformers carry every case. Cases may overlap. -/
theorem quadSem_finiteCases (F : M α → M γ) (G : M β → M δ)
    (hF0 : F empty = empty) (hG0 : G empty = empty)
    (hF : ∀ x y, F (add x y) = add (F x) (F y)) (hG : ∀ x y, G (add x y) = add (G x) (G y))
    (P : ℕ → RAssn M α β) (Q : ℕ → RAssn M γ δ) (n : ℕ)
    (h : ∀ i < n, quadSem F G (P i) (Q i)) :
    quadSem F G (finiteCases P n) (finiteCases Q n) := by
  induction n with
  | zero =>
    rintro _ _ ⟨rfl, rfl⟩
    exact ⟨hF0, hG0⟩
  | succ n ih =>
    rintro _ _ ⟨x₁, x₂, y₁, y₂, rfl, rfl, h₁, h₂⟩
    rw [hF, hG]
    exact oplus_intro (ih (fun i hi => h i (by omega)) _ _ h₁) (h n (by omega) _ _ h₂)

/-- Finite case rule: one quadruple per case. -/
theorem quad_finiteCases (k : α → M γ) (l : β → M δ)
    (P : ℕ → RAssn M α β) (Q : ℕ → RAssn M γ δ) (n : ℕ)
    (h : ∀ i < n, quad (P i) k l (Q i)) : quad (finiteCases P n) k l (finiteCases Q n) :=
  quadSem_finiteCases _ _ (empty_bind k) (empty_bind l) (fun x y => add_bind x y k)
    (fun x y => add_bind x y l) P Q n h

end RelOL.Generic
