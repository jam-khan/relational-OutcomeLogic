import Kuno.Core.Weights

/-! # Relational assertions on kernels -/

/-! ## Assertions -/

section
universe u v

namespace RelOL.Generic

variable {M : Type u → Type v} [OutcomeModel M]
variable {α β : Type u}
open OutcomeModel

/-- Predicates on a pair of outcomes. -/
abbrev RAssn (M : Type u → Type v) (α β : Type u) := M α → M β → Prop

/-- Pointwise entailment. -/
def entail (P Q : RAssn M α β) : Prop := ∀ x y, P x y → Q x y

/-- The true assertion. -/
def rtop : RAssn M α β := fun _ _ => True

/-- The outcomes are exactly `x₀` and `y₀`. -/
def exactly (x₀ : M α) (y₀ : M β) : RAssn M α β := fun x y => x = x₀ ∧ y = y₀

/-- Both predicates hold of the same pair of outcomes. -/
def both (P Q : RAssn M α β) : RAssn M α β := fun x y => P x y ∧ Q x y

/-- Every state on each side satisfies its respective guard, including vacuously on empty input. -/
def onSupport (g : α → Prop) (h : β → Prop) : RAssn M α β :=
  fun x y => SupportedIn g x ∧ SupportedIn h y

/-- Split outcomes additively, allowing overlapping pieces. -/
def oplus (P Q : RAssn M α β) : RAssn M α β :=
  fun x y => ∃ x₁ x₂ y₁ y₂,
    x = add x₁ x₂ ∧ y = add y₁ y₂ ∧ P x₁ y₁ ∧ Q x₂ y₂

/-- Indexed splitting with a chosen way to combine the pieces on each side.
Weighted outcomes use pointwise sums. -/
def oplusFam {ι : Type*} (left : (ι → M α) → M α) (right : (ι → M β) → M β)
    (P : ι → RAssn M α β) : RAssn M α β :=
  fun x y => ∃ f g, x = left f ∧ y = right g ∧ ∀ i, P i (f i) (g i)

/-- Exchange the two sides. -/
def RAssn.swap (P : RAssn M α β) : RAssn M β α := fun y x => P x y

omit [OutcomeModel M] in
theorem entail_refl (P : RAssn M α β) : entail P P := fun _ _ h => h

omit [OutcomeModel M] in
@[simp] theorem exactly_self (x : M α) (y : M β) : exactly x y x y := ⟨rfl, rfl⟩

section Entailment

variable {P Q S : RAssn M α β}

omit [OutcomeModel M] in
/-- An exact premise reduces entailment to a single pair. -/
theorem exactly_entail_iff {x : M α} {y : M β} : entail (exactly x y) Q ↔ Q x y := by
  refine ⟨fun h => h x y (exactly_self x y), ?_⟩
  rintro h _ _ ⟨rfl, rfl⟩
  exact h

end Entailment

theorem oplus_intro {P Q : RAssn M α β} {x₁ x₂ : M α} {y₁ y₂ : M β}
    (hP : P x₁ y₁) (hQ : Q x₂ y₂) : oplus P Q (add x₁ x₂) (add y₁ y₂) :=
  ⟨x₁, x₂, y₁, y₂, rfl, rfl, hP, hQ⟩

theorem oplus_exactly (x₁ x₂ : M α) (y₁ y₂ : M β) :
    oplus (exactly x₁ y₁) (exactly x₂ y₂) = exactly (add x₁ x₂) (add y₁ y₂) := by
  funext x y
  apply propext
  constructor
  · rintro ⟨_, _, _, _, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact oplus_intro (exactly_self _ _) (exactly_self _ _)

/-- An under-approximate certificate survives adding further outcomes. -/
theorem oplus_top_mono {P : RAssn M α β} {x x' : M α} {y y' : M β}
    (h : oplus P rtop x y) (hx : Suboutcome x x') (hy : Suboutcome y y') :
    oplus P rtop x' y' := by
  obtain ⟨x₁, x₂, y₁, y₂, rfl, rfl, hP, _⟩ := h
  obtain ⟨x₃, rfl⟩ := hx
  obtain ⟨y₃, rfl⟩ := hy
  exact ⟨x₁, add x₂ x₃, y₁, add y₂ y₃, add_assoc _ _ _, add_assoc _ _ _, hP, trivial⟩

end RelOL.Generic
end

/-! ## Composition of kernels -/

section
universe u v

namespace RelOL.Generic

variable {M : Type u → Type v} [OutcomeModel M]
variable {α β γ δ ε ζ : Type u}
open OutcomeModel

/-- The transformers `F` and `G` map pairs satisfying `P` to pairs satisfying `Q`. -/
def quadSem (F : M α → M γ) (G : M β → M δ)
    (P : RAssn M α β) (Q : RAssn M γ δ) : Prop :=
  ∀ x y, P x y → Q (F x) (G y)

/-- A judgment over state kernels, lifted by the model's sequencing operation. -/
def quad (P : RAssn M α β) (k : α → M γ) (l : β → M δ)
    (Q : RAssn M γ δ) : Prop := quadSem (fun x => bind x k) (fun y => bind y l) P Q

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

omit [OutcomeModel M] in
/-- Symmetry rule. -/
theorem quadSem_swap {F : M α → M γ} {G : M β → M δ}
    {P : RAssn M α β} {Q : RAssn M γ δ} (h : quadSem F G P Q) :
    quadSem G F P.swap Q.swap := fun y x hxy => h x y hxy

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

/-- Combining kernels adds output pieces without duplicating the input assertion. -/
theorem quad_choice {k k' : α → M γ} {l l' : β → M δ}
    {P : RAssn M α β} {Q Q' : RAssn M γ δ}
    (h : quad P k l Q) (h' : quad P k' l' Q') :
    quad P (fun a => add (k a) (k' a)) (fun b => add (l b) (l' b)) (oplus Q Q') := by
  intro x y hx
  dsimp
  rw [bind_add, bind_add]
  exact oplus_intro (h _ _ hx) (h' _ _ hx)

end RelOL.Generic
end

/-!
## Iteration and exit families

Loop semantics as limits of finite unfoldings. The family rule adds exit
layers and the support invariant constrains every reachable exit.
-/

section
universe u v

namespace RelOL.Generic

variable {M : Type u → Type v} [OutcomeModel M]
variable {α : Type u}

noncomputable section

attribute [local instance] Classical.propDecidable

/-- Truncate after a bounded number of loop unfoldings. -/
def loopIter (g : α → Prop) (k : α → M α) : ℕ → α → M α
  | 0, _ => OutcomeModel.empty
  | n + 1, s => if g s then OutcomeModel.bind (k s) (loopIter g k n)
      else OutcomeModel.pure s

@[simp] theorem loopIter_zero (g : α → Prop) (k : α → M α) (s : α) :
    loopIter g k 0 s = OutcomeModel.empty := rfl

@[simp] theorem loopIter_succ_pos {g : α → Prop} {s : α} (hg : g s)
    (k : α → M α) (n : ℕ) :
    loopIter g k (n + 1) s = OutcomeModel.bind (k s) (loopIter g k n) := by
  simp only [loopIter, ite_eq_left hg]

@[simp] theorem loopIter_succ_neg {g : α → Prop} {s : α} (hg : ¬ g s)
    (k : α → M α) (n : ℕ) : loopIter g k (n + 1) s = OutcomeModel.pure s := by
  simp only [loopIter, ite_eq_right hg]

variable [∀ α, CompleteLattice (M α)] [IterationModel M]

theorem loopIter_mono_succ (g : α → Prop) (k : α → M α) (n : ℕ) :
    loopIter g k n ≤ loopIter g k (n + 1) := by
  induction n with
  | zero =>
      intro s
      rw [loopIter_zero, IterationModel.empty_eq_bot]
      exact bot_le
  | succ n ih =>
      intro s
      by_cases hg : g s
      · rw [loopIter_succ_pos hg, loopIter_succ_pos hg]
        exact IterationModel.bind_mono le_rfl ih
      · rw [loopIter_succ_neg hg, loopIter_succ_neg hg]

theorem loopIter_monotone (g : α → Prop) (k : α → M α) :
    Monotone (loopIter g k) := monotone_nat_of_le_succ (loopIter_mono_succ g k)

/-- All terminating outcomes are the increasing limit of finite approximations. -/
def loopSem (g : α → Prop) (k : α → M α) (s : α) : M α :=
  ⨆ n, loopIter g k n s

omit [IterationModel M] in
theorem loopIter_le_loopSem (g : α → Prop) (k : α → M α) (n : ℕ) (s : α) :
    loopIter g k n s ≤ loopSem g k s := le_iSup (fun m => loopIter g k m s) n

omit [IterationModel M] in
theorem loopSem_eq_iSup (g : α → Prop) (k : α → M α) :
    loopSem g k = ⨆ n, loopIter g k n := by
  funext s
  simp only [loopSem, iSup_apply]

theorem loopSem_eq_iSup_succ (g : α → Prop) (k : α → M α) (s : α) :
    loopSem g k s = ⨆ n, loopIter g k (n + 1) s := by
  apply le_antisymm
  · exact iSup_le fun n => le_iSup_of_le n (loopIter_mono_succ g k n s)
  · exact iSup_le fun n => loopIter_le_loopSem g k (n + 1) s

theorem loopSem_unfold (g : α → Prop) (k : α → M α) (s : α) :
    loopSem g k s = if g s then OutcomeModel.bind (k s) (loopSem g k)
      else OutcomeModel.pure s := by
  rw [loopSem_eq_iSup_succ]
  by_cases hg : g s
  · simp only [loopIter_succ_pos hg, ite_eq_left hg]
    rw [loopSem_eq_iSup, IterationModel.bind_iSup_right _ _ (loopIter_monotone g k)]
  · simp only [loopIter_succ_neg hg, ite_eq_right hg, iSup_const]

@[simp] theorem loopSem_pos {g : α → Prop} {s : α} (hg : g s) (k : α → M α) :
    loopSem g k s = OutcomeModel.bind (k s) (loopSem g k) := by
  rw [loopSem_unfold, ite_eq_left hg]

@[simp] theorem loopSem_neg {g : α → Prop} {s : α} (hg : ¬ g s) (k : α → M α) :
    loopSem g k s = OutcomeModel.pure s := by
  rw [loopSem_unfold, ite_eq_right hg]

/-- A finite unfolding contributes an additive piece of the whole loop.
The remainder comes from runs still active when fuel runs out. -/
theorem loopIter_suboutcome (g : α → Prop) (k : α → M α) (n : ℕ) (s : α) :
    OutcomeModel.Suboutcome (loopIter g k n s) (loopSem g k s) := by
  induction n generalizing s with
  | zero => exact ⟨loopSem g k s, (OutcomeModel.empty_add _).symm⟩
  | succ n ih =>
    by_cases h : g s
    · rw [loopIter_succ_pos h, loopSem_pos h]
      exact OutcomeModel.Suboutcome.bind_right (k s) ih
    · rw [loopIter_succ_neg h, loopSem_neg h]
      exact OutcomeModel.Suboutcome.refl _

end

end RelOL.Generic

namespace RelOL.Generic

variable {M : Type u → Type v} [OutcomeModel M]
variable {α β : Type u}
open OutcomeModel

/-- Sequencing agrees for continuations that agree where the outcome lives. -/
theorem bind_congr_of_supportedIn {g : α → Prop} {x : M α} (hx : SupportedIn g x)
    {k l : α → M β} (h : ∀ a, g a → k a = l a) : bind x k = bind x l := by
  rw [← hx]
  simp only [filter, OutcomeModel.bind_assoc]
  congr 1
  funext a
  by_cases ha : g a <;> simp [ha, h a]

omit [OutcomeModel M] in
/-- Prepend the first term of a partial sum. -/
theorem psum_succ' [OutcomeModel M] (f : ℕ → M α) (n : ℕ) :
    psum f (n + 1) = add (f 0) (psum (fun i => f (i + 1)) n) := by
  induction n with
  | zero => simp [psum_succ, OutcomeModel.add_comm]
  | succ n ih => rw [psum_succ, ih, psum_succ, OutcomeModel.add_assoc]

variable [∀ α, CompleteLattice (M α)]

/-- Every sequence of fresh exit pieces satisfying `ψ` sums to a pair satisfying `Q`. -/
def SumConverges (ψ : ℕ → RAssn M α β) (Q : RAssn M α β) : Prop :=
  ∀ (e : ℕ → M α) (e' : ℕ → M β), (∀ n, ψ n (e n) (e' n)) → Q (osum e) (osum e')

namespace SumConverges

/-- Both conclusions refer to the same accumulated outcomes. -/
theorem and {ψ χ : ℕ → RAssn M α β} {Q R : RAssn M α β}
    (hQ : SumConverges ψ Q) (hR : SumConverges χ R) :
    SumConverges (fun n x y => ψ n x y ∧ χ n x y) (fun x y => Q x y ∧ R x y) :=
  fun e e' he => ⟨hQ e e' fun n => (he n).1, hR e e' fun n => (he n).2⟩

/-- Exact pieces give an exact specification of the two sums. -/
theorem exactly (x : ℕ → M α) (y : ℕ → M β) :
    SumConverges (fun n => Generic.exactly (x n) (y n)) (Generic.exactly (osum x) (osum y)) := by
  intro e e' he
  have hx : e = x := funext fun n => (he n).1
  have hy : e' = y := funext fun n => (he n).2
  subst hx hy
  exact ⟨rfl, rfl⟩

end SumConverges

/-- A predicate preserved by limits of increasing pairs of outcomes. -/
class Admissible (P : RAssn M α β) : Prop where
  /-- Pass from finite stages to the supremum. -/
  limit : ∀ (x : ℕ → M α) (y : ℕ → M β), Monotone x → Monotone y →
    (∀ n, P (x n) (y n)) → P (⨆ n, x n) (⨆ n, y n)

/-- A single exit assertion that survives addition of all the exit layers. -/
class SumClosed (P : RAssn M α β) : Prop where
  /-- Use a constant exit family in the loop rule. -/
  converges : SumConverges (fun _ => P) P

variable {P Q : RAssn M α β}

instance SumClosed.both [SumClosed P] [SumClosed Q] : SumClosed (both P Q) :=
  ⟨SumConverges.and (SumClosed.converges (P := P)) (SumClosed.converges (P := Q))⟩

section Closure

variable [IterationModel M]

/-- Closure under the empty pair, binary addition and increasing limits
suffices for closure under countable sums. -/
theorem SumClosed.of_admissible [Admissible P] (zero : P empty empty)
    (plus : ∀ {x y x' y'}, P x y → P x' y' → P (add x x') (add y y')) : SumClosed P := by
  constructor
  intro e f h
  apply Admissible.limit (psum e) (psum f) (psum_monotone e) (psum_monotone f)
  intro n
  induction n with
  | zero => exact zero
  | succ n ih => exact plus ih (h n)

private theorem supported_limit {g : α → Prop} (x : ℕ → M α)
    (h : ∀ n, SupportedIn g (x n)) : SupportedIn g (⨆ n, x n) := by
  apply le_antisymm
  · have lo : (empty : M α) ≤ filter (fun a => ¬ g a) (⨆ n, x n) := by
      rw [IterationModel.empty_eq_bot]
      exact bot_le
    exact (add_empty _).symm.le.trans
      ((IterationModel.add_mono le_rfl lo).trans (filter_partition g _).le)
  · exact iSup_le fun n => (h n).symm.le.trans
      (IterationModel.bind_mono (le_iSup x n) le_rfl)

instance Admissible.onSupport (g : α → Prop) (h : β → Prop) :
    Admissible (onSupport (M := M) g h) where
  limit e f _ _ he :=
    ⟨supported_limit e (fun n => (he n).1), supported_limit f (fun n => (he n).2)⟩

instance SumClosed.onSupport (g : α → Prop) (h : β → Prop) :
    SumClosed (onSupport (M := M) g h) :=
  SumClosed.of_admissible ⟨empty_bind _, empty_bind _⟩
    (fun p q => ⟨p.1.add q.1, p.2.add q.2⟩)

end Closure

variable [IterationModel M]

attribute [local instance] Classical.propDecidable

omit [∀ α, CompleteLattice (M α)] [IterationModel M] in
/-- Finite loop stages started at `m n + e n` collect the next `t` exit pieces. -/
theorem bind_loopIter_eq_psum (g : α → Prop) (k : α → M α) (m e : ℕ → M α)
    (hactive : ∀ n, SupportedIn g (m n))
    (hexit : ∀ n, SupportedIn (fun a => ¬ g a) (e n))
    (hstep : ∀ n, bind (m n) k = add (m (n + 1)) (e (n + 1))) (t n : ℕ) :
    bind (add (m n) (e n)) (loopIter g k t) = psum (fun i => e (n + i)) t := by
  induction t generalizing n with
  | zero => exact bind_empty _
  | succ t ih =>
    have hm : bind (m n) (loopIter g k (t + 1)) =
        bind (add (m (n + 1)) (e (n + 1))) (loopIter g k t) := by
      rw [← hstep n, OutcomeModel.bind_assoc]
      exact bind_congr_of_supportedIn (hactive n) fun a ha => loopIter_succ_pos ha k t
    have he : bind (e n) (loopIter g k (t + 1)) = e n := by
      rw [bind_congr_of_supportedIn (hexit n) (l := pure)
        (fun a ha => loopIter_succ_neg ha k t), OutcomeModel.bind_pure]
    rw [add_bind, hm, he, ih, psum_succ', OutcomeModel.add_comm]
    simp only [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]

/-- The full loop result is the countable sum of the exit pieces. -/
theorem bind_loopSem_eq_osum (g : α → Prop) (k : α → M α) (m e : ℕ → M α)
    (hactive : ∀ n, SupportedIn g (m n))
    (hexit : ∀ n, SupportedIn (fun a => ¬ g a) (e n))
    (hstep : ∀ n, bind (m n) k = add (m (n + 1)) (e (n + 1))) :
    bind (add (m 0) (e 0)) (loopSem g k) = osum e := by
  rw [loopSem_eq_iSup, IterationModel.bind_iSup_right _ _ (loopIter_monotone g k)]
  simp only [bind_loopIter_eq_psum g k m e hactive hexit hstep _ 0, Nat.zero_add]
  rfl

/-- While-family rule: no termination premise and no closure of assertions
under limits; `SumConverges` supplies the limit step. -/
theorem quad_while_fam (g : α → Prop) (h : β → Prop) (k : α → M α) (l : β → M β)
    {φ ψ : ℕ → RAssn M α β} {Q : RAssn M α β}
    (hφ : ∀ n x y, φ n x y → SupportedIn g x ∧ SupportedIn h y)
    (hψ : ∀ n x y, ψ n x y →
      SupportedIn (fun a => ¬ g a) x ∧ SupportedIn (fun b => ¬ h b) y)
    (hbody : ∀ n, quad (φ n) k l (oplus (φ (n + 1)) (ψ (n + 1))))
    (hconv : SumConverges ψ Q) :
    quad (oplus (φ 0) (ψ 0)) (loopSem g k) (loopSem h l) Q := by
  rintro _ _ ⟨x₀, e₀, y₀, e₀', rfl, rfl, h0, he0⟩
  have hstep : ∀ n (p : {p : M α × M β // φ n p.1 p.2}),
      ∃ q : {q : M α × M β // φ (n + 1) q.1 q.2} × (M α × M β),
        ψ (n + 1) q.2.1 q.2.2 ∧ bind p.val.1 k = add q.1.val.1 q.2.1 ∧
          bind p.val.2 l = add q.1.val.2 q.2.2 := by
    intro n ⟨⟨xn, yn⟩, hp⟩
    obtain ⟨x₁, e, y₁, e', hx, hy, hφ', hψ'⟩ := hbody n xn yn hp
    exact ⟨(⟨(x₁, y₁), hφ'⟩, (e, e')), hψ', hx, hy⟩
  choose nxt hnxt using hstep
  let chain : (n : ℕ) → {p : M α × M β // φ n p.1 p.2} :=
    fun n => Nat.rec ⟨(x₀, y₀), h0⟩ (fun j acc => (nxt j acc).1) n
  let e : ℕ → M α := fun n => Nat.casesOn n e₀ fun j => (nxt j (chain j)).2.1
  let e' : ℕ → M β := fun n => Nat.casesOn n e₀' fun j => (nxt j (chain j)).2.2
  have hψe : ∀ n, ψ n (e n) (e' n) := fun n => by
    cases n with
    | zero => exact he0
    | succ j => exact (hnxt j (chain j)).1
  have hL : bind (add x₀ e₀) (loopSem g k) = osum e :=
    bind_loopSem_eq_osum g k (fun n => (chain n).val.1) e
      (fun n => (hφ n _ _ (chain n).property).1) (fun n => (hψ n _ _ (hψe n)).1)
      (fun n => (hnxt n (chain n)).2.1)
  have hR : bind (add y₀ e₀') (loopSem h l) = osum e' :=
    bind_loopSem_eq_osum h l (fun n => (chain n).val.2) e'
      (fun n => (hφ n _ _ (chain n).property).2) (fun n => (hψ n _ _ (hψe n)).2)
      (fun n => (hnxt n (chain n)).2.2)
  change Q (bind (add x₀ e₀) (loopSem g k)) (bind (add y₀ e₀') (loopSem h l))
  rw [hL, hR]
  exact hconv e e' hψe

end RelOL.Generic

namespace RelOL.Algebra.Weighted

variable {κ : Type v} [Semiring κ] [CompleteLattice κ]
variable [SummationSemiring.{u} κ] [OmegaSummationSemiring.{u} κ]
variable {α β σ τ : Type u}

open Generic (loopIter loopSem)

omit [CompleteLattice κ] [OmegaSummationSemiring κ] in
@[simp] theorem loopIter_zero (g : α → Prop) (k : α → Weight κ α) (s : α) :
    loopIter g k 0 s = 0 := rfl

omit [CompleteLattice κ] [OmegaSummationSemiring κ] in
theorem loopIter_succ_pos {g : α → Prop} {s : α} (hg : g s)
    (k : α → Weight κ α) (n : ℕ) :
    loopIter g k (n + 1) s = Weighted.bind (k s) (loopIter g k n) :=
  Generic.loopIter_succ_pos hg k n

omit [CompleteLattice κ] [OmegaSummationSemiring κ] in
theorem loopIter_succ_neg {g : α → Prop} {s : α} (hg : ¬ g s)
    (k : α → Weight κ α) (n : ℕ) : loopIter g k (n + 1) s = Weighted.pure s :=
  Generic.loopIter_succ_neg hg k n

theorem loopSem_pos {g : α → Prop} {s : α} (hg : g s) (k : α → Weight κ α) :
    loopSem g k s = Weighted.bind (k s) (loopSem g k) := Generic.loopSem_pos hg k

theorem loopSem_neg {g : α → Prop} {s : α} (hg : ¬ g s) (k : α → Weight κ α) :
    loopSem g k s = Weighted.pure s := Generic.loopSem_neg hg k

omit [CompleteLattice κ] [OmegaSummationSemiring κ] in
/-- One-way support preservation requires neither positivity nor a nontrivial scalar. -/
theorem loopIter_support_invariant (g : α → Prop) (k : α → Weight κ α) (P : α → Prop)
    (hbody : ∀ s, P s → g s → ∀ t ∈ support (k s), P t)
    (n : ℕ) (s : α) (hs : P s) (t : α)
    (ht : t ∈ support (loopIter g k n s)) : P t ∧ ¬ g t := by
  classical
  induction n generalizing s with
  | zero => exact (ht rfl).elim
  | succ n ih =>
      by_cases hg : g s
      · rw [loopIter_succ_pos hg] at ht
        obtain ⟨a, ha, hta⟩ := exists_support_of_bind_ne_zero (k s)
          (loopIter g k n) t ht
        exact ih a (hbody s hs hg a ha) hta
      · rw [loopIter_succ_neg hg] at ht
        have hts : t = s := by
          by_contra hne
          exact ht (by simp [Weighted.pure, hne])
        exact hts ▸ ⟨hs, hg⟩

omit [OmegaSummationSemiring κ] in
/-- A limit cannot add a supported outcome when every finite approximant is zero there. -/
theorem loopSem_support_invariant (g : α → Prop) (k : α → Weight κ α) (P : α → Prop)
    (hbody : ∀ s, P s → g s → ∀ t ∈ support (k s), P t)
    (s : α) (hs : P s) (t : α) (ht : t ∈ support (loopSem g k s)) :
    P t ∧ ¬ g t := by
  by_contra hout
  have hz : ∀ n, loopIter g k n s t = 0 := by
    intro n
    by_contra hn
    exact hout (loopIter_support_invariant g k P hbody n s hs t hn)
  exact ht (by simp only [Generic.loopSem, iSup_apply, hz, iSup_const])

omit [OmegaSummationSemiring κ] in
/-- A loop leaves no weight where its guard still holds. -/
theorem loopSem_apply_eq_zero_of_guard (g : α → Prop) (k : α → Weight κ α) (s : α)
    {t : α} (ht : g t) : loopSem g k s t = 0 := by
  by_contra h
  exact (loopSem_support_invariant g k (fun _ => True) (fun _ _ _ _ _ => trivial)
    s trivial t h).2 ht

end RelOL.Algebra.Weighted
end

/-! ## Invariant reconstruction -/

section
universe u v

namespace RelOL.Generic

variable {M : Type u → Type v} [OutcomeModel M]
variable {α β γ δ : Type u}
open OutcomeModel

/-- The concrete outcome has the prescribed conditional reconstruction law. -/
def lifted (B : α → M β) : RAssn M α β := fun μ ν => ν = bind μ B

@[simp] theorem lifted_pure (B : α → M β) (a : α) :
    lifted B (pure a) (B a) := by
  simp only [lifted, OutcomeModel.pure_bind]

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

end RelOL.Generic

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

end RelOL.Generic
end
