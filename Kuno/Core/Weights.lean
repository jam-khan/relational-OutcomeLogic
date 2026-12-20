import Mathlib.Logic.Function.Basic
import Mathlib.Order.FixedPoints
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Outcome models, weights and couplings -/

/-! ## Outcome operations -/

section
universe u v

namespace RelOL

/-- The algebra needed by the common structural relational outcome rules. -/
class OutcomeModel (M : Type u → Type v) where
  empty : {α : Type u} → M α
  add : {α : Type u} → M α → M α → M α
  pure : {α : Type u} → α → M α
  bind : {α β : Type u} → M α → (α → M β) → M β
  add_assoc : ∀ {α} (x y z : M α), add (add x y) z = add x (add y z)
  add_comm : ∀ {α} (x y : M α), add x y = add y x
  empty_add : ∀ {α} (x : M α), add empty x = x
  add_empty : ∀ {α} (x : M α), add x empty = x
  pure_bind : ∀ {α β} (a : α) (k : α → M β), bind (pure a) k = k a
  bind_pure : ∀ {α} (x : M α), bind x pure = x
  bind_assoc : ∀ {α β γ} (x : M α) (k : α → M β) (l : β → M γ),
    bind (bind x k) l = bind x (fun a => bind (k a) l)
  empty_bind : ∀ {α β} (k : α → M β), bind empty k = empty
  bind_empty : ∀ {α β} (x : M α), bind x (fun _ => (empty : M β)) = empty
  add_bind : ∀ {α β} (x y : M α) (k : α → M β),
    bind (add x y) k = add (bind x k) (bind y k)
  bind_add : ∀ {α β} (x : M α) (k l : α → M β),
    bind x (fun a => add (k a) (l a)) = add (bind x k) (bind x l)

namespace OutcomeModel

variable {M : Type u → Type v} [OutcomeModel M]
variable {α β γ : Type u}

attribute [simp] empty_add add_empty pure_bind bind_pure empty_bind bind_empty

/-- The additive order is available without choosing an ambient order on outcomes. -/
def Suboutcome (x y : M α) : Prop := ∃ z, y = add x z

theorem Suboutcome.refl (x : M α) : Suboutcome x x :=
  ⟨empty, (add_empty x).symm⟩

/-- Sequencing preserves an additive remainder in each continuation. -/
theorem Suboutcome.bind_right (x : M α) {k l : α → M β}
    (h : ∀ a, Suboutcome (k a) (l a)) :
    Suboutcome (OutcomeModel.bind x k) (OutcomeModel.bind x l) := by
  unfold Suboutcome at h
  obtain ⟨rest, hrest⟩ := Classical.axiomOfChoice h
  exact ⟨OutcomeModel.bind x rest, by rw [← bind_add, ← funext hrest]⟩

open Classical in
/-- The part of an outcome whose values satisfy `g`. -/
noncomputable def filter (g : α → Prop) (x : M α) : M α :=
  bind x (fun a => if g a then pure a else empty)

/-- Every value of the outcome satisfies `g`. -/
def SupportedIn (g : α → Prop) (x : M α) : Prop := filter g x = x

/-- Every outcome splits into exactly the parts passing and failing a guard. -/
theorem filter_partition (g : α → Prop) (x : M α) :
    add (filter g x) (filter (fun a => ¬ g a) x) = x := by
  classical
  unfold filter
  rw [← bind_add]
  refine Eq.trans (congrArg (bind x) ?_) (bind_pure x)
  funext a
  by_cases ha : g a <;> simp [ha]

/-- The retained part of an outcome satisfies the guard. -/
theorem supportedIn_filter (g : α → Prop) (x : M α) : SupportedIn g (filter g x) := by
  classical
  unfold SupportedIn filter
  rw [bind_assoc]
  congr 1
  funext a
  by_cases ha : g a <;> simp [ha]

/-- A guard shared by both pieces holds on their sum. -/
theorem SupportedIn.add {g : α → Prop} {x y : M α} (hx : SupportedIn g x)
    (hy : SupportedIn g y) : SupportedIn g (OutcomeModel.add x y) :=
  (add_bind x y _).trans (congrArg₂ OutcomeModel.add hx hy)

end OutcomeModel

/-- Outcome models with complete lattices of outcomes in which `add` and `bind` are monotone and
preserve increasing suprema. Loops are least fixed points here. -/
class IterationModel (M : Type u → Type v) [OutcomeModel M]
    [∀ α, CompleteLattice (M α)] : Prop where
  empty_eq_bot {α : Type u} : (OutcomeModel.empty : M α) = ⊥
  add_mono {α : Type u} {x x' y y' : M α} :
    x ≤ x' → y ≤ y' → OutcomeModel.add x y ≤ OutcomeModel.add x' y'
  add_iSup {α : Type u} (f g : ℕ → M α) (hf : Monotone f) (hg : Monotone g) :
    OutcomeModel.add (⨆ n, f n) (⨆ n, g n) = ⨆ n, OutcomeModel.add (f n) (g n)
  bind_mono {α β : Type u} {x y : M α} {k l : α → M β} :
    x ≤ y → k ≤ l → OutcomeModel.bind x k ≤ OutcomeModel.bind y l
  bind_iSup_right {α β : Type u} (x : M α) (k : ℕ → α → M β)
      (hk : Monotone k) :
    OutcomeModel.bind x (⨆ n, k n) = ⨆ n, OutcomeModel.bind x (k n)

namespace OutcomeModel

variable {M : Type u → Type v} [OutcomeModel M] {α : Type u}

/-- The sum of the first `n` outcomes of a sequence. -/
def psum (f : ℕ → M α) : ℕ → M α
  | 0 => empty
  | n + 1 => add (psum f n) (f n)

@[simp] theorem psum_zero (f : ℕ → M α) : psum f 0 = empty := rfl

theorem psum_succ (f : ℕ → M α) (n : ℕ) : psum f (n + 1) = add (psum f n) (f n) := rfl

variable [∀ α, CompleteLattice (M α)]

/-- Countable outcome sum, as the limit of its partial sums. -/
def osum (f : ℕ → M α) : M α := ⨆ n, psum f n

theorem psum_monotone [IterationModel M] (f : ℕ → M α) : Monotone (psum f) := by
  refine monotone_nat_of_le_succ fun n => ?_
  calc
    psum f n = add (psum f n) empty := (add_empty _).symm
    _ ≤ add (psum f n) (f n) := by
      refine IterationModel.add_mono le_rfl ?_
      rw [IterationModel.empty_eq_bot]
      exact bot_le

end OutcomeModel

end RelOL
end

/-! ## Countable sums -/

section
universe u v

namespace RelOL.Algebra

open Classical in
/-- An explicitly chosen complete summation operation on a semiring. The index
universe is fixed, so all state spaces in one model inhabit `Type u`. -/
class SummationSemiring (K : Type v) [Semiring K] where
  sum : {ι : Type u} → (ι → K) → K
  sum_zero {ι : Type u} : sum (fun _ : ι => 0) = 0
  sum_add {ι : Type u} (f g : ι → K) :
    sum (fun i => f i + g i) = sum f + sum g
  sum_single {ι : Type u} (j : ι) (x : K) :
    sum (fun i => if i = j then x else 0) = x
  sum_comm {ι κ : Type u} (f : ι → κ → K) :
    sum (fun i => sum (f i)) = sum (fun j => sum (fun i => f i j))
  sum_prod {ι κ : Type u} (f : ι × κ → K) :
    sum f = sum (fun i => sum (fun j => f (i, j)))
  mul_sum {ι : Type u} (r : K) (f : ι → K) :
    sum (fun i => r * f i) = r * sum f
  sum_mul {ι : Type u} (f : ι → K) (r : K) :
    sum (fun i => f i * r) = sum f * r

/-- No cancellation in an infinite sum. Exact support descriptions use this
additional hypothesis, while the monad and coupling-composition laws do not. -/
class PositiveSummation (K : Type v) [Semiring K] [SummationSemiring.{u} K] : Prop where
  sum_eq_zero {ι : Type u} (f : ι → K) :
    SummationSemiring.sum f = 0 ↔ ∀ i, f i = 0

namespace SummationSemiring

variable {K : Type v} [Semiring K] [SummationSemiring.{u} K]
variable {ι κ : Type u}

theorem sum_congr {f g : ι → K} (h : ∀ i, f i = g i) : sum f = sum g :=
  congrArg sum (funext h)

theorem sum_eq_single {f : ι → K} (j : ι) (h : ∀ i, i ≠ j → f i = 0) :
    sum f = f j := by
  classical
  calc
    _ = sum (fun i => if i = j then f j else 0) := by
      apply sum_congr
      intro i
      by_cases hi : i = j
      · simp [hi]
      · simp [hi, h i hi]
    _ = _ := sum_single j (f j)

/-- A two-point sum is binary addition. -/
theorem sum_pair (x y : K) :
    sum (fun i : ULift.{u} Bool => if i.down then x else y) = x + y := by
  have h (i : ULift.{u} Bool) : (if i.down then x else y) =
      (if i.down then x else 0) + (if i.down then 0 else y) := by
    rcases i with ⟨_ | _⟩ <;> simp
  rw [sum_congr h, sum_add, sum_eq_single ⟨true⟩ (by rintro ⟨_ | _⟩ h <;> simp_all),
    sum_eq_single ⟨false⟩ (by rintro ⟨_ | _⟩ h <;> simp_all)]
  simp

/-- A nonzero sum contains a nonzero summand, without a positivity assumption. -/
theorem exists_ne_zero_of_sum_ne_zero {f : ι → K} (h : sum f ≠ 0) :
    ∃ i, f i ≠ 0 := by
  classical
  by_contra hn
  have hz : ∀ i, f i = 0 := fun i => Classical.byContradiction fun hi => hn ⟨i, hi⟩
  exact h ((sum_congr hz).trans sum_zero)

end SummationSemiring

/-- The ordered laws used to construct increasing-limit weighted loop semantics. -/
class OmegaSummationSemiring (K : Type v) [Semiring K] [CompleteLattice K]
    [SummationSemiring.{u} K] : Prop where
  zero_eq_bot : (0 : K) = ⊥
  add_mono {a b c d : K} : a ≤ b → c ≤ d → a + c ≤ b + d
  mul_mono {a b c d : K} : a ≤ b → c ≤ d → a * c ≤ b * d
  sum_mono {ι : Type u} {f g : ι → K} :
    (∀ i, f i ≤ g i) → SummationSemiring.sum f ≤ SummationSemiring.sum g
  sum_iSup {ι : Type u} (f : ℕ → ι → K) (hf : Monotone f) :
    SummationSemiring.sum (fun i => ⨆ n, f n i) =
      ⨆ n, SummationSemiring.sum (f n)
  mul_iSup_left (a : K) (f : ℕ → K) (hf : Monotone f) :
    a * (⨆ n, f n) = ⨆ n, a * f n
  mul_iSup_right (f : ℕ → K) (hf : Monotone f) (a : K) :
    (⨆ n, f n) * a = ⨆ n, f n * a

namespace OmegaSummationSemiring

variable {K : Type v} [Semiring K] [CompleteLattice K]
variable [SummationSemiring.{u} K] [OmegaSummationSemiring.{u} K]

/-- Binary addition preserves joint increasing limits. -/
theorem add_iSup (f g : ℕ → K) (hf : Monotone f) (hg : Monotone g) :
    (⨆ n, f n) + (⨆ n, g n) = ⨆ n, f n + g n := by
  let F : ℕ → ULift.{u} Bool → K := fun n i => if i.down then f n else g n
  have hF : Monotone F := by
    intro m n h i
    rcases i with ⟨_ | _⟩
    · exact hg h
    · exact hf h
  have h := sum_iSup F hF
  have hl : SummationSemiring.sum (fun i => ⨆ n, F n i) = (⨆ n, f n) + (⨆ n, g n) := by
    rw [← SummationSemiring.sum_pair]
    apply SummationSemiring.sum_congr
    rintro ⟨_ | _⟩ <;> rfl
  rw [hl] at h
  simpa only [F, SummationSemiring.sum_pair] using h

end OmegaSummationSemiring

end RelOL.Algebra
end

/-! ## Weighted computations -/

section
universe u v

namespace RelOL.Algebra.Weighted

/-- Weights of outcomes `α` in the scalars `K`. -/
abbrev Weight (K : Type v) (α : Type u) := α → K

variable {K : Type v} [Semiring K] [SummationSemiring.{u} K]
variable {α β γ : Type u}

open SummationSemiring

noncomputable section

open Classical in
/-- The point mass at `a`. -/
def pure (a : α) : Weight K α := fun b => if b = a then 1 else 0

/-- Kleisli extension: `bind μ k b = ∑ a, μ a * k a b`. -/
def bind (μ : Weight K α) (k : α → Weight K β) : Weight K β :=
  fun b => sum (fun a => μ a * k a b)

/-- Total weight. -/
def mass (μ : Weight K α) : K := sum μ

/-- Outcomes of nonzero weight. -/
def support (μ : Weight K α) : Set α := {a | μ a ≠ 0}

/-- Scaling on the left. -/
def scale (r : K) (μ : Weight K α) : Weight K α := fun a => r * μ a

omit [SummationSemiring.{u} K] in
open Classical in
@[simp] theorem pure_apply (a b : α) : (pure a : Weight K α) b = if b = a then 1 else 0 := rfl
@[simp] theorem bind_apply (μ : Weight K α) (k : α → Weight K β) (b : β) :
    bind μ k b = sum (fun a => μ a * k a b) := rfl
omit [SummationSemiring.{u} K] in
/-- Membership in the support. -/
@[simp] theorem mem_support_iff (μ : Weight K α) (a : α) : a ∈ support μ ↔ μ a ≠ 0 := Iff.rfl

omit [SummationSemiring.{u} K] in
theorem eq_of_mem_support_pure {a b : α} (h : b ∈ support (pure a : Weight K α)) : b = a := by
  classical
  by_contra hb
  exact h (by simp [hb])

@[simp] theorem pure_bind (a : α) (k : α → Weight K β) : bind (pure a) k = k a := by
  classical
  funext b
  change sum (fun x => (if x = a then 1 else 0) * k x b) = k a b
  calc
    _ = sum (fun x => if x = a then k a b else 0) := by
      apply sum_congr
      intro x
      by_cases hx : x = a <;> simp [hx]
    _ = _ := sum_single a (k a b)

@[simp] theorem bind_pure (μ : Weight K α) : bind μ pure = μ := by
  classical
  funext a
  change sum (fun x => μ x * (if a = x then 1 else 0)) = μ a
  calc
    _ = sum (fun x => if x = a then μ a else 0) := by
      apply sum_congr
      intro x
      by_cases hx : x = a
      · simp [hx]
      · simp [hx, Ne.symm hx]
    _ = _ := sum_single a (μ a)

/-- `bind` is associative. -/
theorem bind_assoc (μ : Weight K α) (k : α → Weight K β) (l : β → Weight K γ) :
    bind (bind μ k) l = bind μ (fun a => bind (k a) l) := by
  funext c
  simp only [bind, ← sum_mul, ← mul_sum, mul_assoc]
  exact sum_comm _

@[simp] theorem zero_bind (k : α → Weight K β) : bind 0 k = 0 := by
  funext b
  simp only [bind, Pi.zero_apply, zero_mul, sum_zero]

@[simp] theorem bind_zero (μ : Weight K α) : bind μ (fun _ => 0 : α → Weight K β) = 0 := by
  funext b
  simp only [bind, Pi.zero_apply, mul_zero, sum_zero]

theorem add_bind (μ ν : Weight K α) (k : α → Weight K β) :
    bind (μ + ν) k = bind μ k + bind ν k := by
  funext b
  simp only [bind, Pi.add_apply, add_mul, sum_add]

theorem bind_add (μ : Weight K α) (k l : α → Weight K β) :
    bind μ (fun a => k a + l a) = bind μ k + bind μ l := by
  funext b
  simp only [bind, Pi.add_apply, mul_add, sum_add]

theorem scale_bind (r : K) (μ : Weight K α) (k : α → Weight K β) :
    bind (scale r μ) k = scale r (bind μ k) := by
  funext b
  simp only [bind, scale, mul_assoc, mul_sum]

theorem bind_congr_on_support (μ : Weight K α) {k l : α → Weight K β}
    (h : ∀ a ∈ support μ, k a = l a) : bind μ k = bind μ l := by
  funext b
  apply sum_congr
  intro a
  by_cases ha : μ a = 0
  · simp [ha]
  · rw [h a ha]

/-- The direction required by coupling composition holds without positivity. -/
theorem exists_support_of_bind_ne_zero (μ : Weight K α) (k : α → Weight K β) (b : β)
    (hb : bind μ k b ≠ 0) : ∃ a ∈ support μ, b ∈ support (k a) := by
  obtain ⟨a, ha⟩ := exists_ne_zero_of_sum_ne_zero hb
  exact ⟨a, left_ne_zero_of_mul ha, right_ne_zero_of_mul ha⟩

@[simp] theorem mass_zero : mass (0 : Weight K α) = 0 := sum_zero
@[simp] theorem mass_pure (a : α) : mass (pure a : Weight K α) = 1 := sum_single a 1
theorem mass_add (μ ν : Weight K α) : mass (μ + ν) = mass μ + mass ν := sum_add μ ν
theorem mass_scale (r : K) (μ : Weight K α) : mass (scale r μ) = r * mass μ := mul_sum r μ
theorem mass_bind (μ : Weight K α) (k : α → Weight K β) :
    mass (bind μ k) = sum (fun a => μ a * mass (k a)) := by
  simp only [mass, ← mul_sum]
  exact sum_comm _

section Positive

variable [PositiveSummation.{u} K]

/-- A weight has zero mass iff it is zero. -/
@[simp] theorem mass_eq_zero_iff (μ : Weight K α) : mass μ = 0 ↔ μ = 0 := by
  simp only [mass, PositiveSummation.sum_eq_zero, funext_iff, Pi.zero_apply]

/-- The support of a `bind`, for scalars without zero divisors. -/
@[simp] theorem mem_support_bind_iff [NoZeroDivisors K]
    (μ : Weight K α) (k : α → Weight K β) (b : β) :
    b ∈ support (bind μ k) ↔ ∃ a ∈ support μ, b ∈ support (k a) := by
  classical
  change sum (fun a => μ a * k a b) ≠ 0 ↔ ∃ a, μ a ≠ 0 ∧ k a b ≠ 0
  simp [PositiveSummation.sum_eq_zero, not_or]

end Positive

end

end RelOL.Algebra.Weighted

namespace RelOL.Algebra.Weighted

variable {K : Type v} [Semiring K] [SummationSemiring.{u} K]

/-- Weights over any summation semiring form an outcome model. -/
noncomputable instance outcomeModel :
    OutcomeModel (Weight K : Type u → Type _) where
  empty := 0
  add := (· + ·)
  pure := pure
  bind := bind
  add_assoc := fun _ _ _ => add_assoc _ _ _
  add_comm := fun _ _ => add_comm _ _
  empty_add := fun _ => zero_add _
  add_empty := fun _ => add_zero _
  pure_bind := pure_bind
  bind_pure := bind_pure
  bind_assoc := bind_assoc
  empty_bind := zero_bind
  bind_empty := bind_zero
  add_bind := add_bind
  bind_add := bind_add

section

variable {α β : Type u}

@[simp] theorem outcome_empty : (OutcomeModel.empty : Weight K α) = 0 := rfl
@[simp] theorem outcome_add (μ ν : Weight K α) : OutcomeModel.add μ ν = μ + ν := rfl
@[simp] theorem outcome_pure (a : α) : (OutcomeModel.pure a : Weight K α) = pure a := rfl
@[simp] theorem outcome_bind (μ : Weight K α) (k : α → Weight K β) :
    OutcomeModel.bind μ k = bind μ k := rfl

end

open SummationSemiring in
/-- A weight is supported in `g` exactly when its support is. -/
theorem supportedIn_iff {α : Type u} (g : α → Prop) (μ : Weight K α) :
    OutcomeModel.SupportedIn g μ ↔ ∀ a ∈ support μ, g a := by
  classical
  have hf : OutcomeModel.filter g μ = fun b => if g b then μ b else 0 := by
    funext b
    change sum (fun a => μ a * (if g a then (pure a : Weight K α) else 0) b) = _
    rw [sum_eq_single b]
    · by_cases hb : g b <;> simp [hb]
    · intro a hab
      by_cases ha : g a <;> simp [ha, Ne.symm hab]
  rw [OutcomeModel.SupportedIn, hf, funext_iff]
  refine forall_congr' fun a => ?_
  by_cases ha : g a <;> simp [ha, eq_comm]

end RelOL.Algebra.Weighted

namespace RelOL.Algebra.Weighted

variable {K : Type v} [Semiring K] [CompleteLattice K]
variable [SummationSemiring.{u} K] [OmegaSummationSemiring.{u} K]
variable {α β : Type u}

theorem bind_mono {μ ν : Weight K α} {k l : α → Weight K β}
    (hμ : μ ≤ ν) (hk : k ≤ l) : bind μ k ≤ bind ν l := by
  intro b
  exact OmegaSummationSemiring.sum_mono fun a =>
    OmegaSummationSemiring.mul_mono (hμ a) (hk a b)

theorem bind_mono_left {μ ν : Weight K α} (h : μ ≤ ν) (k : α → Weight K β) :
    bind μ k ≤ bind ν k := bind_mono h le_rfl

/-- Continuations need only be ordered on outcomes that can be sampled. -/
theorem bind_le_bind_on_support (μ : Weight K α) {k l : α → Weight K β}
    (h : ∀ a ∈ support μ, k a ≤ l a) : bind μ k ≤ bind μ l := by
  intro b
  refine OmegaSummationSemiring.sum_mono fun a => ?_
  by_cases ha : μ a = 0
  · simp [ha]
  · exact OmegaSummationSemiring.mul_mono le_rfl (h a ha b)

theorem mass_mono {μ ν : Weight K α} (h : μ ≤ ν) : mass μ ≤ mass ν :=
  OmegaSummationSemiring.sum_mono h

theorem mass_iSup (μ : ℕ → Weight K α) (hμ : Monotone μ) :
    mass (⨆ n, μ n) = ⨆ n, mass (μ n) := by
  simpa only [mass, ← iSup_apply] using OmegaSummationSemiring.sum_iSup μ hμ

theorem bind_iSup_left (μ : ℕ → Weight K α) (hμ : Monotone μ) (k : α → Weight K β) :
    bind (⨆ n, μ n) k = ⨆ n, bind (μ n) k := by
  funext b
  simp only [bind, iSup_apply]
  calc
    _ = SummationSemiring.sum (fun a => ⨆ n, μ n a * k a b) :=
      SummationSemiring.sum_congr fun a =>
        OmegaSummationSemiring.mul_iSup_right _ (fun _ _ h => hμ h a) _
    _ = _ := OmegaSummationSemiring.sum_iSup _
      (fun _ _ h a => OmegaSummationSemiring.mul_mono (hμ h a) le_rfl)

theorem bind_iSup_right (μ : Weight K α) (k : ℕ → α → Weight K β) (hk : Monotone k) :
    bind μ (⨆ n, k n) = ⨆ n, bind μ (k n) := by
  funext b
  simp only [bind, iSup_apply]
  calc
    _ = SummationSemiring.sum (fun a => ⨆ n, μ a * k n a b) :=
      SummationSemiring.sum_congr fun a =>
        OmegaSummationSemiring.mul_iSup_left _ _ (fun _ _ h => hk h a b)
    _ = _ := OmegaSummationSemiring.sum_iSup _
      (fun _ _ h a => OmegaSummationSemiring.mul_mono le_rfl (hk h a b))

omit [CompleteLattice K] [OmegaSummationSemiring K] in
/-- Partial outcome sums of weights are finite sums. -/
theorem psum_eq_sum (μ : ℕ → Weight K α) (n : ℕ) :
    OutcomeModel.psum μ n = ∑ i ∈ Finset.range n, μ i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [OutcomeModel.psum_succ, ih, Finset.sum_range_succ]; rfl

/-- Every admissible scalar supplies the common least-fixed-point loop interface. -/
instance weightedIterationModel :
    IterationModel (Weight K : Type u → Type _) where
  empty_eq_bot := by
    intro α
    funext a
    exact OmegaSummationSemiring.zero_eq_bot
  add_mono hx hy a := OmegaSummationSemiring.add_mono (hx a) (hy a)
  add_iSup f g hf hg := by
    funext a
    change (⨆ n, f n) a + (⨆ n, g n) a = (⨆ n, f n + g n) a
    simp only [iSup_apply, Pi.add_apply]
    exact OmegaSummationSemiring.add_iSup _ _ (fun _ _ h => hf h a) (fun _ _ h => hg h a)
  bind_mono := bind_mono
  bind_iSup_right := bind_iSup_right

end RelOL.Algebra.Weighted

namespace RelOL.Algebra.Weighted

variable {κ : Type v} [Semiring κ] [CompleteLattice κ]
variable [SummationSemiring.{u} κ] [OmegaSummationSemiring.{u} κ]
variable {α β σ τ : Type u}

omit [CompleteLattice κ] [OmegaSummationSemiring κ] in
/-- Observe an outcome without changing its scalar weight. -/
noncomputable def pushforward (π : σ → τ) (μ : Weight κ σ) : Weight κ τ :=
  Weighted.bind μ (fun s => Weighted.pure (π s))

omit [CompleteLattice κ] [OmegaSummationSemiring κ] in
@[simp] theorem pushforward_zero (π : σ → τ) : pushforward (κ := κ) π 0 = 0 :=
  Weighted.zero_bind _

omit [CompleteLattice κ] [OmegaSummationSemiring κ] in
@[simp] theorem pushforward_pure (π : σ → τ) (s : σ) :
    pushforward (κ := κ) π (Weighted.pure s) = Weighted.pure (π s) :=
  Weighted.pure_bind _ _

omit [CompleteLattice κ] [OmegaSummationSemiring κ] in
theorem pushforward_bind (π : σ → τ) (μ : Weight κ α) (K : α → Weight κ σ) :
    pushforward π (Weighted.bind μ K) =
      Weighted.bind μ (fun s => pushforward π (K s)) := Weighted.bind_assoc _ _ _

omit [CompleteLattice κ] [OmegaSummationSemiring κ] in
theorem bind_pushforward (π : σ → τ) (μ : Weight κ σ) (f : τ → Weight κ β) :
    Weighted.bind (pushforward π μ) f = Weighted.bind μ (fun s => f (π s)) := by
  simp only [pushforward, Weighted.bind_assoc, Weighted.pure_bind]

theorem pushforward_iSup (π : σ → τ) (μ : ℕ → Weight κ σ) (hμ : Monotone μ) :
    pushforward π (⨆ n, μ n) = ⨆ n, pushforward π (μ n) :=
  Weighted.bind_iSup_left μ hμ _

omit [CompleteLattice κ] [OmegaSummationSemiring κ] in
theorem pushforward_add (π : σ → τ) (μ ν : Weight κ σ) :
    pushforward π (μ + ν) = pushforward π μ + pushforward π ν := Weighted.add_bind _ _ _

omit [CompleteLattice κ] [OmegaSummationSemiring κ] in
theorem pushforward_pushforward (f : σ → τ) (g : τ → α) (μ : Weight κ σ) :
    pushforward g (pushforward f μ) = pushforward (fun s => g (f s)) μ := by
  simp only [pushforward, Weighted.bind_assoc, Weighted.pure_bind]

omit [CompleteLattice κ] [OmegaSummationSemiring κ] in
/-- Observation keeps total weight, including divergence and infinite weight. -/
@[simp] theorem mass_pushforward (π : σ → τ) (μ : Weight κ σ) :
    mass (pushforward π μ) = mass μ := by
  rw [pushforward, mass_bind]
  exact SummationSemiring.sum_congr fun a => by rw [mass_pure, mul_one]

end RelOL.Algebra.Weighted
end

/-! ## Couplings -/

section
universe u v

namespace RelOL.Algebra.Weighted

variable {K : Type v} [Semiring K] [SummationSemiring.{u} K]
variable {α β γ δ : Type u}

open SummationSemiring

noncomputable section

/-- Left marginal of a joint weight. -/
def margL (J : Weight K (α × β)) : Weight K α := fun a => sum (fun b => J (a, b))

/-- Right marginal of a joint weight. -/
def margR (J : Weight K (α × β)) : Weight K β := fun b => sum (fun a => J (a, b))

/-- `J` couples `μ` and `ν` along `R`: its marginals are `μ` and `ν` and its support lies in `R`. -/
structure IsCoupling (R : α → β → Prop) (μ : Weight K α) (ν : Weight K β)
    (J : Weight K (α × β)) : Prop where
  margL_eq : margL J = μ
  margR_eq : margR J = ν
  supported : ∀ a b, J (a, b) ≠ 0 → R a b

/-- Some coupling of `μ` and `ν` along `R` exists. -/
def Coupled (R : α → β → Prop) (μ : Weight K α) (ν : Weight K β) : Prop :=
  ∃ J, IsCoupling R μ ν J

theorem margL_add (J H : Weight K (α × β)) : margL (J + H) = margL J + margL H := by
  funext a
  exact sum_add _ _

theorem margR_add (J H : Weight K (α × β)) : margR (J + H) = margR J + margR H := by
  funext b
  exact sum_add _ _

@[simp] theorem margL_pure (a : α) (b : β) :
    margL (pure (a, b) : Weight K (α × β)) = pure a := by
  classical
  funext a'
  by_cases ha : a' = a
  · subst a'
    simp only [margL, pure, Prod.mk.injEq, true_and, ite_true]
    exact sum_single b 1
  · simp only [margL, pure, Prod.mk.injEq, ha, false_and, ite_false, sum_zero]

@[simp] theorem margR_pure (a : α) (b : β) :
    margR (pure (a, b) : Weight K (α × β)) = pure b := by
  classical
  funext b'
  by_cases hb : b' = b
  · subst b'
    simp only [margR, pure, Prod.mk.injEq, and_true, ite_true]
    exact sum_single a 1
  · simp only [margR, pure, Prod.mk.injEq, hb, and_false, ite_false, sum_zero]

@[simp] theorem mass_margL (J : Weight K (α × β)) : mass (margL J) = mass J :=
  (sum_prod J).symm

@[simp] theorem mass_margR (J : Weight K (α × β)) : mass (margR J) = mass J :=
  (sum_comm fun b a => J (a, b)).trans (sum_prod J).symm

theorem IsCoupling.mass_eq {R : α → β → Prop} {μ : Weight K α} {ν : Weight K β}
    {J : Weight K (α × β)} (h : IsCoupling R μ ν J) : mass μ = mass ν := by
  rw [← h.margL_eq, ← h.margR_eq, mass_margL, mass_margR]

theorem Coupled.mass_eq {R : α → β → Prop} {μ : Weight K α} {ν : Weight K β}
    (h : Coupled R μ ν) : mass μ = mass ν := by
  obtain ⟨J, hJ⟩ := h
  exact hJ.mass_eq

theorem IsCoupling.pure {R : α → β → Prop} {a : α} {b : β} (h : R a b) :
    IsCoupling R (pure a : Weight K α) (pure b) (pure (a, b)) where
  margL_eq := margL_pure a b
  margR_eq := margR_pure a b
  supported := by
    classical
    intro a' b' hab
    have hp : (a', b') = (a, b) := by
      by_contra hn
      exact hab (by simp [Weighted.pure, hn])
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    exact h

theorem Coupled.pure {R : α → β → Prop} {a : α} {b : β} (h : R a b) :
    Coupled R (pure a : Weight K α) (pure b) := ⟨_, IsCoupling.pure h⟩

theorem IsCoupling.mono {R S : α → β → Prop} {μ : Weight K α} {ν : Weight K β}
    {J : Weight K (α × β)} (h : IsCoupling R μ ν J) (hRS : ∀ a b, R a b → S a b) :
    IsCoupling S μ ν J where
  margL_eq := h.margL_eq
  margR_eq := h.margR_eq
  supported := fun a b hab => hRS a b (h.supported a b hab)

theorem Coupled.mono {R S : α → β → Prop} {μ : Weight K α} {ν : Weight K β}
    (h : Coupled R μ ν) (hRS : ∀ a b, R a b → S a b) : Coupled S μ ν := by
  obtain ⟨J, hJ⟩ := h
  exact ⟨J, hJ.mono hRS⟩

theorem IsCoupling.apply_eq_zero_of_not_rel {R : α → β → Prop} {μ : Weight K α}
    {ν : Weight K β} {J : Weight K (α × β)} (h : IsCoupling R μ ν J)
    {a : α} {b : β} (hab : ¬ R a b) : J (a, b) = 0 := by
  by_contra hne
  exact hab (h.supported a b hne)

theorem IsCoupling.add {R : α → β → Prop} {μ μ' : Weight K α} {ν ν' : Weight K β}
    {J H : Weight K (α × β)} (hJ : IsCoupling R μ ν J) (hH : IsCoupling R μ' ν' H) :
    IsCoupling R (μ + μ') (ν + ν') (J + H) where
  margL_eq := by rw [margL_add, hJ.margL_eq, hH.margL_eq]
  margR_eq := by rw [margR_add, hJ.margR_eq, hH.margR_eq]
  supported := by
    intro a b hab
    by_cases hja : J (a, b) = 0
    · apply hH.supported a b
      simpa only [Pi.add_apply, hja, zero_add] using hab
    · exact hJ.supported a b hja

theorem Coupled.add {R : α → β → Prop} {μ μ' : Weight K α} {ν ν' : Weight K β}
    (h : Coupled R μ ν) (h' : Coupled R μ' ν') : Coupled R (μ + μ') (ν + ν') := by
  obtain ⟨J, hJ⟩ := h
  obtain ⟨H, hH⟩ := h'
  exact ⟨J + H, hJ.add hH⟩

open Classical in
/-- The diagonal joint weight of `μ`. -/
def diag (μ : Weight K α) : Weight K (α × α) := fun p => if p.1 = p.2 then μ p.1 else 0

@[simp] theorem margL_diag (μ : Weight K α) : margL (diag μ) = μ := by
  classical
  funext a
  change sum (fun b => if a = b then μ a else 0) = μ a
  simpa only [eq_comm] using sum_single a (μ a)

@[simp] theorem margR_diag (μ : Weight K α) : margR (diag μ) = μ := by
  classical
  funext b
  change sum (fun a => if a = b then μ a else 0) = μ b
  calc
    _ = sum (fun a => if a = b then μ b else 0) := by
      apply sum_congr
      intro a
      by_cases h : a = b <;> simp [h]
    _ = _ := sum_single b (μ b)

theorem isCoupling_diag (μ : Weight K α) : IsCoupling Eq μ μ (diag μ) where
  margL_eq := margL_diag μ
  margR_eq := margR_diag μ
  supported := by
    classical
    intro a b hab
    by_contra hne
    exact hab (by simp [diag, hne])

theorem Coupled.refl (μ : Weight K α) : Coupled Eq μ μ := ⟨_, isCoupling_diag μ⟩

theorem IsCoupling.eq {μ ν : Weight K α} {J : Weight K (α × α)}
    (h : IsCoupling Eq μ ν J) : μ = ν := by
  rw [← h.margL_eq, ← h.margR_eq]
  funext a
  change sum (fun b => J (a, b)) = sum (fun b => J (b, a))
  have hl : sum (fun b => J (a, b)) = J (a, a) := by
    apply sum_eq_single a
    intro b hb
    by_contra hj
    exact hb (h.supported a b hj).symm
  have hr : sum (fun b => J (b, a)) = J (a, a) := by
    apply sum_eq_single a
    intro b hb
    by_contra hj
    exact hb (h.supported b a hj)
  exact hl.trans hr.symm

/-- Weights are coupled along equality iff they are equal. -/
theorem coupled_eq_iff {μ ν : Weight K α} : Coupled Eq μ ν ↔ μ = ν := by
  constructor
  · rintro ⟨J, hJ⟩
    exact hJ.eq
  · rintro rfl
    exact Coupled.refl μ

theorem margL_bind (J : Weight K (α × β)) (H : α × β → Weight K (γ × δ)) :
    margL (bind J H) = bind J (fun p => margL (H p)) := by
  funext c
  change sum (fun d => sum (fun p => J p * H p (c, d))) =
    sum (fun p => J p * sum (fun d => H p (c, d)))
  rw [sum_comm]
  apply sum_congr
  intro p
  exact mul_sum _ _

theorem margR_bind (J : Weight K (α × β)) (H : α × β → Weight K (γ × δ)) :
    margR (bind J H) = bind J (fun p => margR (H p)) := by
  funext d
  change sum (fun c => sum (fun p => J p * H p (c, d))) =
    sum (fun p => J p * sum (fun c => H p (c, d)))
  rw [sum_comm]
  apply sum_congr
  intro p
  exact mul_sum _ _

theorem bind_fst (J : Weight K (α × β)) (k : α → Weight K γ) :
    bind J (fun p => k p.1) = bind (margL J) k := by
  funext c
  simp only [bind, margL, sum_prod, sum_mul]

theorem bind_snd (J : Weight K (α × β)) (k : β → Weight K γ) :
    bind J (fun p => k p.2) = bind (margR J) k := by
  funext c
  simp only [bind, margR, sum_prod]
  rw [sum_comm]
  apply sum_congr
  intro b
  exact sum_mul _ _

/-- Couplings compose through `bind`, given couplings of the continuations on the support. -/
theorem IsCoupling.bind {R : α → β → Prop} {S : γ → δ → Prop}
    {μ : Weight K α} {ν : Weight K β} {J : Weight K (α × β)}
    (hJ : IsCoupling R μ ν J) (k : α → Weight K γ) (l : β → Weight K δ)
    (H : α × β → Weight K (γ × δ))
    (hH : ∀ p ∈ support J, IsCoupling S (k p.1) (l p.2) (H p)) :
    IsCoupling S (bind μ k) (bind ν l) (bind J H) where
  margL_eq := by
    calc
      margL (Weighted.bind J H) = Weighted.bind J (fun p => margL (H p)) := margL_bind J H
      _ = Weighted.bind J (fun p => k p.1) :=
        bind_congr_on_support J fun p hp => (hH p hp).margL_eq
      _ = Weighted.bind (margL J) k := bind_fst J k
      _ = Weighted.bind μ k := by rw [hJ.margL_eq]
  margR_eq := by
    calc
      margR (Weighted.bind J H) = Weighted.bind J (fun p => margR (H p)) := margR_bind J H
      _ = Weighted.bind J (fun p => l p.2) :=
        bind_congr_on_support J fun p hp => (hH p hp).margR_eq
      _ = Weighted.bind (margR J) l := bind_snd J l
      _ = Weighted.bind ν l := by rw [hJ.margR_eq]
  supported := by
    intro c d hcd
    obtain ⟨p, hp, hHp⟩ := exists_support_of_bind_ne_zero J H (c, d) hcd
    exact (hH p hp).supported c d hHp

/-- Coupling is preserved by `bind` with pointwise coupled continuations. -/
theorem Coupled.bind {R : α → β → Prop} {S : γ → δ → Prop}
    {μ : Weight K α} {ν : Weight K β} (h : Coupled R μ ν)
    (k : α → Weight K γ) (l : β → Weight K δ)
    (hkl : ∀ a b, R a b → Coupled S (k a) (l b)) :
    Coupled S (bind μ k) (bind ν l) := by
  classical
  obtain ⟨J, hJ⟩ := h
  let H : α × β → Weight K (γ × δ) := fun p =>
    if hp : R p.1 p.2 then (hkl p.1 p.2 hp).choose else 0
  refine ⟨Weighted.bind J H, hJ.bind k l H ?_⟩
  intro p hp
  have hR : R p.1 p.2 := hJ.supported p.1 p.2 hp
  dsimp only [H]
  rw [dite_eq_left hR]
  exact (hkl p.1 p.2 hR).choose_spec

section Symmetry

variable {κ : Type v} [Semiring κ] [SummationSemiring.{u} κ]

theorem IsCoupling.swap {R : α → β → Prop} {μ : Weight κ α} {ν : Weight κ β}
    {J : Weight κ (α × β)} (h : IsCoupling R μ ν J) :
    IsCoupling (fun b a => R a b) ν μ (fun p => J (p.2, p.1)) where
  margL_eq := h.margR_eq
  margR_eq := h.margL_eq
  supported := fun b a hab => h.supported a b hab

theorem Coupled.swap {R : α → β → Prop} {μ : Weight κ α} {ν : Weight κ β}
    (h : Coupled R μ ν) : Coupled (fun b a => R a b) ν μ := by
  obtain ⟨J, hJ⟩ := h
  exact ⟨_, hJ.swap⟩

end Symmetry

end

end RelOL.Algebra.Weighted

namespace RelOL.Algebra.Weighted

variable {κ : Type v} [Semiring κ] [CompleteLattice κ]
variable [SummationSemiring.{u} κ] [OmegaSummationSemiring.{u} κ]
variable {α β σ τ : Type u}

omit [CompleteLattice κ] [OmegaSummationSemiring κ] in
@[simp] theorem pushforward_fst (J : Weight κ (α × β)) :
    pushforward Prod.fst J = margL J := by
  rw [pushforward, bind_fst, Weighted.bind_pure]

omit [CompleteLattice κ] [OmegaSummationSemiring κ] in
@[simp] theorem pushforward_snd (J : Weight κ (α × β)) :
    pushforward Prod.snd J = margR J := by
  rw [pushforward, bind_snd, Weighted.bind_pure]

omit [CompleteLattice κ] [OmegaSummationSemiring κ] in
/-- Couple a concrete outcome to its observation. The relation need only
hold for concrete states in the support. -/
theorem Coupled.of_pushforward {R : α → β → Prop} {μ : Weight κ α} {ν : Weight κ β}
    (f : β → α) (h : pushforward f ν = μ) (hR : ∀ b ∈ support ν, R (f b) b) :
    Coupled R μ ν := by
  refine ⟨pushforward (fun b => (f b, b)) ν, ?_, ?_, ?_⟩
  · rw [← pushforward_fst, pushforward_pushforward]
    exact h
  · rw [← pushforward_snd, pushforward_pushforward]
    exact Weighted.bind_pure ν
  · intro a b hab
    obtain ⟨t, ht, he⟩ := exists_support_of_bind_ne_zero ν
      (fun t => Weighted.pure (f t, t)) (a, b) hab
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_mem_support_pure he)
    exact hR _ ht

omit [CompleteLattice κ] [OmegaSummationSemiring κ] in
/-- Related states give a coupling of observations, through possibly different maps. -/
theorem Coupled.pushforward {γ δ : Type u} {R : α → β → Prop} {S : γ → δ → Prop}
    {μ : Weight κ α} {ν : Weight κ β} (h : Coupled R μ ν)
    (f : α → γ) (g : β → δ) (hRS : ∀ a b, R a b → S (f a) (g b)) :
    Coupled S (pushforward f μ) (pushforward g ν) :=
  h.bind (fun a => Weighted.pure (f a)) (fun b => Weighted.pure (g b))
    (fun a b hab => Coupled.pure (hRS a b hab))

end RelOL.Algebra.Weighted
end
