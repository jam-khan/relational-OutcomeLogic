import RelationalOutcomeLogic.Algebra.Outcome
import RelationalOutcomeLogic.Algebra.Semiring
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Weighted outcomes

`Weight K α` gives each outcome a scalar in `K`. This module has the monad laws,
mass and support, monotone limits, the outcome and iteration model instances,
finite events, and pushforward along observations.
-/

universe u v

/-!
## Outcome weights over a summation semiring

The monad, additive choice, and left scaling laws are derived from scalar laws.
Multiplication need not commute: a scalar preceding a computation remains on
the left, and a scalar following it remains on the right.
-/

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
/-- Pointwise sum of an indexed family of weights. -/
def sumWeights {ι : Type u} (f : ι → Weight K α) : Weight K α :=
  fun a => sum (fun i => f i a)
/-- Total weight. -/
def mass (μ : Weight K α) : K := sum μ
/-- Outcomes of nonzero weight. -/
def support (μ : Weight K α) : Set α := {a | μ a ≠ 0}
/-- Scaling on the left. -/
def scale (r : K) (μ : Weight K α) : Weight K α := fun a => r * μ a
/-- Scaling on the right. -/
def rscale (μ : Weight K α) (r : K) : Weight K α := fun a => μ a * r

omit [SummationSemiring.{u} K] in
open Classical in
@[simp] theorem pure_apply (a b : α) : (pure a : Weight K α) b = if b = a then 1 else 0 := rfl
@[simp] theorem bind_apply (μ : Weight K α) (k : α → Weight K β) (b : β) :
    bind μ k b = sum (fun a => μ a * k a b) := rfl
omit [SummationSemiring.{u} K] in
@[simp] theorem scale_apply (r : K) (μ : Weight K α) (a : α) : scale r μ a = r * μ a := rfl
omit [SummationSemiring.{u} K] in
@[simp] theorem rscale_apply (μ : Weight K α) (r : K) (a : α) : rscale μ r a = μ a * r := rfl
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

/-- Sequencing distributes over indexed sums of inputs. -/
theorem sumWeights_bind {ι : Type u} (k : α → Weight K β) (f : ι → Weight K α) :
    bind (sumWeights f) k = sumWeights (fun i => bind (f i) k) := by
  funext b
  simp only [bind, sumWeights, ← sum_mul]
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

theorem bind_rscale (μ : Weight K α) (k : α → Weight K β) (r : K) :
    bind μ (fun a => rscale (k a) r) = rscale (bind μ k) r := by
  funext b
  simp only [bind, rscale, ← mul_assoc, sum_mul]

/-- Moving a left scalar through a continuation needs commutation explicitly. -/
theorem bind_scale_of_commute (μ : Weight K α) (k : α → Weight K β) (r : K)
    (hc : ∀ a, Commute (μ a) r) :
    bind μ (fun a => scale r (k a)) = scale r (bind μ k) := by
  funext b
  change sum (fun a => μ a * (r * k a b)) = r * sum (fun a => μ a * k a b)
  rw [← mul_sum]
  apply sum_congr
  intro a
  rw [← mul_assoc, (hc a).eq, mul_assoc]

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
theorem mass_rscale (μ : Weight K α) (r : K) : mass (rscale μ r) = mass μ * r := sum_mul μ r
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

/-! ## The outcome model of weights

The shared outcome algebra, constructed from the scalar summation laws. -/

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

/-!
## Ordered weighted outcome models

Scalar monotonicity and increasing-limit laws lift to the weighted monad. This
constructs the iteration-model instance, so the shared loop proof applies to every
admissible scalar instance without being reproved for each kind of computation.
-/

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

theorem bind_mono_right (μ : Weight K α) {k l : α → Weight K β} (h : k ≤ l) :
    bind μ k ≤ bind μ l := bind_mono le_rfl h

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

/-!
## Finite events in weighted outcomes

`eventMass μ A` is the weight of a finite event, with its algebraic and order laws.
-/

namespace RelOL.Algebra.Weighted

variable {K : Type v} [Semiring K] [CompleteLattice K]
variable [SummationSemiring.{u} K] [OmegaSummationSemiring.{u} K]
variable {α β : Type u}

open SummationSemiring

/-- Weight of a finite event, using the scalar addition of the model. -/
noncomputable def eventMass (μ : Weight K α) (A : Finset α) : K := ∑ a ∈ A, μ a

omit [CompleteLattice K] [SummationSemiring.{u} K] [OmegaSummationSemiring.{u} K] in
@[simp] theorem eventMass_empty (μ : Weight K α) : eventMass μ ∅ = 0 := by
  simp [eventMass]

omit [CompleteLattice K] [SummationSemiring.{u} K] [OmegaSummationSemiring.{u} K] in
@[simp] theorem eventMass_singleton (μ : Weight K α) (a : α) : eventMass μ {a} = μ a := by
  simp [eventMass]

omit [CompleteLattice K] [SummationSemiring.{u} K] [OmegaSummationSemiring.{u} K] in
@[simp] theorem eventMass_zero (A : Finset α) : eventMass (0 : Weight K α) A = 0 := by
  simp [eventMass]

omit [CompleteLattice K] [OmegaSummationSemiring.{u} K] in
open Classical in
/-- Finite event sums agree with the chosen unrestricted summation. -/
theorem sum_indicator_finset (μ : Weight K α) (A : Finset α) :
    sum (fun a => if a ∈ A then μ a else 0) = eventMass μ A := by
  classical
  induction A using Finset.induction_on with
  | empty => simp only [Finset.notMem_empty, ite_false, sum_zero, eventMass_empty]
  | @insert a A ha ih =>
    calc
      _ = sum (fun x => (if x = a then μ a else 0) + (if x ∈ A then μ x else 0)) := by
        apply sum_congr
        intro x
        by_cases hxa : x = a
        · simp [hxa, ha]
        · simp [hxa]
      _ = μ a + eventMass μ A := by rw [sum_add, sum_single, ih]
      _ = _ := by simp [eventMass, ha]

omit [CompleteLattice K] [OmegaSummationSemiring.{u} K] in
theorem sum_eq_eventMass {μ : Weight K α} (A : Finset α)
    (h : ∀ a, a ∉ A → μ a = 0) : sum μ = eventMass μ A := by
  classical
  rw [← sum_indicator_finset]
  apply sum_congr
  intro a
  by_cases ha : a ∈ A <;> simp [ha, h a]

omit [CompleteLattice K] [OmegaSummationSemiring.{u} K] in
@[simp] theorem eventMass_univ [Fintype α] (μ : Weight K α) :
    eventMass μ Finset.univ = mass μ := by
  exact (sum_eq_eventMass Finset.univ fun a ha => (ha (Finset.mem_univ a)).elim).symm

theorem finset_sum_mono {f g : α → K} (A : Finset α)
    (h : ∀ a ∈ A, f a ≤ g a) : (∑ a ∈ A, f a) ≤ ∑ a ∈ A, g a := by
  classical
  induction A using Finset.induction_on with
  | empty => exact le_rfl
  | @insert a A ha ih =>
    simp only [Finset.sum_insert ha]
    exact OmegaSummationSemiring.add_mono (h a (Finset.mem_insert_self _ _))
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

theorem eventMass_mono {μ ν : Weight K α} (h : μ ≤ ν) (A : Finset α) :
    eventMass μ A ≤ eventMass ν A := finset_sum_mono A fun a _ => h a

theorem eventMass_mono_set (μ : Weight K α) {A B : Finset α} (h : A ⊆ B) :
    eventMass μ A ≤ eventMass μ B := by
  classical
  rw [← sum_indicator_finset, ← sum_indicator_finset]
  apply OmegaSummationSemiring.sum_mono
  intro a
  by_cases ha : a ∈ A
  · simp only [ha, h ha, ite_true]
    exact le_rfl
  · simp only [ha, ite_false]
    rw [OmegaSummationSemiring.zero_eq_bot]
    exact bot_le

theorem eventMass_le_mass (μ : Weight K α) (A : Finset α) : eventMass μ A ≤ mass μ := by
  classical
  rw [← sum_indicator_finset]
  apply OmegaSummationSemiring.sum_mono
  intro a
  by_cases ha : a ∈ A
  · simp only [ha, ite_true]
    exact le_rfl
  · simp only [ha, ite_false]
    rw [OmegaSummationSemiring.zero_eq_bot]
    exact bot_le

omit [CompleteLattice K] [SummationSemiring.{u} K] [OmegaSummationSemiring.{u} K] in
theorem eventMass_add (μ ν : Weight K α) (A : Finset α) :
    eventMass (μ + ν) A = eventMass μ A + eventMass ν A := Finset.sum_add_distrib

omit [CompleteLattice K] [SummationSemiring.{u} K] [OmegaSummationSemiring.{u} K] in
theorem eventMass_scale (r : K) (μ : Weight K α) (A : Finset α) :
    eventMass (scale r μ) A = r * eventMass μ A := by
  simp only [eventMass, scale, Finset.mul_sum]

end RelOL.Algebra.Weighted

/-!
## Observations of weighted outcomes

Pushforward transports each outcome through a deterministic observation while
preserving its weight.
-/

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
