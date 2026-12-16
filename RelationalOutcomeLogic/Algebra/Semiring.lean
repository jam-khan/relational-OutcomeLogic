import Mathlib.Algebra.Ring.Basic
import Mathlib.Order.FixedPoints

/-!
# Summation semirings

Scalars for weighted outcomes: semirings with sums over arbitrary index types,
and the order-continuity laws that loop semantics needs.
-/

universe u v

/-!
## Semirings with arbitrary nonnegative-style summation

A plain semiring does not provide infinite sums. `SummationSemiring` records the
extra summation laws needed for unrestricted discrete outcome weights. The laws
do not assume that multiplication commutes. Order and continuity for iteration
are separate requirements; this interface alone supplies sequencing and choice.
-/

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

end RelOL.Algebra

/-!
## Order and increasing limits for scalar weights

Infinite sequencing uses `SummationSemiring`; least-fixed-point loops additionally
need monotonicity and continuity along increasing sequences. These assumptions are
separate from idempotence, commutative multiplication, and exact support laws.
In particular, addition is not required to preserve arbitrary suprema.
-/

namespace RelOL.Algebra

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
