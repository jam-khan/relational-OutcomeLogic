import Kuno.Word.Contracts
import Kuno.Word.Recycling
import Mathlib.Algebra.BigOperators.Fin

/-!
# Rules for finite draws

The continuation is explicit. It may inspect all public data, perform further
draws, fault or diverge. Every equation is local to one incoming history.
-/

namespace Kuno.Sampling.Draw
open RelOL RelOL.Prob
open scoped ENNReal
noncomputable section

variable {A B X : Type} {n m k : Nat}

theorem flat_fin (n : Nat) : Logic.flat (Fin n) = Kuno.uniform n := by
  funext i
  simp [Logic.flat, Kuno.uniform]

section

variable [DecidableEq A] (decode : Fin n → A × Nat) (size copies : A → Nat)
    (count : ∀ a i, (Finset.univ.filter (fun t => decode t = (a, i))).card =
      if i < size a then copies a else 0)
include count

/-- Factor a ticket into a public label and private offset. The hypothesis
counts preimages, including multiplicity and impossible labels. -/
theorem factor_point :
    ∀ a i, pushforward decode (Kuno.uniform n) (a, i) =
      if i < size a then (copies a : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ else 0 := by
  intro a i
  rw [pushforward, Weight.bind_apply, tsum_fintype]
  simp only [Weight.pure_apply, Kuno.uniform, mul_ite, mul_one, mul_zero, eq_comm (a := (a, i)),
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, count]
  split <;> simp

/-- Equal cell counts give conditional uniformity, with no division by the
probability of an unreachable label. -/
theorem factor :
    UniformState size (pushforward decode (Kuno.uniform n)) :=
  ⟨fun a => (copies a : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹, factor_point decode size copies count⟩

/-- Summing the cells recovers the exact mass of the public label. -/
theorem label_mass :
    ∀ a, pushforward (fun t => (decode t).1) (Kuno.uniform n) a =
      size a * ((copies a : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹) := by
  intro a
  rw [← pushforward_pushforward decode Prod.fst, pushforward_fst, margL,
    Algebra.ennreal_sum_eq_tsum]
  simp only [factor_point decode size copies count]
  rw [tsum_eq_sum (s := Finset.range (size a)) (by
    intro i hi
    rw [ite_eq_right (mt Finset.mem_range.mpr hi)])]
  rw [Finset.sum_congr rfl (g := fun _ => (copies a : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹)
    (fun i hi => ite_eq_left (Finset.mem_range.mp hi)), Finset.sum_const, nsmul_eq_mul,
    Finset.card_range]

end

/-- A conditionally uniform private coordinate can replace a redraw even
when the continuation reads the label and depends on the coordinate. -/
theorem reuse {size : A → Nat} {μ : Weight (A × Nat)} (h : UniformState size μ)
    (f : A × Nat → Weight X) :
    Weight.bind μ (fun z => Weight.bind (redraw size z) f) = Weight.bind μ f := by
  rw [← Weight.bind_assoc, redraw_eq_iff.mpr h]

/-- Independent coordinates can be drawn together and decoded by divRem. -/
theorem fuse (f : Fin (n * m) → Weight X) :
    Weight.bind (Kuno.uniform (n * m)) f =
      Weight.bind (Kuno.uniform n) fun i =>
        Weight.bind (Kuno.uniform m) fun j => f (finProdFinEquiv (i,j)) := by
  rw [← flat_fin, ← Logic.reindex finProdFinEquiv f, Logic.flat_product, flat_fin, flat_fin]

/-- Erasing a draw requires a positive bound and a continuation independent
of both the selected value and the cursor advance. -/
theorem drop (hn : 0 < n) (x : Weight X) :
    Weight.bind (Kuno.uniform n) (fun _ => x) = x :=
  Weight.bind_const_of_isProbability _ (uniform_prob hn) _

/-- Delay a draw until after a test. The untaken arm need not terminate. -/
theorem delay (hn : 0 < n) (P : Prop) [Decidable P] (skip : Weight X)
    (f : Fin n → Weight X) :
    Weight.bind (Kuno.uniform n) (fun i => if P then skip else f i) =
      if P then skip else Weight.bind (Kuno.uniform n) f := by
  by_cases p : P <;> simp only [p, ↓reduceIte]
  exact drop hn _

/-- Commute independent inputs. Their common continuation can depend on both. -/
theorem move (μ : Weight A) (ν : Weight B) (f : A → B → Weight X) :
    Weight.bind μ (fun a => Weight.bind ν (f a)) =
      Weight.bind ν (fun b => Weight.bind μ (fun a => f a b)) := by
  funext x
  simp only [Weight.bind_apply, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  exact tsum_congr fun b => tsum_congr fun a => mul_left_comm ..

/-- A saved rank can select a whole interval of a monotone table. Only
a block crossing a label boundary needs another draw. Apply this at each
public proposal separately, with its own positive rank count k. -/
theorem interval [PartialOrder A] [DecidableEq A]
    (hk : 0 < k) (hn : 0 < n) (label : Nat → A) (mono : Monotone label)
    (f : A → Weight X) :
    (Weight.bind (Kuno.uniform k) fun r =>
      if label (n * r.val / k) = label ((n * r.val + n - 1) / k)
      then f (label (n * r.val / k))
      else Weight.bind (Kuno.uniform n) fun v => f (label ((v.val + n * r.val) / k))) =
    Weight.bind (Kuno.uniform n) (fun v => f (label v.val)) := by
  let decode := fun z : Nat => f (label (z / k))
  calc
    _ = Weight.bind (Kuno.uniform (k * n)) (fun z => decode z.val) := by
      rw [fuse (n := k) (m := n)]
      apply congrArg (Weight.bind (Kuno.uniform k))
      funext r
      split
      next same =>
        symm
        refine Eq.trans ?_ (drop hn _)
        apply congrArg (Weight.bind (Kuno.uniform n))
        funext v
        change f (label ((v.val + n * r.val) / k)) = _
        apply congrArg f
        exact le_antisymm ((mono (Nat.div_le_div_right (by omega))).trans same.ge)
          (mono (Nat.div_le_div_right (by omega)))
      · rfl
    _ = Weight.bind (Kuno.uniform n) (fun v => f (label v.val)) := by
      rw [Nat.mul_comm k n, fuse]
      apply congrArg (Weight.bind (Kuno.uniform n))
      funext v
      refine Eq.trans ?_ (drop hk _)
      apply congrArg (Weight.bind (Kuno.uniform k))
      funext r
      change f (label ((r.val + k * v.val) / k)) = _
      rw [Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt r.isLt, Nat.zero_add]

/-- An exact balance equation for a direct prefix and an arbitrary fallback.
The sums are unnormalized. An empty fallback range imposes no conditions. -/
theorem residual (hk : 0 < k) {cut : Nat} (le : cut ≤ k)
    (direct fallback : Nat → Weight X) (target : Weight X) :
    (Weight.bind (Kuno.uniform k) fun t =>
      if t.val < cut then direct t.val else fallback (t.val - cut)) = target ↔
    ∀ x, (∑ i ∈ Finset.range cut, direct i x) +
      (∑ i ∈ Finset.range (k - cut), fallback i x) = k * target x := by
  have splitSum (x : X) :
      (∑ i ∈ Finset.range k, (if i < cut then direct i else fallback (i - cut)) x) =
        (∑ i ∈ Finset.range cut, direct i x) +
        (∑ i ∈ Finset.range (k - cut), fallback i x) := by
    conv_lhs => arg 1; rw [← Nat.add_sub_of_le le]
    rw [Finset.sum_range_add]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl ?_) (Finset.sum_congr rfl ?_)
    · intro i hi
      rw [ite_eq_left (Finset.mem_range.mp hi)]
    · intro i _
      rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
  rw [funext_iff]
  apply forall_congr'
  intro x
  rw [Weight.bind_apply, tsum_fintype]
  simp only [Kuno.uniform, ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun i => (if i < cut then direct i else fallback (i - cut)) x),
    splitSum]
  have nz : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast hk.ne'
  constructor
  · intro h
    rw [← h, ENNReal.mul_inv_cancel_left nz (ENNReal.natCast_ne_top _)]
  · intro h
    rw [h, ENNReal.inv_mul_cancel_left nz (ENNReal.natCast_ne_top _)]

/-- Solve one coordinate of the balance equation. Out of k equally likely
tickets, a commit to the label directly and b require a fallback. The target
has weight d out of D. No choice of fallback can repair an overfull label. -/
theorem fallback_iff {a b d D : Nat} (hb : 0 < b) (hD : 0 < D) (p : ℝ≥0∞) :
    (a : ℝ≥0∞) + b * p = k * ((d : ℝ≥0∞) / D) ↔
      D * a ≤ k * d ∧ p = ((k * d - D * a : Nat) : ℝ≥0∞) / (b * D : Nat) := by
  have nz : (D : ℝ≥0∞) ≠ 0 := by exact_mod_cast hD.ne'
  have nb : ((b * D : Nat) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.mul_pos hb hD).ne'
  have assoc : (k : ℝ≥0∞) * (d / (D : ℝ≥0∞)) = ((k * d : Nat) : ℝ≥0∞) / D := by
    simp only [div_eq_mul_inv, Nat.cast_mul, mul_assoc]
  rw [assoc,
    ENNReal.eq_div_iff nz (ENNReal.natCast_ne_top _),
    ENNReal.eq_div_iff nb (ENNReal.natCast_ne_top _), mul_add, ← mul_assoc,
    ← Nat.cast_mul, ← Nat.cast_mul, Nat.mul_comm D b]
  constructor
  · intro eq
    have le : D * a ≤ k * d := by
      exact_mod_cast (show ((D * a : Nat) : ℝ≥0∞) ≤ ((k * d : Nat) : ℝ≥0∞) by
        rw [← eq]
        exact le_self_add)
    refine ⟨le, (ENNReal.add_right_inj (a := ((D * a : Nat) : ℝ≥0∞))
      (ENNReal.natCast_ne_top _)).mp ?_⟩
    rw [eq, ← Nat.cast_add, Nat.add_sub_of_le le]
  · rintro ⟨le, eq⟩
    rw [eq, ← Nat.cast_add, Nat.add_sub_of_le le]

private theorem blocks (q : Nat) (f : Nat → ℝ≥0∞) :
    (∑ i ∈ Finset.range (m * q), f (i % m)) =
      q * ∑ i ∈ Finset.range m, f i := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Finset.mem_range.mp hi)]

/-- Spend a saved uniform rank on the next bound. Complete blocks answer
directly. Remaining ranks require a fresh draw, even when k is smaller than m. -/
theorem recycle (hk : 0 < k) (hm : 0 < m) (f : Nat → Weight X) :
    (Weight.bind (Kuno.uniform k) fun r =>
      if r.val < k - k % m then f (r.val % m)
      else Weight.bind (Kuno.uniform m) (fun j => f j.val)) =
    Weight.bind (Kuno.uniform m) (fun j => f j.val) := by
  let out := Weight.bind (Kuno.uniform m) (fun j => f j.val)
  apply (residual hk (Nat.sub_le k (k % m)) (fun r => f (r % m)) (fun _ => out) out).mpr
  intro x
  have sum : (∑ i ∈ Finset.range m, f i x) = m * out x := by
    unfold out
    rw [Weight.bind_apply, tsum_fintype]
    simp only [Kuno.uniform, ← Finset.mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun i => f i x),
      ENNReal.mul_inv_cancel_left (by exact_mod_cast hm.ne') (ENNReal.natCast_ne_top _)]
  have split := Nat.div_add_mod k m
  rw [show k - k % m = m * (k / m) by omega, blocks (k / m) (fun i => f i x),
    sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, ← add_mul]
  congr 1
  exact_mod_cast (show k / m * m + (k - m * (k / m)) = k by rw [Nat.mul_comm]; omega)

end
end Kuno.Sampling.Draw
