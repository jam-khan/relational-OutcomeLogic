import Kuno.Finite

/-!
# Exact speculative sampling

A proposal ticket is a pair (x,u) with u < q x. All such pairs are equally
likely. The independent recovery ticket v indexes concatenated intervals of
positive target surplus. If there is no surplus, give v a single dummy value.
-/

namespace Kuno.Speculative

open Finset

variable {q p : ℕ → ℕ} {n x y u v : ℕ}

/-- Total excess of the first histogram over the second on the first n tokens. -/
def excess (p q : ℕ → ℕ) (n : ℕ) : ℕ := ∑ x ∈ range n, (p x - q x)

/-- Width of the independent recovery draw, including the degenerate case. -/
def width (q p : ℕ → ℕ) (n : ℕ) := max 1 (excess p q n)

theorem excess_succ : excess p q (n + 1) = excess p q n + (p n - q n) :=
  sum_range_succ _ _

theorem excess_mono (p q : ℕ → ℕ) : Monotone (excess p q) :=
  monotone_nat_of_le_succ fun i => by rw [excess_succ]; omega

/-- Each rejected proposal ticket funds one unit of recovery mass. -/
theorem balance (h : ∑ i ∈ range n, q i = ∑ i ∈ range n, p i) :
    excess q p n = excess p q n := by
  have eq : ∑ i ∈ range n, (q i + (p i - q i)) = ∑ i ∈ range n, (p i + (q i - p i)) :=
    sum_congr rfl fun i _ => by omega
  rw [sum_add_distrib, sum_add_distrib, h] at eq
  exact (Nat.add_left_cancel eq).symm

/-- Inverse CDF on the positive part of p − q, valid for v < excess p q n. -/
def select (p q : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, v => if v < excess p q n then select p q n v else n

theorem select_interval (hv : v < excess p q n) :
    let i := select p q n v
    i < n ∧ excess p q i ≤ v ∧ v < excess p q (i + 1) := by
  induction n with
  | zero => simp [excess] at hv
  | succ n ih =>
    rw [select]
    split
    · rename_i h
      exact ⟨Nat.lt_succ_of_lt (ih h).1, (ih h).2⟩
    · exact ⟨Nat.lt_succ_self _, by omega, hv⟩

private theorem select_count (hy : y < n) :
    (∑ v ∈ range (excess p q n), if select p q n v = y then 1 else 0) = p y - q y := by
  have eq : {v ∈ range (excess p q n) | select p q n v = y} =
      Ico (excess p q y) (excess p q (y + 1)) := by
    ext v
    simp only [mem_filter, mem_range, mem_Ico]
    constructor
    · rintro ⟨hv, rfl⟩
      exact (select_interval hv).2
    · rintro ⟨lo, hi⟩
      have hv := hi.trans_le (excess_mono p q hy)
      refine ⟨hv, ?_⟩
      obtain ⟨_, a, b⟩ := select_interval hv
      apply le_antisymm
      · exact le_of_not_gt fun h => hi.not_ge ((excess_mono p q h).trans a)
      · exact le_of_not_gt fun h => b.not_ge ((excess_mono p q h).trans lo)
  rw [sum_boole, eq, Nat.card_Ico, excess_succ]
  simp

/-- Public token, forgetting whether the draft was accepted. -/
def token (q p : ℕ → ℕ) (n x u v : ℕ) : ℕ :=
  if u < p x then x else select p q n v

private theorem proposal_count (q p : ℕ → ℕ) (n x y : ℕ) :
    (∑ u ∈ range (q x), ∑ v ∈ range (width q p n),
      if token q p n x u v = y then 1 else 0) =
    (if x = y then min (q x) (p x) * width q p n else 0) +
    (q x - p x) * ∑ v ∈ range (width q p n), if select p q n v = y then 1 else 0 := by
  have small : {u ∈ range (q x) | u < p x} = range (min (q x) (p x)) := by
    ext u
    simp [lt_min_iff]
  have large : {u ∈ range (q x) | ¬u < p x} = Ico (p x) (q x) := by
    ext u
    simp [and_comm]
  have term (u v : ℕ) : (if token q p n x u v = y then 1 else 0) =
      (if u < p x then (if x = y then 1 else 0) else
        (if select p q n v = y then 1 else 0)) := by
    by_cases h : u < p x <;> simp [token, h]
  simp_rw [term, sum_ite_irrel]
  rw [sum_ite (p := fun u => u < p x), small, large]
  simp

/-- Every target token has exactly its specified multiplicity times the common
recovery width among all equally likely input triples. -/
theorem token_count (h : ∑ i ∈ range n, q i = ∑ i ∈ range n, p i) (hy : y < n) :
    (∑ x ∈ range n, ∑ u ∈ range (q x), ∑ v ∈ range (width q p n),
      if token q p n x u v = y then 1 else 0) = p y * width q p n := by
  simp_rw [proposal_count]
  rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_range.mpr hy), ← sum_mul]
  change _ + excess q p n * _ = _
  rw [balance h]
  have end_le := excess_mono p q (show y + 1 ≤ n from hy)
  rw [excess_succ] at end_le
  by_cases zero : excess p q n = 0
  · rw [zero, zero_mul, add_zero, min_eq_right (by omega)]
  · have eq : width q p n = excess p q n := max_eq_right (by omega)
    rw [eq, select_count hy, mul_comm _ (p y - q y), ← add_mul]
    congr 1
    omega

private theorem reuse_proposal (q p : ℕ → ℕ) (n x y : ℕ)
    (covers : p x < q x → q x - p x = excess p q n) :
    (∑ u ∈ range (q x), if token q p n x u (u - p x) = y then 1 else 0) * width q p n =
    ∑ u ∈ range (q x), ∑ v ∈ range (width q p n),
      if token q p n x u v = y then 1 else 0 := by
  let f := fun u => if token q p n x u (u - p x) = y then 1 else 0
  have keep (k : ℕ) (hk : k ≤ p x) : (∑ u ∈ range k, f u) = if x = y then k else 0 := by
    have eq : ∀ u ∈ range k, f u = if x = y then 1 else 0 :=
      fun u hu => by simp [f, token, (mem_range.mp hu).trans_le hk]
    rw [sum_congr rfl eq]
    simp
  rw [proposal_count]
  change (∑ u ∈ range (q x), f u) * width q p n = _
  by_cases pos : p x < q x
  · have size : q x - p x = width q p n := by
      rw [width, ← covers pos]
      omega
    have split : (∑ u ∈ range (q x), f u) = (∑ u ∈ range (p x), f u) +
        ∑ v ∈ range (width q p n), if select p q n v = y then 1 else 0 := by
      conv_lhs => rw [show q x = p x + width q p n by omega]
      rw [sum_range_add]
      congr 1
      apply sum_congr rfl
      intro i _
      simp [f, token]
    rw [split, keep _ le_rfl, size, min_eq_right pos.le, add_mul,
      mul_comm (∑ v ∈ range (width q p n), if select p q n v = y then 1 else (0 : ℕ))]
    simp
  · rw [keep _ (by omega), min_eq_left (by omega), Nat.sub_eq_zero_of_le (by omega)]
    simp

/-- If every possible rejection spans the whole recovery range, indexing it
by the decision offset eliminates the independent recovery ticket. Each token
then occurs exactly p[y] times among the equally likely proposal tickets. -/
theorem reuse_count (h : ∑ i ∈ range n, q i = ∑ i ∈ range n, p i)
    (covers : ∀ x < n, p x < q x → q x - p x = excess p q n) (hy : y < n) :
    (∑ x ∈ range n, ∑ u ∈ range (q x),
      if token q p n x u (u - p x) = y then 1 else 0) = p y := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < width q p n by unfold width; omega)
  rw [← token_count h hy, sum_mul]
  exact sum_congr rfl fun x hx => reuse_proposal q p n x y (covers x (mem_range.mp hx))

/-- Triples in the finite experiment. Each proposal x occurs q x times for
each recovery ticket. -/
abbrev Ticket (q p : ℕ → ℕ) (n : ℕ) :=
  Σ x : Fin n, Fin (q x) × Fin (width q p n)

theorem rejected (h : ∑ i ∈ range n, q i = ∑ i ∈ range n, p i)
    (hx : x < n) (hu : u < q x) (no : ¬u < p x) : width q p n = excess p q n := by
  have le := excess_mono q p (show x + 1 ≤ n from hx)
  rw [excess_succ, balance h] at le
  exact max_eq_right (by omega)

/-- The token observed on a legal triple belongs to the vocabulary. -/
def report (h : ∑ i ∈ range n, q i = ∑ i ∈ range n, p i) (t : Ticket q p n) : Fin n :=
  ⟨token q p n t.1 t.2.1 t.2.2, by
    unfold token
    split
    · exact t.1.isLt
    · rename_i no
      have hv := t.2.2.isLt.trans_eq (rejected h t.1.isLt t.2.1.isLt no)
      exact (select_interval hv).1⟩

private theorem card_report (h : ∑ i ∈ range n, q i = ∑ i ∈ range n, p i) (y : Fin n) :
    #{t : Ticket q p n | report h t = y} = p y * width q p n := by
  rw [card_filter, Fintype.sum_sigma]
  simp only [Fintype.sum_prod_type, Fin.ext_iff, report]
  rw [← token_count h y.isLt, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro u _
  rw [← Fin.sum_univ_eq_sum_range]

open RelOL RelOL.Prob
open scoped ENNReal

/-- Under the uniform law on triples, the public token has the normalized
target law for positive total mass. -/
theorem law (h : ∑ i ∈ range n, q i = ∑ i ∈ range n, p i) :
    pushforward (report h) (fun _ => (Fintype.card (Ticket q p n) : ℝ≥0∞)⁻¹) =
      fun y : Fin n => (p y : ℝ≥0∞) / ↑(∑ i ∈ range n, p i) := by
  have card : Fintype.card (Ticket q p n) = (∑ i ∈ range n, p i) * width q p n := by
    simp only [Ticket, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
    rw [← sum_mul, Fin.sum_univ_eq_sum_range, h]
  funext y
  rw [pushforward_apply, Weight.mass_eq_tsum, tsum_fintype]
  simp only [Weight.restrict, ← sum_filter, sum_const, nsmul_eq_mul, card, card_report h,
    Nat.cast_mul, ← div_eq_mul_inv]
  exact ENNReal.mul_div_mul_right _ _ (by simp [width]) (by simp)

end Kuno.Speculative
