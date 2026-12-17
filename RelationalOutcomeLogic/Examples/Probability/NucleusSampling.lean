import RelationalOutcomeLogic.Prob.Retry
import RelationalOutcomeLogic.Tactics

/-!
# Sorting-free top-p sampling by dual-pivot rejection

Exact discrete analogue of the algorithm described by FlashInfer. A token
is eligible when the total mass of strictly heavier tokens is below p.
Ties at the boundary are included together. A pass samples from all weights
strictly above the current low pivot, with no upper truncation.
-/

namespace RelOL.Prob.NucleusSampling

open scoped ENNReal
noncomputable section
variable {α : Type} {q : Weight α} {p : ℝ≥0∞}

/-- Unnormalized proposal pool. -/
def above (q : Weight α) (z : ℝ≥0∞) := Weight.restrict q (fun x => z < q x)

def valid (q : Weight α) (p z : ℝ≥0∞) := Weight.mass (above q z) < p

/-- The reference nucleus before renormalization. -/
def nucleus (q : Weight α) (p : ℝ≥0∞) := Weight.restrict q (fun x => valid q p (q x))

private theorem valid_mono {a b : ℝ≥0∞} (ab : a ≤ b) (h : valid q p a) : valid q p b := by
  refine lt_of_le_of_lt (Weight.mass_mono ?_) h
  intro x
  by_cases hb : b < q x
  · simp [above, Weight.restrict, hb, ab.trans_lt hb]
  · simp [above, hb]

theorem above_zero (q : Weight α) : above q 0 = q := by
  funext x
  by_cases z : q x = 0
  · simp [above, Weight.restrict, z]
  · exact Weight.restrict_apply_pos (pos_of_ne_zero z)

/-- The heaviest excluded token witnesses a pool wholly inside the nucleus
whose mass is at least p. This works even if an entire tie group is kept. -/
theorem nucleus_mass [Finite α] (prob : Weight.IsProbability q) (hp : p ≤ 1) :
    p ≤ Weight.mass (nucleus q p) := by
  classical
  letI := Fintype.ofFinite α
  let tail := Finset.univ.filter fun x => ¬ valid q p (q x)
  by_cases ht : tail.Nonempty
  · obtain ⟨x, hx, max⟩ := tail.exists_max_image q ht
    have lower : p ≤ Weight.mass (above q (q x)) :=
      le_of_not_gt (Finset.mem_filter.mp hx).2
    apply lower.trans
    apply Weight.mass_mono
    intro y
    by_cases h : q x < q y
    · have hit : valid q p (q y) := by
        by_contra hy
        exact h.not_ge (max y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩))
      simp [above, nucleus, Weight.restrict, h, hit]
    · simp [above, h]
  · have all : nucleus q p = q := by
      funext x
      apply Weight.restrict_apply_pos
      exact Classical.byContradiction fun h => ht ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩⟩
    rw [all, prob]
    exact hp

/-- The threshold lies between an invalid lower and valid upper pivot. -/
structure Bracket (q : Weight α) (p : ℝ≥0∞) where
  low : ℝ≥0∞
  high : ℝ≥0∞
  reject : ¬ valid q p low
  accept : valid q p high

/-- Start at zero and the largest token probability. -/
def start [Fintype α] (prob : Weight.IsProbability q) (pos : 0 < p) (hp : p ≤ 1) :
    Bracket q p where
  low := 0
  high := Finset.univ.sup q
  reject := by rw [valid, above_zero, prob]; exact hp.not_gt
  accept := by
    have empty : above q (Finset.univ.sup q) = 0 := by
      funext x
      exact Weight.restrict_apply_neg (not_lt_of_ge (Finset.le_sup (Finset.mem_univ x)))
    rwa [valid, empty, Weight.mass_zero]

attribute [local instance] Classical.propDecidable

/-- On rejection, test the midpoint as a second pivot. The accepted case
of this total function is unused by the transition kernel. -/
def advance (s : Bracket q p) (x : α) : Bracket q p :=
  if hit : valid q p (q x) then s
  else
    let mid := (q x + s.high) / 2
    if ok : valid q p mid then ⟨q x, mid, hit, ok⟩
    else ⟨mid, s.high, ok, s.accept⟩

/-- One draw from the normalized live pool, followed by both pivot tests. -/
def step : Bracket q p ⊕ α → Weight (Bracket q p ⊕ α)
  | .inl s => Weight.bind (normalize (above q s.low)) fun x =>
      if valid q p (q x) then Weight.pure (.inr x) else Weight.pure (.inl (advance s x))
  | .inr x => Weight.pure (.inr x)

/-- The key invariant. Neither pivot update ever drops a nucleus token. -/
theorem retained (s : Bracket q p) :
    Weight.restrict (above q s.low) (fun x => valid q p (q x)) = nucleus q p := by
  funext x
  by_cases hx : valid q p (q x)
  · have lo : s.low < q x := lt_of_not_ge (fun h => s.reject (valid_mono h hx))
    simp [above, nucleus, Weight.restrict, hx, lo]
  · simp [nucleus, hx]

private theorem pool_bound (prob : Weight.IsProbability q) (s : Bracket q p) :
    Weight.mass (above q s.low) ≤ 1 :=
  (Weight.mass_mono (restrict_le q _)).trans_eq prob

theorem step_probability (prob : Weight.IsProbability q) (pos : 0 < p) :
    ∀ t : Bracket q p ⊕ α, Weight.IsProbability (step t) := by
  rintro (s|x)
  · have lo : p ≤ Weight.mass (above q s.low) := le_of_not_gt s.reject
    have hi := ne_top_of_le_ne_top ENNReal.one_ne_top (pool_bound prob s)
    apply (normalize_probability (pos.trans_le lo) hi).bind
    intro a
    split <;> exact Weight.isProbability_pure _
  · exact Weight.isProbability_pure _

/-- Discharge the adaptive rejection rule from the concrete kernel.
The retry kernel includes both branches of the midpoint test. -/
theorem trial (prob : Weight.IsProbability q) (s : Bracket q p) :
    Retry.Trial (nucleus q p) step s := by
  let μ := normalize (above q s.low)
  let r := Weight.restrict μ (fun x => ¬ valid q p (q x))
  refine ⟨pushforward (advance s) r, (Weight.mass (above q s.low))⁻¹, ?_, ?_⟩
  · simpa only [inv_one] using ENNReal.inv_le_inv.mpr (pool_bound prob s)
  · rw [step, Weight.bind_ite, add_comm, pushforward_pushforward]
    have kept : Weight.restrict μ (fun x => valid q p (q x)) =
        (Weight.mass (above q s.low))⁻¹ • nucleus q p := by
      unfold μ
      rw [normalize,
        Weight.restrict_smul, retained]
    rw [← kept]
    rfl

/-- Exact law, termination, and expected number of passes from any bracket. -/
theorem sampler [Finite α] (prob : Weight.IsProbability q) (pos : 0 < p) (hp : p ≤ 1)
    (s : Bracket q p) :
    Retry.run step s = normalize (nucleus q p) ∧
    Weight.IsProbability (loopSem Retry.pending step (.inl s)) ∧
    Retry.work step s ≤ (Weight.mass (nucleus q p))⁻¹ := by
  have fin : Weight.mass (nucleus q p) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((Weight.mass_mono (restrict_le q _)).trans_eq prob)
  exact Retry.adaptive (pos.trans_le (nucleus_mass prob hp)) fin
    (step_probability prob pos) (trial prob) s

/-- The left side pays for proposal passes. The ideal draw on the right
is an unpriced specification. The cost contract composes with later kernels. -/
theorem sampler_contract [Finite α] (prob : Weight.IsProbability q) (pos : 0 < p)
    (hp : p ≤ 1) :
    CostQuad (couple (fun _ _ => True) : RAssn (Bracket q p) Unit)
      ⟨Retry.run step, Retry.work step⟩
      ⟨fun _ => normalize (nucleus q p), fun _ => 0⟩ (couple Eq)
      (fun _ => p⁻¹) (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
  rol_vcg
  · exact fun s _ _ => (sampler prob pos hp s).1
  · intro s
    simp only [CostedKernel.wp, Weight.expectation_const, mul_zero, add_zero]
    exact (sampler prob pos hp s).2.2.trans (ENNReal.inv_le_inv.mpr (nucleus_mass prob hp))
  · intro _
    simp only [CostedKernel.wp, Weight.expectation_const, mul_zero, add_zero, le_refl]

/-! ## Safe finite unrolling -/

/-- On rejection the new low pivot excludes at least the sampled token. -/
theorem exclude (s : Bracket q p) (x : α) (miss : ¬ valid q p (q x)) :
    q x ≤ (advance s x).low := by
  have hi : q x ≤ s.high := le_of_not_gt fun h => miss (valid_mono h.le s.accept)
  have mid : q x ≤ (q x + s.high) / 2 := by
    calc
      _ = q x / 2 + q x / 2 := (ENNReal.add_halves _).symm
      _ ≤ q x / 2 + s.high / 2 := add_le_add le_rfl (ENNReal.div_le_div_right hi _)
      _ = _ := by simp only [div_eq_mul_inv, add_mul]
  unfold advance
  rw [dif_neg miss]
  dsimp only
  split
  · exact le_rfl
  · exact mid

def live [Fintype α] (s : Bracket q p) := Finset.univ.filter (fun x => s.low < q x)

def rank [Fintype α] : Bracket q p ⊕ α → ℕ
  | .inl s => (live s).card
  | .inr _ => 0

theorem progress [Fintype α] (s : Bracket q p ⊕ α) (h : Retry.pending s)
    (t : Bracket q p ⊕ α) (ht : t ∈ Weight.support (step s)) : rank t < rank s := by
  rcases s with s | a
  · rw [step, Weight.mem_support_bind_iff] at ht
    obtain ⟨x, hx, out⟩ := ht
    have member := (Weight.mem_support_smul_iff _ _ x).mp hx
    have aboveLow : s.low < q x := (Weight.mem_support_restrict_iff _ _ _ |>.mp member.2).2
    have liveX : x ∈ live s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, aboveLow⟩
    by_cases hit : valid q p (q x)
    · rw [if_pos hit, Weight.support_pure, Set.mem_singleton_iff] at out
      rw [out]
      exact Finset.card_pos.mpr ⟨x, liveX⟩
    · rw [if_neg hit, Weight.support_pure, Set.mem_singleton_iff] at out
      rw [out]
      have removed := exclude s x hit
      have sub : live (advance s x) ⊆ live s := by
        intro y hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (aboveLow.trans_le removed).trans (Finset.mem_filter.mp hy).2⟩
      exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset sub).mpr
        ⟨x, liveX, fun hx' => removed.not_gt (Finset.mem_filter.mp hx').2⟩)
  · exact h.elim

/-- At most one proposal per live token, plus one final guard test.
This deterministic cap costs no probability, even in the presence of ties. -/
theorem safe_cap [Fintype α] (s : Bracket q p) :
    loopIter Retry.pending step ((live s).card + 1) (.inl s) =
      loopSem Retry.pending step (.inl s) :=
  loopIter_eq_of_rank Retry.pending step rank progress _ _ (Nat.lt_succ_self _)

/-! ## A premature cap -/

/-- Return a fallback on the first rejection, with no second pass. -/
def onePass (q : Weight α) (p : ℝ≥0∞) (fallback : Weight α) :=
  Weight.bind q fun x => if valid q p (q x) then Weight.pure x else fallback

/-- Unfolding the actual first pass yields the proposed capped sampler. -/
theorem first_pass [Fintype α] (prob : Weight.IsProbability q) (pos : 0 < p)
    (hp : p ≤ 1) (fallback : Weight α) :
    Weight.bind (step (.inl (start prob pos hp))) (Sum.elim (fun _ => fallback) Weight.pure) =
      onePass q p fallback := by
  rw [step, Weight.bind_assoc]
  have pool : normalize (above q (start prob pos hp).low) = q := by
    change normalize (above q 0) = q
    rw [above_zero, normalize, prob, inv_one, one_smul]
  rw [pool, onePass]
  apply Weight.bind_congr_on_support
  intro x _
  by_cases h : valid q p (q x) <;> simp only [h, if_true, if_false, Weight.pure_bind,
    Sum.elim_inl, Sum.elim_inr]

/-- Falling back to a fresh reference sample preserves the exact distribution. -/
theorem fallback_repair (prob : Weight.IsProbability q) (p : ℝ≥0∞) :
    onePass q p (normalize (nucleus q p)) = normalize (nucleus q p) := by
  let A := fun x => valid q p (q x)
  have sum := congrArg Weight.mass (Weight.restrict_add_compl q A)
  rw [Weight.mass_add, prob] at sum
  have fin : Weight.mass (nucleus q p) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((Weight.mass_mono (restrict_le q _)).trans_eq prob)
  rw [onePass, Weight.bind_ite, Weight.bind_pure, Weight.bind_const]
  change nucleus q p + Weight.mass (Weight.restrict q (fun x => ¬ A x)) • _ = _
  calc
    _ = (Weight.mass (nucleus q p) + Weight.mass (Weight.restrict q (fun x => ¬ A x))) •
        normalize (nucleus q p) := by rw [add_smul, mass_smul_normalize fin]
    _ = _ := by rw [show Weight.mass (nucleus q p) + _ = 1 from sum, one_smul]

def demo : Weight (Option Bool)
  | none => 3/5
  | some false => 3/10
  | some true => 1/10

theorem demo_probability : Weight.IsProbability demo := by
  simp only [Weight.IsProbability, Weight.mass_eq_tsum, tsum_fintype, Fintype.sum_option,
    Fintype.sum_bool, demo]
  rol_num

private theorem demo_test :
    valid demo (4/5) (demo none) ∧ valid demo (4/5) (demo (some false)) ∧
      ¬ valid demo (4/5) (demo (some true)) := by
  have ab : (1/10 : ℝ≥0∞) < 3/10 := by rol_num
  have bc : (3/10 : ℝ≥0∞) < 3/5 := by rol_num
  have ac := ab.trans bc
  simp only [valid, above, Weight.mass_eq_tsum, tsum_fintype, Fintype.sum_option,
    Fintype.sum_bool, Weight.restrict, demo, ab, bc, ac, ab.not_gt, bc.not_gt, ac.not_gt,
    lt_self_iff_false, if_false, if_true, zero_add, add_zero, not_lt]
  exact ⟨by rol_num, by rol_num, by rol_num⟩

/-- Replacing a second pass by the modal token changes its probability
from 2/3 to 7/10, although both outputs are in the nucleus. -/
theorem premature_cap :
    Retry.run step (start demo_probability (show (0 : ℝ≥0∞) < 4/5 by rol_num)
      (by rol_num)) none = 2/3 ∧
    onePass demo (4/5) (Weight.pure none) none = 7/10 := by
  obtain ⟨a,b,c⟩ := demo_test
  rw [(sampler demo_probability (show (0 : ℝ≥0∞) < 4/5 by rol_num) (by rol_num) _).1]
  constructor
  · simp only [normalize, Pi.smul_apply, smul_eq_mul, nucleus, Weight.mass_eq_tsum,
      tsum_fintype, Fintype.sum_option, Fintype.sum_bool, Weight.restrict, a,b,c,
      if_true, if_false, zero_add]
    simp only [demo]
    rol_num
  · simp only [onePass, Weight.bind_apply, tsum_fintype, Fintype.sum_option, Fintype.sum_bool,
      a,b,c, if_true, if_false, Weight.pure_apply, reduceCtorEq, mul_one, mul_zero, add_zero]
    simp only [demo]
    rol_num

end
end RelOL.Prob.NucleusSampling
