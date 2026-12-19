import RelationalOutcomeLogic.Examples.Probability.SpeculativeDecoding.Proof
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Speculative decoding round statistics

`survival p q i h` is the probability of accepting the first `i` proposals.
Each acceptance is conditioned on the history reached so far. The assertion
`countSpec` uses `finiteCases` to partition the acceptance count by its mass.
The remaining token budget clips both the accepted count and the bonus token.

The final section relates the packet sizes of a two-token run to its first
acceptance decision. This gives both an exact cost and the observer used by
the packet leak in `Faults`.
-/

namespace RelOL.Prob.Speculative

open scoped ENNReal

variable {α β : Type}

noncomputable section

namespace RoundLaw

/-! ## Acceptance counts -/

/-- Histories reached after `i` accepted proposals, with their weights. -/
def acceptedPrefix (p q : Model α) : ℕ → List α → Weight (List α)
  | 0, h => Weight.pure h
  | i + 1, h => Weight.bind (overlap (p h) (q h))
      (fun x => acceptedPrefix p q i (h ++ [x]))

/-- Probability that the first `i` proposals would all be accepted. -/
def survival (p q : Model α) (i : ℕ) (h : List α) : ℝ≥0∞ :=
  Weight.mass (acceptedPrefix p q i h)

/-- Probability of accepting `i` proposals and rejecting the next one. -/
def rejectionAt (p q : Model α) (i : ℕ) (h : List α) : ℝ≥0∞ :=
  Weight.expectation (acceptedPrefix p q i h) (fun h' => rejectionMass (p h') (q h'))

@[simp] theorem survival_zero (p q : Model α) (h : List α) : survival p q 0 h = 1 := by
  simp [survival, acceptedPrefix]

theorem survival_succ (p q : Model α) (i : ℕ) (h : List α) :
    survival p q (i + 1) h =
      Weight.expectation (overlap (p h) (q h)) (fun x => survival p q i (h ++ [x])) := by
  rw [survival, acceptedPrefix, Weight.mass_bind]
  rfl

@[simp] theorem rejectionAt_zero (p q : Model α) (h : List α) :
    rejectionAt p q 0 h = rejectionMass (p h) (q h) := by
  simp [rejectionAt, acceptedPrefix]

theorem rejectionAt_succ (p q : Model α) (i : ℕ) (h : List α) :
    rejectionAt p q (i + 1) h =
      Weight.expectation (overlap (p h) (q h)) (fun x => rejectionAt p q i (h ++ [x])) := by
  rw [rejectionAt, acceptedPrefix, Weight.expectation_bind]
  rfl

theorem acceptedPrefix_isSubprob (p q : Model α) (i : ℕ) (h : List α) :
    Weight.IsSubprob (acceptedPrefix p q i h) := by
  induction i generalizing h with
  | zero => exact Weight.isSubprob_pure h
  | succ i ih =>
    exact Weight.IsSubprob.bind (acceptanceMass_le_one (p h) (q h))
      (fun x => ih (h ++ [x]))

theorem survival_ne_top (p q : Model α) (i : ℕ) (h : List α) : survival p q i h ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (acceptedPrefix_isSubprob p q i h)

theorem acceptedPrefix_succ_right (p q : Model α) (i : ℕ) (h : List α) :
    acceptedPrefix p q (i + 1) h =
      Weight.bind (acceptedPrefix p q i h) (fun h' =>
        pushforward (fun x => h' ++ [x]) (overlap (p h') (q h'))) := by
  induction i generalizing h with
  | zero => simp only [acceptedPrefix, Weight.pure_bind, pushforward]
  | succ i ih =>
    simp only [acceptedPrefix, Weight.bind_assoc]
    apply congrArg (Weight.bind (overlap (p h) (q h)))
    funext x
    exact ih (h ++ [x])

/-- The acceptance probability is `a` at every history reached by accepting.
This is stronger than an average acceptance rate of `a`. -/
def ConstantConditionalOverlap (p q : Model α) (K : ℕ) (h : List α) (a : ℝ≥0∞) : Prop :=
  ∀ i < K, ∀ h' ∈ Weight.support (acceptedPrefix p q i h),
    acceptanceMass (p h') (q h') = a

theorem survival_eq_pow (p q : Model α) (K : ℕ) (h : List α) (a : ℝ≥0∞)
    (hc : ConstantConditionalOverlap p q K h a) (i : ℕ) (hi : i ≤ K) :
    survival p q i h = a ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [survival, acceptedPrefix_succ_right, Weight.mass_bind]
    simp only [mass_pushforward]
    change Weight.expectation _ (fun h' => acceptanceMass (p h') (q h')) = _
    rw [Weight.expectation_congr_on_support _ (hc i (by omega)), Weight.expectation_const]
    change survival p q i h * a = _
    rw [ih (by omega), pow_succ]

/-- Law of the acceptance count of a round of width `K`. -/
def counting (p q : Model α) : ℕ → List α → Weight ℕ
  | 0, _ => Weight.pure 0
  | K + 1, h =>
      Weight.bind (overlap (p h) (q h))
        (fun x => pushforward Nat.succ (counting p q K (h ++ [x]))) +
      rejectionMass (p h) (q h) • Weight.pure 0

@[simp] theorem counting_zero (p q : Model α) (K : ℕ) (h : List α) :
    counting p q (K + 1) h 0 = rejectionMass (p h) (q h) := by
  classical
  simp [counting, pushforward, Weight.bind, Weight.pure]

theorem counting_succ (p q : Model α) (K i : ℕ) (h : List α) :
    counting p q (K + 1) h (i + 1) =
      Weight.expectation (overlap (p h) (q h)) (fun x => counting p q K (h ++ [x]) i) := by
  classical
  simp [counting, pushforward, Weight.bind, Weight.pure, Weight.expectation, mul_ite]

/-- First rejection at position `i + 1`. -/
theorem counting_first_rejection (p q : Model α) (K i : ℕ) (hi : i < K) (h : List α) :
    counting p q K h i = rejectionAt p q i h := by
  induction K generalizing i h with
  | zero => omega
  | succ K ih =>
    cases i with
    | zero => simp
    | succ i =>
      rw [counting_succ, rejectionAt_succ]
      simp only [ih i (by omega)]

/-- The whole block is accepted. -/
theorem counting_all_accepted (p q : Model α) (K : ℕ) (h : List α) :
    counting p q K h K = survival p q K h := by
  induction K generalizing h with
  | zero => simp [counting, Weight.pure]
  | succ K ih => rw [counting_succ, survival_succ]; simp only [ih]

theorem counting_above (p q : Model α) (K i : ℕ) (hi : K < i) (h : List α) :
    counting p q K h i = 0 := by
  induction K generalizing i h with
  | zero => simp [counting, Weight.pure, Nat.ne_of_gt hi]
  | succ K ih =>
    cases i with
    | zero => omega
    | succ i =>
      rw [counting_succ]
      simp only [ih i (by omega), Weight.expectation_const_zero]

theorem counting_support_le (p q : Model α) (K i : ℕ) (h : List α)
    (hi : i ∈ Weight.support (counting p q K h)) : i ≤ K := by
  by_contra hgt
  exact hi (counting_above p q K i (by omega) h)

@[simp] theorem counting_mass (p q : Model α) (K : ℕ) (h : List α) :
    Weight.mass (counting p q K h) = 1 := by
  induction K generalizing h with
  | zero => exact Weight.isProbability_pure 0
  | succ K ih =>
    rw [counting, Weight.mass_add, Weight.mass_bind_of_isProbability, Weight.mass_smul,
      Weight.mass_pure, mul_one]
    · exact acceptance_add_rejection (p h) (q h)
    · intro x _
      simpa only [Weight.IsProbability, mass_pushforward] using ih (h ++ [x])

/-- Mass of count `i`: a first rejection, the full block, or nothing. -/
def branchMass (p q : Model α) (K : ℕ) (h : List α) (i : ℕ) : ℝ≥0∞ :=
  if i < K then rejectionAt p q i h else if i = K then survival p q K h else 0

theorem counting_eq_branchMass (p q : Model α) (K i : ℕ) (h : List α) :
    counting p q K h i = branchMass p q K h i := by
  rcases lt_trichotomy i K with hi | rfl | hi
  · simp [branchMass, hi, counting_first_rejection p q K i hi h]
  · simp [branchMass, counting_all_accepted]
  · have hn : ¬ i < K := by omega
    have he : i ≠ K := by omega
    rw [counting_above p q K i hi h, branchMass, ite_eq_right hn, ite_eq_right he]

/-- The count law as a finite sum of its cases. -/
theorem counting_decomposition (p q : Model α) (K : ℕ) (h : List α) :
    counting p q K h =
      ∑ i ∈ Finset.range (K + 1), branchMass p q K h i • Weight.pure i := by
  classical
  funext i
  rw [counting_eq_branchMass]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Weight.pure,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  by_cases hi : i < K + 1
  · simp only [Finset.mem_range, hi, ite_true]
  · simp only [Finset.mem_range, hi, ite_false]
    have hn : ¬ i < K := by omega
    have he : i ≠ K := by omega
    rw [branchMass, ite_eq_right hn, ite_eq_right he]

theorem branchMass_sum (p q : Model α) (K : ℕ) (h : List α) :
    (∑ i ∈ Finset.range (K + 1), branchMass p q K h i) = 1 := by
  have he : Weight.mass (counting p q K h) =
      ∑ i ∈ Finset.range (K + 1), counting p q K h i := by
    apply tsum_eq_sum
    intro i hi
    exact counting_above p q K i (by simp only [Finset.mem_range] at hi; omega) h
  simpa only [counting_eq_branchMass, counting_mass] using he.symm

/-- One case: both sides show count `i` with mass `m`. -/
def countBranch (i : ℕ) (m : ℝ≥0∞) : RAssn ℕ ℕ :=
  fun μ ν => couple (fun x y => x = i ∧ y = i) μ ν ∧ massEq m m μ ν

/-- All `K + 1` cases, zero-mass ones included. -/
def countSpec (p q : Model α) (K : ℕ) (h : List α) : RAssn ℕ ℕ :=
  finiteCases (fun i => countBranch i (branchMass p q K h i)) (K + 1)

/-- `countSpec` after observing the count through `f`. -/
def mappedCountSpec (p q : Model α) (K : ℕ) (h : List α) (f : ℕ → ℕ) : RAssn ℕ ℕ :=
  finiteCases (fun i => countBranch (f i) (branchMass p q K h i)) (K + 1)

theorem countSpec_counting (p q : Model α) (K : ℕ) (h : List α) :
    countSpec p q K h (counting p q K h) (counting p q K h) := by
  rw [counting_decomposition]
  refine finiteCases_intro _ (K + 1) _ _ (fun i _ => ⟨?_, ?_⟩)
  · exact (Coupled.pure (R := fun x y => x = i ∧ y = i) ⟨rfl, rfl⟩).smul _
  · simp [massEq, Weight.mass_smul]

theorem countSpec_mass_one (p q : Model α) (K : ℕ) (h : List α) :
    entail (countSpec p q K h) (massEq 1 1) := by
  have ht := finiteCases_massEq (P := fun i => countBranch i (branchMass p q K h i))
    (K + 1) (branchMass p q K h) (branchMass p q K h)
    (fun _ _ _ _ hb => hb.2)
  simpa only [branchMass_sum, countSpec] using ht

theorem countSpec_agreement (p q : Model α) (K : ℕ) (h : List α) :
    entail (countSpec p q K h) (couple Eq) := by
  apply finiteCases_couple
  intro i _ μ ν hb
  exact hb.1.mono (fun _ _ hxy => hxy.1.trans hxy.2.symm)

/-- Observing the count keeps every case apart, even when `f` merges counts. -/
theorem countSpec_map (p q : Model α) (K : ℕ) (h : List α) (f : ℕ → ℕ) :
    quadSem (pushforward f) (pushforward f) (countSpec p q K h)
      (mappedCountSpec p q K h f) := by
  apply quadSem_finiteCases _ _ (pushforward_zero f) (pushforward_zero f)
    (pushforward_add f) (pushforward_add f)
  intro i _ μ ν hb
  refine ⟨hb.1.pushforward f f (fun x y hxy =>
    ⟨congrArg f hxy.1, congrArg f hxy.2⟩), ?_⟩
  simpa only [massEq, mass_pushforward] using hb.2

/-- Expected count: the sum of the survival probabilities. -/
theorem counting_expected (p q : Model α) (K : ℕ) (h : List α) :
    Weight.expectation (counting p q K h) (fun i => (i : ℝ≥0∞)) =
      ∑ i ∈ Finset.range K, survival p q (i + 1) h := by
  induction K generalizing h with
  | zero => simp [counting]
  | succ K ih =>
    rw [counting, Weight.expectation_add, Weight.expectation_bind,
      Weight.expectation_smul, Weight.expectation_pure]
    simp only [Nat.cast_zero, mul_zero, add_zero, Weight.expectation_pushforward,
      Nat.cast_succ, Weight.expectation_add_cost, Weight.expectation_const,
      counting_mass, mul_one, ih]
    rw [Weight.expectation_finset_sum_cost]
    simp only [← survival_succ]
    rw [Finset.sum_range_succ']
    congr 1
    rw [survival_succ]
    simp only [survival_zero, Weight.expectation_const, mul_one]

/-! ## Accepted and emitted tokens under a budget -/

/-- Accepted and emitted counts of a round. -/
def stats (out : List α × RoundTrace) : ℕ × ℕ := (out.2.accepted, out.2.emitted)

theorem delayed_stats (p q : Model α) (n K : ℕ) (h : List α) (drafted accepted : ℕ) :
    pushforward stats
      (delayed p q (fun _ h' trace => Weight.pure (h', trace)) n h K drafted accepted) =
      pushforward (fun i => (accepted + i, accepted + min (i + 1) n))
        (counting p q (min K n) h) := by
  induction n generalizing K h accepted with
  | zero => simp [delayed, stats, RoundTrace.emitted, counting]
  | succ n ih =>
    cases K with
    | zero =>
      simp only [delayed, pushforward_bind, pushforward_pure, zero_min, counting]
      simp only [stats, RoundTrace.emitted, Bool.false_eq_true, ↓reduceIte,
        Nat.add_zero, Nat.zero_add, Nat.min_eq_left (Nat.succ_le_succ (Nat.zero_le n))]
      exact Weight.bind_const_of_isProbability _ (p h).normalized _
    | succ K =>
      rw [delayed, step_decomposition, Weight.add_bind, pushforward_add]
      simp only [bind_pushforward, ↓reduceIte, Bool.false_eq_true,
        pushforward_bind, pushforward_pure]
      rw [min_add_add_right, counting, pushforward_add, pushforward_bind,
        pushforward_smul, pushforward_pure]
      simp only [ih, pushforward_pushforward, Nat.add_zero, stats, RoundTrace.emitted,
        Bool.false_eq_true, ↓reduceIte, Nat.min_eq_left (Nat.succ_le_succ (Nat.zero_le n))]
      congr 1
      · apply congrArg (Weight.bind (overlap (p h) (q h)))
        funext x
        congr 1
        funext i
        apply Prod.ext <;> omega
      · exact Weight.bind_const _ _

/-- Joint law of the accepted and emitted counts of a round. -/
theorem round_stats (p q : Model α) (K n : ℕ) (h : List α) :
    pushforward stats (round p q K n h) =
      pushforward (fun i => (i, min (i + 1) n)) (counting p q (min K n) h) := by
  cases n with
  | zero => simp [round, stats, RoundTrace.emitted, counting]
  | succ n =>
    rw [round, buffered_eq_delayed, delayed_stats]
    simp only [Nat.zero_add]

theorem round_count (p q : Model α) (K n : ℕ) (h : List α) :
    pushforward (fun out : List α × RoundTrace => out.2.accepted) (round p q K n h) =
      counting p q (min K n) h := by
  have he := congrArg (pushforward Prod.fst) (round_stats p q K n h)
  simpa only [pushforward, Weight.bind_assoc, Weight.pure_bind, stats, Weight.bind_pure] using he

theorem round_emitted (p q : Model α) (K n : ℕ) (h : List α) :
    pushforward (fun out : List α × RoundTrace => out.2.emitted) (round p q K n h) =
      pushforward (fun i => min (i + 1) n) (counting p q (min K n) h) := by
  have he := congrArg (pushforward Prod.snd) (round_stats p q K n h)
  simpa only [pushforward_pushforward, stats] using he

theorem round_isProbability (p q : Model α) (K n : ℕ) (h : List α) :
    Weight.IsProbability (round p q K n h) := by
  have hm := congrArg Weight.mass (round_count p q K n h)
  simpa only [mass_pushforward, counting_mass, Weight.IsProbability] using hm

/-- The accepted count meets every case of `countSpec`. -/
theorem round_count_contract (p q : Model α) (K n : ℕ) (h : List α) :
    countSpec p q (min K n) h (counting p q (min K n) h)
      (pushforward (fun out : List α × RoundTrace => out.2.accepted) (round p q K n h)) := by
  rw [round_count]
  exact countSpec_counting p q (min K n) h

/-- The emitted count, by observing `countSpec`; clipping merges counts but
keeps the cases apart. -/
theorem round_emitted_contract (p q : Model α) (K n : ℕ) (h : List α) :
    mappedCountSpec p q (min K n) h (fun i => min (i + 1) n)
      (pushforward (fun i => min (i + 1) n) (counting p q (min K n) h))
      (pushforward (fun out : List α × RoundTrace => out.2.emitted) (round p q K n h)) := by
  have hc := countSpec_map p q (min K n) h (fun i => min (i + 1) n) _ _
    (round_count_contract p q K n h)
  simpa only [round_count, round_emitted] using hc

theorem expected_accepted (p q : Model α) (K n : ℕ) (h : List α) :
    Weight.expectation (round p q K n h) (fun out => (out.2.accepted : ℝ≥0∞)) =
      ∑ i ∈ Finset.range (min K n), survival p q (i + 1) h := by
  have he := congrArg (fun μ => Weight.expectation μ (fun i : ℕ => (i : ℝ≥0∞)))
    (round_count p q K n h)
  simp only [Weight.expectation_pushforward] at he
  rw [he]
  exact counting_expected p q (min K n) h

private theorem expectation_indicator (μ : Weight ℕ) (n : ℕ) :
    Weight.expectation μ (fun i => if i = n then 1 else 0) = μ n := by
  classical
  simp [Weight.expectation, mul_ite]

/-- With budget `n = K`, the last case uses the final slot and has no bonus. -/
private theorem counting_expected_at_budget (p q : Model α) (n : ℕ) (h : List α) :
    Weight.expectation (counting p q n h) (fun i => (min (i + 1) n : ℕ)) =
      ∑ i ∈ Finset.range n, survival p q i h := by
  have hs : Weight.expectation (counting p q n h)
      (fun i => ((min (i + 1) n : ℕ) : ℝ≥0∞) + if i = n then 1 else 0) =
      Weight.expectation (counting p q n h) (fun i => (i : ℝ≥0∞) + 1) := by
    apply Weight.expectation_congr_on_support
    intro i hi
    have hib := counting_support_le p q n i h hi
    by_cases he : i = n
    · subst i
      simp
    · have hil : i + 1 ≤ n := by omega
      simp only [he, ite_false, add_zero, Nat.min_eq_left hil, Nat.cast_add, Nat.cast_one]
  rw [Weight.expectation_add_cost, expectation_indicator, counting_all_accepted,
    Weight.expectation_add_cost, counting_expected, Weight.expectation_const, counting_mass,
    mul_one] at hs
  have hsum : (∑ i ∈ Finset.range n, survival p q (i + 1) h) + 1 =
      (∑ i ∈ Finset.range n, survival p q i h) + survival p q n h := by
    calc
      _ = ∑ i ∈ Finset.range (n + 1), survival p q i h := by
        rw [Finset.sum_range_succ']; simp only [survival_zero]
      _ = _ := Finset.sum_range_succ _ _
  rw [hsum] at hs
  exact (ENNReal.add_left_inj (survival_ne_top p q n h)).mp hs

/-- Expected emitted tokens: `min (K + 1) n` survival terms. -/
theorem expected_emitted (p q : Model α) (K n : ℕ) (h : List α) :
    Weight.expectation (round p q K n h) (fun out => (out.2.emitted : ℝ≥0∞)) =
      ∑ i ∈ Finset.range (min (K + 1) n), survival p q i h := by
  have he := congrArg (fun μ => Weight.expectation μ (fun i : ℕ => (i : ℝ≥0∞)))
    (round_emitted p q K n h)
  simp only [Weight.expectation_pushforward] at he
  rw [he]
  by_cases hkn : n ≤ K
  · rw [Nat.min_eq_right hkn, Nat.min_eq_right (by omega : n ≤ K + 1)]
    exact counting_expected_at_budget p q n h
  · have hkn' : K + 1 ≤ n := by omega
    rw [Nat.min_eq_left (by omega : K ≤ n), Nat.min_eq_left hkn']
    have he : Weight.expectation (counting p q K h) (fun i => ((min (i + 1) n : ℕ) : ℝ≥0∞)) =
        Weight.expectation (counting p q K h) (fun i => (i : ℝ≥0∞) + 1) := by
      apply Weight.expectation_congr_on_support
      intro i hi
      have hib := counting_support_le p q K i h hi
      simp only [Nat.min_eq_left (by omega : i + 1 ≤ n), Nat.cast_add, Nat.cast_one]
    rw [he, Weight.expectation_add_cost, counting_expected, Weight.expectation_const,
      counting_mass, mul_one, Finset.sum_range_succ']
    simp only [survival_zero]

theorem expected_emitted_geometric_sum (p q : Model α) (K n : ℕ) (h : List α)
    (a : ℝ≥0∞) (hc : ConstantConditionalOverlap p q K h a) :
    Weight.expectation (round p q K n h) (fun out => (out.2.emitted : ℝ≥0∞)) =
      ∑ i ∈ Finset.range (min (K + 1) n), a ^ i := by
  rw [expected_emitted]
  apply Finset.sum_congr rfl
  intro i hi
  apply survival_eq_pow p q K h a hc
  simp only [Finset.mem_range] at hi
  omega

theorem expected_emitted_rate_one (p q : Model α) (K n : ℕ) (h : List α)
    (hc : ConstantConditionalOverlap p q K h 1) :
    Weight.expectation (round p q K n h) (fun out => (out.2.emitted : ℝ≥0∞)) =
      (min (K + 1) n : ℕ) := by
  rw [expected_emitted_geometric_sum p q K n h 1 hc]
  simp

private theorem ennreal_geometric_sum {a : ℝ≥0∞} (ha : a < 1) (n : ℕ) :
    (∑ i ∈ Finset.range n, a ^ i) = (1 - a ^ n) / (1 - a) := by
  lift a to NNReal using (ne_top_of_le_ne_top ENNReal.one_ne_top ha.le) with a
  have ha' : a < 1 := by exact_mod_cast ha
  have he := congrArg (fun x : NNReal => (x : ℝ≥0∞)) (geom_sum_of_lt_one ha' n)
  simpa only [ENNReal.ofNNReal_finsetSum, ENNReal.coe_pow,
    ENNReal.coe_div (ne_of_gt (tsub_pos_of_lt ha')), ENNReal.coe_sub, ENNReal.coe_one] using he

/-- The geometric formula, under a constant conditional acceptance rate. -/
theorem expected_emitted_geometric (p q : Model α) (K n : ℕ) (h : List α) (a : ℝ≥0∞)
    (hc : ConstantConditionalOverlap p q K h a) (ha : a < 1) :
    Weight.expectation (round p q K n h) (fun out => (out.2.emitted : ℝ≥0∞)) =
      (1 - a ^ min (K + 1) n) / (1 - a) := by
  rw [expected_emitted_geometric_sum p q K n h a hc]
  exact ennreal_geometric_sum ha _

end RoundLaw

/-! ## Packet sizes and work in a two-token run -/

theorem Accounted.packets_one {width : List α → ℕ → ℕ} {result : Run α}
    (ha : Accounted width 1 result) : result.packets = [1] := by
  have he := ha.emitted
  have hl := ha.rounds_le
  simp only [Run.emittedTokens, Run.targetCalls] at he hl
  simp only [Run.packets]
  match hr : result.rounds, he, hl with
  | [], he, _ => simp at he
  | [t], he, _ => simpa using he
  | _ :: _ :: _, _, hl => simp at hl

private theorem packets_prepend_one (width : List α → ℕ → ℕ) (trace : RoundTrace)
    (μ : Weight (Run α)) (hμ : Weight.IsProbability μ)
    (ha : ∀ result ∈ Weight.support μ, Accounted width 1 result) :
    pushforward Run.packets (pushforward (Run.prepend trace) μ) =
      Weight.pure [trace.emitted, 1] := by
  rw [pushforward_pushforward]
  trans Weight.bind μ (fun _ => Weight.pure [trace.emitted, 1])
  · apply Weight.bind_congr_on_support
    intro result hr
    have := (ha result hr).packets_one
    simp only [Run.packets, Run.prepend, List.map_cons] at this ⊢
    rw [this]
  · exact Weight.bind_const_of_isProbability μ hμ _

/-- Packets of a two-token run of width one: `[2]` after an acceptance, `[1, 1]`
after a rejection. -/
theorem two_token_packets (p q : Model α) (h : List α) :
    pushforward Run.packets (run p q (fixedWidth 1) 2 h) =
      pushforward (fun v : Bool × α => if v.1 then [2] else [1, 1]) (step (p h) (q h)) := by
  rw [run, decode]
  simp only [fixedWidth, Nat.min_eq_left (by omega : 1 ≤ 2)]
  rw [buffered_eq_delayed]
  simp only [delayed]
  rw [pushforward_bind]
  change Weight.bind (step (p h) (q h)) _ = Weight.bind (step (p h) (q h)) _
  congr 1
  funext v
  rcases v with ⟨b, x⟩
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    rw [packets_prepend_one (fixedWidth 1) _ _ (decode_isProbability p q _ 1 1 le_rfl _)
      (fun result hr => decode_accounted p q _ 1 1 le_rfl _ result hr)]
    rfl
  · simp only [ite_true]
    rw [pushforward_bind]
    simp only [decode, pushforward_pure, Run.packets, Run.prepend, List.map_cons,
      List.map_nil]
    exact Weight.bind_const_of_isProbability _ (p _).normalized _

/-- Expected rounds of a two-token run: one, plus one per rejection. -/
theorem expected_two_token_calls (p q : Model α) (h : List α) :
    Weight.expectation (run p q (fixedWidth 1) 2 h)
      (fun result => (result.targetCalls : ℝ≥0∞)) =
        1 + rejectionMass (p h) (q h) := by
  have ho := congrArg (fun μ => Weight.expectation μ (fun l : List ℕ => (l.length : ℝ≥0∞)))
    (two_token_packets p q h)
  simp only [Weight.expectation_pushforward, Run.packets, List.length_map] at ho
  change Weight.expectation _ (fun result : Run α => (result.rounds.length : ℝ≥0∞)) = _
  rw [ho]
  unfold Weight.expectation
  rw [tsum_prod']
  simp only [tsum_bool, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_one, step_apply_true, step_apply_false, mul_one,
    ENNReal.tsum_mul_right]
  change rejectionMass (p h) (q h) * 2 + acceptanceMass (p h) (q h) = _
  calc
    _ = (acceptanceMass (p h) (q h) + rejectionMass (p h) (q h)) +
        rejectionMass (p h) (q h) := by ring
    _ = _ := by rw [acceptance_add_rejection]

end

end RelOL.Prob.Speculative
