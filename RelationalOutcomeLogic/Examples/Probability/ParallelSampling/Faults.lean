import RelationalOutcomeLogic.Examples.Probability.ParallelSampling.Spec
import RelationalOutcomeLogic.Prob.Approximate
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Finiteness

/-!
# Parallel sampling: faults

Three modeled mutations of the collector, each refuted by a certificate against
the population law the contract demands. They are mutations, not reported bugs.

* Completion order: commit the first job to finish instead of the oldest.
* Duplicate delivery: sometimes reuse the first result as the second.
* Stale versions: reuse a sample drawn under an old law.

Each faulty law has the right support and total mass. Only the quantitative
certificate tells it apart from the reference. For duplicate delivery we
also bound the error of every event and exhibit an event attaining the bound.
-/

namespace RelOL.Prob.ParallelSampling

open scoped ENNReal

noncomputable section

/-- A biased coin. Callers assume `θ ≤ 1`. -/
def coin (θ : ℝ≥0∞) : Weight Bool := fun b => if b then θ else 1 - θ

@[simp] theorem coin_false (θ : ℝ≥0∞) : coin θ false = 1 - θ := rfl
@[simp] theorem coin_true (θ : ℝ≥0∞) : coin θ true = θ := rfl

theorem coin_probability {θ : ℝ≥0∞} (hθ : θ ≤ 1) : Weight.IsProbability (coin θ) := by
  change (∑' b, coin θ b) = 1
  simp only [tsum_bool, coin_true, coin_false]
  exact tsub_add_cancel_of_le hθ

/-- One-element populations. -/
def single (μ : Weight Bool) : Weight (List Bool) := pushforward (fun b => [b]) μ

theorem single_apply (μ : Weight Bool) (b : Bool) : single μ [b] = μ b := by
  cases b <;> simp [single, pushforward, Weight.bind, Weight.pure]

/-- A deficit at `[b]` refutes equality of one-element population laws. -/
def singleDeficit {μ ν : Weight Bool} (b : Bool) (h : ν b < μ b) :
    BugCert (sampler (single μ)) (sampler (single ν)) Eq where
  s₀ := ()
  s₀' := ()
  deficit := by
    simp only [sampler, Weight.pure_bind]
    exact {
      left := {[b]}
      right := {[b]}
      cover := by intro a ha c hac; simpa only [← hac] using ha
      deficit := by simpa only [Weight.eventMass, Finset.sum_singleton, single_apply] using h }

/-! ## Completion-order commitment

Every job is accepted. A `true` job takes one tick and a `false` job two, so the
first job to finish is `true` as soon as any is. The mutant launches `P` jobs and
commits the first to finish. The ordered collector commits the oldest, whose value
is a fresh coin (`Case.ordered_race`). -/

/-- The race's jobs: always accepted, faster when `true`. -/
def raceJob (b : Bool) : Job Bool := ⟨b, true, if b then 0 else 1⟩

/-- The race's job law. -/
def raceLaw (θ : ℝ≥0∞) : Weight (Job Bool) := pushforward raceJob (coin θ)

/-- The first job to finish, ties to the oldest. The empty batch's sentinel is slow. -/
def earliest : List (Job Bool) → Job Bool
  | [] => raceJob false
  | j :: js => if j.ticks ≤ (earliest js).ticks then j else earliest js

theorem earliest_race (bs : List Bool) : earliest (bs.map raceJob) = raceJob (bs.any id) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, earliest, ih, List.any_cons]
    cases b <;> cases bs.any id <;> simp [raceJob]

/-- The mutant's committed value among `P` launched jobs. -/
def completionRace (θ : ℝ≥0∞) (P : Nat) : Weight Bool :=
  pushforward (fun bs => (earliest (bs.map raceJob)).value) (iid (coin θ) P)

theorem completionRace_false (θ : ℝ≥0∞) (P : Nat) :
    completionRace θ P false = (1 - θ) ^ P := by
  simp only [completionRace, earliest_race, raceJob]
  induction P with
  | zero => simp [iid, Weight.pure]
  | succ P ih =>
    set X := pushforward (fun bs : List Bool => bs.any id) (iid (coin θ) P)
    have h : pushforward (fun bs : List Bool => bs.any id) (iid (coin θ) (P + 1)) =
        Weight.bind (coin θ) fun a => pushforward (fun c => a || c) X := by
      simp only [X, iid, pushforward, Weight.bind_assoc, Weight.pure_bind, List.any_cons, id]
    have hT : pushforward (fun c => true || c) X false = 0 := by
      simp [pushforward, Weight.pure]
    have hF : pushforward (fun c => false || c) X false = X false := by
      simp only [Bool.false_or, pushforward]
      rw [show (fun c : Bool => Weight.pure c) = Weight.pure from rfl, Weight.bind_pure]
    rw [h, Weight.bind_apply, tsum_bool, hT, hF, ih, coin_false, coin_true, mul_zero,
      add_zero, pow_succ, mul_comm]

private theorem pow_lt_self {x : ℝ≥0∞} (h₀ : 0 < x) (h₁ : x < 1) {P : Nat} (hP : 1 < P) :
    x ^ P < x := by
  have hf : x ≠ ∞ := ne_top_of_lt (h₁.trans ENNReal.one_lt_top)
  have h₀' : 0 < x.toNNReal := by
    simpa using (ENNReal.toNNReal_lt_toNNReal ENNReal.zero_ne_top hf).2 h₀
  have h₁' : x.toNNReal < 1 := by
    simpa using (ENNReal.toNNReal_lt_toNNReal hf ENNReal.one_ne_top).2 h₁
  apply (ENNReal.toNNReal_lt_toNNReal (ENNReal.pow_ne_top hf) hf).1
  simpa only [ENNReal.toNNReal_pow] using pow_lt_self_of_lt_one₀ h₀' h₁' hP

/-- With two or more contenders the slow value loses mass. -/
theorem completionRace_deficit {θ : ℝ≥0∞} (h₀ : 0 < θ) (h₁ : θ < 1) {P : Nat} (hP : 1 < P) :
    completionRace θ P false < coin θ false := by
  rw [completionRace_false, coin_false]
  exact pow_lt_self (tsub_pos_iff_lt.mpr h₁)
    (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero h₀.ne') hP

/-- Completion order breaks the population contract. -/
theorem completionRace_refuted {θ : ℝ≥0∞} (h₀ : 0 < θ) (h₁ : θ < 1) {P : Nat}
    (hP : 1 < P) :
    ¬ quadSem (sampler (single (coin θ))) (sampler (single (completionRace θ P)))
      (exactly (Weight.pure ()) (Weight.pure ())) (couple Eq) :=
  (singleDeficit false (completionRace_deficit h₀ h₁ hP)).refutes (exactly_self _ _)

/-! ## Duplicate delivery

The mutant draws the first value, then with probability `δ` delivers it again as the
second. Both marginals keep the coin's law, but at `θ = δ = 1/2` the mixed pair loses
half its mass: the population is no longer independent. -/

/-- Two independent results. -/
def independentPair (θ : ℝ≥0∞) : Weight (Bool × Bool) :=
  Weight.bind (coin θ) fun a => pushforward (fun b => (a, b)) (coin θ)

/-- The second result duplicates the first with probability `δ`. -/
def duplicatePair (θ δ : ℝ≥0∞) : Weight (Bool × Bool) :=
  Weight.bind (coin θ) fun a => Weight.bind (coin δ) fun reuse =>
    if reuse then Weight.pure (a, a) else pushforward (fun b => (a, b)) (coin θ)

theorem independentPair_apply (θ : ℝ≥0∞) (a b : Bool) :
    independentPair θ (a, b) = coin θ a * coin θ b := by
  cases a <;> cases b <;> simp [independentPair, pushforward, Weight.bind, Weight.pure]

theorem duplicatePair_apply (θ δ : ℝ≥0∞) (a b : Bool) :
    duplicatePair θ δ (a, b) = coin θ a * ((1 - δ) * coin θ b + if a = b then δ else 0) := by
  cases a <;> cases b <;> simp [duplicatePair, pushforward, Weight.bind, Weight.pure, add_comm]

theorem independentPair_snd {θ : ℝ≥0∞} (hθ : θ ≤ 1) :
    pushforward Prod.snd (independentPair θ) = coin θ := by
  simp only [independentPair, pushforward, Weight.bind_assoc, Weight.pure_bind,
    Weight.bind_pure, Weight.bind_const_of_isProbability _ (coin_probability hθ)]

/-- Duplication keeps both marginals. -/
theorem duplicatePair_marginals {θ δ : ℝ≥0∞} (hθ : θ ≤ 1) (hδ : δ ≤ 1) :
    pushforward Prod.fst (duplicatePair θ δ) = coin θ ∧
      pushforward Prod.snd (duplicatePair θ δ) = coin θ := by
  constructor
  · rw [duplicatePair, pushforward_bind]
    have hinner (a : Bool) : pushforward Prod.fst (Weight.bind (coin δ) fun reuse =>
        if reuse then Weight.pure (a, a) else pushforward (fun b => (a, b)) (coin θ)) =
          Weight.pure a := by
      rw [pushforward_bind]
      have hb (reuse : Bool) : pushforward Prod.fst
          (if reuse then Weight.pure (a, a) else pushforward (fun b => (a, b)) (coin θ)) =
            Weight.pure a := by
        cases reuse with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, pushforward, Weight.bind_assoc,
            Weight.pure_bind]
          exact Weight.bind_const_of_isProbability _ (coin_probability hθ) _
        | true => simp
      simp only [hb, Weight.bind_const_of_isProbability _ (coin_probability hδ)]
    simp only [hinner, Weight.bind_pure]
  · rw [duplicatePair, Weight.bind_comm, pushforward_bind]
    have hinner (reuse : Bool) : pushforward Prod.snd (Weight.bind (coin θ) fun a =>
        if reuse then Weight.pure (a, a) else pushforward (fun b => (a, b)) (coin θ)) =
          coin θ := by
      cases reuse with
      | false => exact independentPair_snd hθ
      | true => simp [pushforward, Weight.bind_assoc, Weight.pure_bind, Weight.bind_pure]
    simp only [hinner, Weight.bind_const_of_isProbability _ (coin_probability hδ)]

/-- Reusing the first result changes the population only when the two
fresh values differ. This is the probability of that intersection. -/
def duplicateRisk (θ δ : ℝ≥0∞) := δ * ((1 - θ) * θ + θ * (1 - θ))

-- The same three draws drive both collectors. The reference discards the
-- reuse flag, while the mutant can discard the fresh second value.
private def draws (θ δ : ℝ≥0∞) : Weight (Bool × Bool × Bool) :=
  Weight.bind (coin θ) fun a => Weight.bind (coin δ) fun reuse =>
    pushforward (fun b => (a, reuse, b)) (coin θ)

private def fresh (p : Bool × Bool × Bool) := (p.1, p.2.2)
private def delivered (p : Bool × Bool × Bool) := (p.1, if p.2.1 then p.1 else p.2.2)
private def changed (p : Bool × Bool × Bool) := p.2.1 = true ∧ p.1 ≠ p.2.2

private theorem changed_prob (θ δ : ℝ≥0∞) :
    Weight.eventProb (draws θ δ) changed = duplicateRisk θ δ := by
  simp only [Weight.eventProb, draws, Weight.expectation_bind, Weight.expectation_pushforward]
  simp [Weight.expectation, changed, duplicateRisk, mul_add, mul_assoc,
    mul_left_comm, mul_comm]

/-- Couple the reference and the faulty population by their common draws. -/
theorem duplicate_approx {θ δ : ℝ≥0∞} (hθ : θ ≤ 1) (hδ : δ ≤ 1) :
    approxCouple (duplicateRisk θ δ) Eq (independentPair θ) (duplicatePair θ δ) := by
  have ref : pushforward fresh (draws θ δ) = independentPair θ := by
    simp only [draws, fresh, independentPair, pushforward_bind, pushforward_pushforward,
      Weight.bind_const_of_isProbability _ (coin_probability hδ)]
  have out : pushforward delivered (draws θ δ) = duplicatePair θ δ := by
    simp only [draws, delivered, duplicatePair, pushforward_bind, pushforward_pushforward]
    congr 1
    funext a
    congr 1
    funext reuse
    cases reuse with
    | false => rfl
    | true =>
      simp only [if_true, pushforward, Weight.bind_const_of_isProbability _ (coin_probability hθ)]
  rw [← ref, ← out, ← changed_prob]
  apply approxCouple_same_draw
  rintro ⟨a, reuse, b⟩ _ good
  cases reuse <;> simp_all only [changed, fresh, delivered, Bool.false_eq_true,
    true_and, not_not, if_true, if_false]

/-- Any predicate on the two delivered values has probability error at most
the reuse probability times the chance of drawing different values. -/
theorem duplicate_event_gap {θ δ : ℝ≥0∞} (hθ : θ ≤ 1) (hδ : δ ≤ 1)
    (A : Bool × Bool → Prop) :
    eventGap A A (independentPair θ) (duplicatePair θ δ) ≤ duplicateRisk θ δ :=
  (duplicate_approx hθ hδ).eventGap_le (fun _ _ h => h ▸ Iff.rfl)

/-- The bound is sharp. Testing whether the two delivered values differ
attains the maximum event gap for every choice of θ and δ. -/
theorem duplicate_gap_tight {θ δ : ℝ≥0∞} (hθ : θ ≤ 1) (hδ : δ ≤ 1) :
    let mixed := fun p : Bool × Bool => p.1 ≠ p.2
    eventGap mixed mixed (independentPair θ) (duplicatePair θ δ) = duplicateRisk θ δ := by
  intro mixed
  apply le_antisymm (duplicate_event_gap hθ hδ mixed)
  apply le_trans _ (le_max_left _ _)
  have θfin := ne_top_of_le_ne_top ENNReal.one_ne_top hθ
  have δfin := ne_top_of_le_ne_top ENNReal.one_ne_top hδ
  apply le_of_eq
  symm
  simp only [Weight.eventProb, Weight.expectation, ENNReal.tsum_prod', tsum_bool, mixed,
    independentPair_apply, duplicatePair_apply, coin_true, coin_false,
    Bool.false_eq_true, Bool.true_eq_false, ne_eq, not_true_eq_false, not_false_eq_true,
    if_true, if_false, mul_one, mul_zero, zero_add, add_zero]
  apply ENNReal.sub_eq_of_eq_add_rev (by finiteness)
  rw [duplicateRisk, mul_left_comm (1 - θ) (1 - δ), mul_left_comm θ (1 - δ),
    ← mul_add, ← add_mul, tsub_add_cancel_of_le hδ, one_mul]

/-- At the parameters of the certificate below, the largest observable
probability change is one quarter. -/
theorem duplicate_half_gap :
    let mixed := fun p : Bool × Bool => p.1 ≠ p.2
    eventGap mixed mixed (independentPair (1 / 2)) (duplicatePair (1 / 2) (1 / 2)) = 1 / 4 := by
  dsimp only
  have half : (1 / 2 : ℝ≥0∞) ≤ 1 := by simp
  rw [duplicate_gap_tight half half, duplicateRisk]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_sub_of_le half ENNReal.one_ne_top]
  norm_num

/-- Pairs as two-element populations. -/
def pair (μ : Weight (Bool × Bool)) : Weight (List Bool) := pushforward (fun p => [p.1, p.2]) μ

theorem pair_apply (μ : Weight (Bool × Bool)) (a b : Bool) : pair μ [a, b] = μ (a, b) := by
  cases a <;> cases b <;>
    simp [pair, pushforward, Weight.bind, Fintype.sum_prod_type, Weight.pure]

/-- Duplicate delivery breaks the population contract. -/
theorem duplicate_refuted :
    ¬ quadSem (sampler (pair (independentPair (1 / 2))))
      (sampler (pair (duplicatePair (1 / 2) (1 / 2))))
      (exactly (Weight.pure ()) (Weight.pure ())) (couple Eq) := by
  have h : pair (duplicatePair (1 / 2) (1 / 2)) [false, true] <
      pair (independentPair (1 / 2)) [false, true] := by
    simp only [pair_apply, independentPair_apply, duplicatePair_apply, coin_false, coin_true]
    apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
    norm_num
  let C : BugCert (sampler (pair (independentPair (1 / 2))))
      (sampler (pair (duplicatePair (1 / 2) (1 / 2)))) Eq :=
    { s₀ := (), s₀' := ()
      deficit := by
        simp only [sampler, Weight.pure_bind]
        exact { left := {[false, true]}, right := {[false, true]}
                cover := by intro a ha c hac; simpa only [← hac] using ha
                deficit := by
                  simpa only [Weight.eventMass, Finset.sum_singleton] using h } }
  exact C.refutes (exactly_self _ _)

/-! ## Stale versions

A look-ahead sample drawn under an old law is reused after the law changed. -/

/-- Reusing a sample drawn when the law was `coin (3/4)`, now `coin (1/2)`, breaks the
population contract. -/
theorem stale_refuted :
    ¬ quadSem (sampler (single (coin (1 / 2)))) (sampler (single (coin (3 / 4))))
      (exactly (Weight.pure ()) (Weight.pure ())) (couple Eq) := by
  refine (singleDeficit false ?_).refutes (exactly_self _ _)
  simp only [coin_false]
  apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_sub_of_le (by
    rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]
    norm_num) ENNReal.one_ne_top,
    ENNReal.toReal_sub_of_le (by norm_num) ENNReal.one_ne_top]
  norm_num

end

end RelOL.Prob.ParallelSampling
