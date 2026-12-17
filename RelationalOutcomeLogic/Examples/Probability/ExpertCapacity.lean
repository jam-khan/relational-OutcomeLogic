import RelationalOutcomeLogic.Prob.Conditioning
import RelationalOutcomeLogic.Tactics

/-!
# Random token selection for an overfull expert

Compare sampling a capacity-sized subset without replacement with fixing
shard quotas before drawing the subset. The specification is global uniform
selection. It applies only when the expert is intended to pool these shards.
-/

namespace RelOL.Prob.ExpertCapacity

open scoped ENNReal
open Generic (Derives)
noncomputable section

variable {α β : Type} [DecidableEq α]

/-- Uniform on a finite pool, with zero weight for an empty pool. -/
def uniform (s : Finset α) : Weight α :=
  fun x => if x ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0

omit [DecidableEq α] in
private theorem card_ne_zero {s : Finset α} (hs : s.Nonempty) : (s.card : ℝ≥0∞) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hs).ne'

theorem uniform_event (s : Finset α) (A : α → Prop) [DecidablePred A] :
    Weight.eventProb (uniform s) A = ((s.filter A).card : ℝ≥0∞) / s.card := by
  rw [Weight.eventProb_eq_mass_restrict, Weight.mass_eq_tsum, tsum_eq_sum (s := s.filter A)]
  · rw [Finset.sum_eq_card_nsmul (b := (s.card : ℝ≥0∞)⁻¹), nsmul_eq_mul, div_eq_mul_inv]
    intro x hx
    obtain ⟨mem, ok⟩ := Finset.mem_filter.mp hx
    rw [Weight.restrict_apply_pos ok, uniform, if_pos mem]
  · intro x hx
    by_cases h : A x
    · have out : x ∉ s := fun mem => hx (Finset.mem_filter.mpr ⟨mem, h⟩)
      rw [Weight.restrict_apply_pos h, uniform, if_neg out]
    · exact Weight.restrict_apply_neg h

theorem uniform_probability {s : Finset α} (hs : s.Nonempty) :
    Weight.IsProbability (uniform s) := by
  rw [Weight.IsProbability]
  simpa only [Weight.eventProb, if_true, Weight.expectation_const, mul_one,
    Finset.filter_true, ENNReal.div_self (card_ne_zero hs) (ENNReal.natCast_ne_top _)]
    using uniform_event s (fun _ => True)

/-- Conditional sampling is uniform over the feasible subsets, including
the zero branch used for impossible quota vectors. -/
theorem uniform_filter {s : Finset α} (hs : s.Nonempty) (A : α → Prop) [DecidablePred A] :
    normalize (Weight.restrict (uniform s) A) = uniform (s.filter A) := by
  have mass := uniform_event s A
  rw [Weight.eventProb_eq_mass_restrict] at mass
  funext x
  rw [normalize, Pi.smul_apply, smul_eq_mul, mass]
  by_cases hx : x ∈ s.filter A
  · obtain ⟨mem, ok⟩ := Finset.mem_filter.mp hx
    rw [Weight.restrict_apply_pos ok, uniform, if_pos mem, uniform, if_pos hx,
      ENNReal.inv_div (.inl (ENNReal.natCast_ne_top _)) (.inl (card_ne_zero hs)),
      ENNReal.div_eq_inv_mul, ENNReal.mul_inv_cancel_right (card_ne_zero hs)
        (ENNReal.natCast_ne_top _)]
  · by_cases h : A x
    · have out : x ∉ s := fun mem => hx (Finset.mem_filter.mpr ⟨mem, h⟩)
      simp only [Weight.restrict_apply_pos h, uniform, if_neg out, if_neg hx, mul_zero]
    · simp only [Weight.restrict_apply_neg h, uniform, if_neg hx, mul_zero]

/-- Given any quota statistic, sample each quota with probability proportional
to the number of globally feasible selections realizing it. -/
def quotaLaw [DecidableEq β] (pool : Finset α) (count : α → β) : Weight β :=
  fun b => ((pool.filter fun a => count a = b).card : ℝ≥0∞) / pool.card

/-- A two-stage selection. The statistic can be the full vector of per-shard counts. -/
def staged [DecidableEq β] (pool : Finset α) (count : α → β) : Weight α :=
  Weight.bind (quotaLaw pool count) fun b => uniform (pool.filter fun a => count a = b)

/-- A change of implementation valid for every finite token pool and capacity.
The quota sampler uses cardinalities only. No global sample is drawn first. -/
theorem random_quota_derivation [DecidableEq β] (tokens : Finset α)
    (k : ℕ) (hk : k ≤ tokens.card) (count : Finset α → β) :
    Derives (couple Eq)
      (.act fun _ => uniform (tokens.powersetCard k))
      (.act fun _ => staged (tokens.powersetCard k) count) (couple Eq) := by
  let pool := tokens.powersetCard k
  have hp : pool.Nonempty := Finset.powersetCard_nonempty.mpr hk
  have first : quotaLaw pool count = pushforward count (uniform pool) := by
    funext b
    rw [pushforward_apply, ← Weight.eventProb_eq_mass_restrict, uniform_event]
    rfl
  have second : (fun b => uniform (pool.filter fun a => count a = b)) =
      fiberLaw (uniform pool) count := funext fun _ => (uniform_filter hp _).symm
  have fin : Weight.mass (uniform pool) ≠ ∞ := by
    rw [uniform_probability hp]
    exact ENNReal.one_ne_top
  rol_vcg
  intros
  apply coupled_eq_iff.mpr
  change uniform pool = staged pool count
  rw [staged, first, second, bind_fiberLaw count fin]

/-- The best possible failure budget for fixed quotas is the fraction of
global subsets excluded by those quotas. The lower bound is an event gap. -/
theorem fixed_quota_iff (tokens : Finset α) (k : ℕ) (ok : Finset α → Prop)
    [DecidablePred ok] (feasible : ((tokens.powersetCard k).filter ok).Nonempty) (δ : ℝ≥0∞) :
    approxCouple δ Eq (uniform (tokens.powersetCard k))
        (uniform ((tokens.powersetCard k).filter ok)) ↔
      (((tokens.powersetCard k).filter fun s => ¬ ok s).card : ℝ≥0∞) /
        tokens.card.choose k ≤ δ := by
  have hp := feasible.mono (Finset.filter_subset ok (tokens.powersetCard k))
  have pos : 0 < Weight.eventProb (uniform (tokens.powersetCard k)) ok := by
    rw [uniform_event]
    exact ENNReal.div_pos (card_ne_zero feasible) (ENNReal.natCast_ne_top _)
  rw [← uniform_filter hp ok, approxCouple_condition_iff ok (uniform_probability hp) pos,
    uniform_event, Finset.card_powersetCard]

/-! ## Two shards, two tokens per shard, two slots at one expert -/

abbrev Token := Bool × Bool
abbrev Selection := Finset Token

def tokens : Finset Token := Finset.univ
def pool := tokens.powersetCard 2
def balanced (s : Selection) := (s.filter fun x => x.1 = true).card = 1
instance : DecidablePred balanced := fun s =>
  inferInstanceAs (Decidable ((s.filter fun x => x.1 = true).card = 1))

def globalPick := uniform pool
def fixedPick := uniform (pool.filter balanced)

/-- Two independent fair local indices, one on each shard. -/
def localPair (ij : Token) : Selection := {(false, ij.1), (true, ij.2)}

theorem independent_local :
    pushforward localPair (uniform tokens) = fixedPick := by
  have cross : tokens.image localPair = pool.filter balanced := by decide +kernel
  have size : tokens.card = (pool.filter balanced).card := by decide +kernel
  have inj : Function.Injective localPair := by
    change ∀ ⦃a b : Token⦄, localPair a = localPair b → a = b
    decide +kernel
  funext s
  rw [pushforward_apply, ← Weight.eventProb_eq_mass_restrict, uniform_event, fixedPick, uniform]
  by_cases h : s ∈ pool.filter balanced
  · rw [if_pos h]
    rw [← cross] at h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    have one : (tokens.filter fun a => localPair a = localPair x) = {x} := by
      ext a
      simp [inj.eq_iff, tokens]
    rw [one, Finset.card_singleton, Nat.cast_one, one_div, size]
  · rw [if_neg h]
    have none : (tokens.filter fun a => localPair a = s) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      rw [← cross] at h
      exact h (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mp ha⟩)
    rw [none, Finset.card_empty, Nat.cast_zero, ENNReal.zero_div]

/-- Every single token has inclusion probability one half under both policies. -/
theorem token_marginals (t : Token) :
    Weight.eventProb globalPick (t ∈ ·) = 1/2 ∧ Weight.eventProb fixedPick (t ∈ ·) = 1/2 := by
  have sizes : pool.card = 6 ∧ (pool.filter balanced).card = 4 := by decide +kernel
  have counts : ∀ x : Token, (pool.filter (x ∈ ·)).card = 3 ∧
      ((pool.filter balanced).filter (x ∈ ·)).card = 2 := by decide +kernel
  rw [globalPick, fixedPick, uniform_event, uniform_event, (counts t).1, (counts t).2,
    sizes.1, sizes.2]
  norm_num
  constructor <;> rol_num

/-- An explicit separating event. On two slots, a count different from
one means both selected tokens are on the same shard. -/
theorem same_shard :
    Weight.eventProb globalPick (fun s => ¬ balanced s) = 1/3 ∧
    Weight.eventProb fixedPick (fun s => ¬ balanced s) = 0 := by
  have n : pool.card = 6 := by decide +kernel
  have count : (pool.filter fun s => ¬ balanced s).card = 2 := by decide +kernel
  have none : ((pool.filter balanced).filter fun s => ¬ balanced s).card = 0 := by decide +kernel
  rw [globalPick, fixedPick, uniform_event, uniform_event, count, n, none, Nat.cast_zero,
    ENNReal.zero_div]
  norm_num
  rol_num

/-- The two policies can agree with probability at most 2/3, and this is attainable. -/
theorem optimal_error (δ : ℝ≥0∞) :
    approxCouple δ Eq globalPick fixedPick ↔ 1/3 ≤ δ := by
  have feasible : (pool.filter balanced).Nonempty := by decide +kernel
  have count : (pool.filter fun s => ¬ balanced s).card = 2 := by decide +kernel
  have n : tokens.card.choose 2 = 6 := by decide +kernel
  rw [globalPick, fixedPick, pool, fixed_quota_iff tokens 2 balanced feasible, n]
  change ((pool.filter fun s => ¬ balanced s).card : ℝ≥0∞) / 6 ≤ δ ↔ _
  rw [count, show ((2 : ℕ) : ℝ≥0∞) / 6 = 1/3 by norm_num; rol_num]

theorem distinct : ¬ Coupled Eq globalPick fixedPick := by
  rw [← approxCouple_zero_iff, optimal_error]
  norm_num

end
end RelOL.Prob.ExpertCapacity
