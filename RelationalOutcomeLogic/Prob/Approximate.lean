import RelationalOutcomeLogic.Prob.Language

/-!
# Failure events and additive approximate couplings

The joint has the specified marginals. Its mass outside the desired relation
is at most δ. For probabilities, this bounds the absolute difference in the
probabilities of any two events that agree on related outcomes. For raw
weights, δ is an absolute mass budget, so a per-input error scales with the
input mass under sequencing.
-/

open scoped ENNReal
noncomputable section

universe u

namespace RelOL.Weight

variable {α : Type u} {μ : Weight α} {A B D : α → Prop}

open Classical in
/-- Weight of an event, equal to its probability for a normalized input. -/
def eventProb (μ : Weight α) (A : α → Prop) : ℝ≥0∞ :=
  expectation μ (fun a => if A a then 1 else 0)

/-- Event weight is the mass retained by restriction. -/
theorem eventProb_eq_mass_restrict (μ : Weight α) (A : α → Prop) :
    eventProb μ A = mass (restrict μ A) := by
  classical
  rw [mass_eq_tsum]
  exact tsum_congr fun a => by by_cases h : A a <;> simp [h]

/-- On a finite event this agrees with the mass used in a deficit certificate. -/
theorem eventProb_finset (μ : Weight α) (s : Finset α) :
    eventProb μ (fun a => a ∈ s) = eventMass μ s := by
  rw [eventProb_eq_mass_restrict, mass_eq_tsum,
    tsum_eq_sum (s := s) (fun _ ha => restrict_apply_neg ha)]
  exact Finset.sum_congr rfl fun _ ha => restrict_apply_pos ha

/-- Only supported outcomes matter when bounding event weights. -/
theorem eventProb_mono (h : ∀ a ∈ support μ, A a → B a) : eventProb μ A ≤ eventProb μ B := by
  apply expectation_mono_on_support
  intro a ha
  by_cases p : A a
  · simp [p, h a ha p]
  · simp [p]

/-- Cover an event by two others. Overlap is permitted. -/
theorem eventProb_le_add (h : ∀ a ∈ support μ, A a → B a ∨ D a) :
    eventProb μ A ≤ eventProb μ B + eventProb μ D := by
  unfold eventProb
  rw [← expectation_add_cost]
  apply expectation_mono_on_support
  intro a ha
  by_cases p : A a
  · rcases h a ha p with q | q <;> simp [p, q]
  · simp [p]

/-- Zero probability excludes the event from the support. -/
theorem eventProb_eq_zero_iff : eventProb μ A = 0 ↔ ∀ a ∈ support μ, ¬ A a := by
  rw [eventProb_eq_mass_restrict, mass_eq_zero_iff]
  constructor
  · intro h a ha p
    have mem := (mem_support_restrict_iff μ A a).mpr ⟨ha, p⟩
    simp [h] at mem
  · intro h
    funext a
    by_cases ha : a ∈ support μ
    · exact restrict_apply_neg (h a ha)
    · have e := not_not.mp (mt (mem_support_iff μ a).mpr ha)
      simp [restrict, e]

end RelOL.Weight

namespace RelOL.Prob

variable {α β γ η : Type u} {μ μ' : Weight α} {ν ν' : Weight β}
  {R S : α → β → Prop} {δ ε : ℝ≥0∞} {A : α → Prop} {B : β → Prop}

/-- An additive approximate coupling. The two marginals are exact and the
joint spends at most δ mass on pairs outside R. -/
def approxCouple (δ : ℝ≥0∞) (R : α → β → Prop) : RAssn α β :=
  fun μ ν => ∃ J : Weight (α × β), IsCoupling (fun _ _ => True) μ ν J ∧
    Weight.eventProb J (fun p => ¬ R p.1 p.2) ≤ δ

/-- The larger of the two truncated differences. For probability outcomes
this is the absolute gap between the two event probabilities. -/
def eventGap (A : α → Prop) (B : β → Prop) (μ : Weight α) (ν : Weight β) : ℝ≥0∞ :=
  max (Weight.eventProb μ A - Weight.eventProb ν B)
      (Weight.eventProb ν B - Weight.eventProb μ A)

/-- A zero failure budget recovers ordinary exact coupling. -/
@[simp] theorem approxCouple_zero_iff : approxCouple 0 R μ ν ↔ Coupled R μ ν := by
  constructor
  · rintro ⟨J, h, bound⟩
    have ok := Weight.eventProb_eq_zero_iff.mp (le_bot_iff.mp bound)
    exact ⟨J, h.margL_eq, h.margR_eq, fun a b nz => not_not.mp (ok (a, b) nz)⟩
  · rintro ⟨J, h⟩
    refine ⟨J, h.mono (fun _ _ _ => trivial), le_of_eq (Weight.eventProb_eq_zero_iff.mpr ?_)⟩
    exact fun p hp bad => bad (h.supported p.1 p.2 hp)

/-- Weaken the relation or enlarge the failure budget. -/
theorem approxCouple.mono (h : approxCouple δ R μ ν) (le : δ ≤ ε)
    (imp : ∀ a b, R a b → S a b) : approxCouple ε S μ ν := by
  obtain ⟨J, joint, bound⟩ := h
  exact ⟨J, joint, (Weight.eventProb_mono (fun p _ hs => mt (imp p.1 p.2) hs)).trans
    (bound.trans le)⟩

/-- Additive splitting adds failure budgets, even on overlapping outcomes. -/
theorem approxCouple.add (h : approxCouple δ R μ ν) (h' : approxCouple ε R μ' ν') :
    approxCouple (δ + ε) R (μ + μ') (ν + ν') := by
  obtain ⟨J, j, b⟩ := h
  obtain ⟨H, k, c⟩ := h'
  refine ⟨J + H, j.add k, ?_⟩
  rw [Weight.eventProb, Weight.expectation_add]
  exact add_le_add b c

/-- If the left failure event is the only way to violate S, its probability
pays for all the mismatches. The event may depend on the complete left store. -/
theorem approxCouple_of_bad (h : Coupled R μ ν) (bad : α → Prop)
    (good : ∀ a b, R a b → ¬ bad a → S a b) :
    approxCouple (Weight.eventProb μ bad) S μ ν := by
  obtain ⟨J, j⟩ := h
  refine ⟨J, j.mono (fun _ _ _ => trivial), ?_⟩
  rw [← j.margL_eq]
  simp only [Weight.eventProb, expectation_margL]
  change _ ≤ Weight.eventProb J (fun p => bad p.1)
  exact Weight.eventProb_mono fun p hp fail =>
    Classical.byContradiction fun ok => fail (good _ _ (j.supported p.1 p.2 hp) ok)

/-- Use a common random input and charge exceptions before the two
observations discard the failure flag. -/
theorem approxCouple_same_draw (law : Weight γ) (f : γ → α) (g : γ → β)
    (bad : γ → Prop) (agree : ∀ s ∈ Weight.support law, ¬ bad s → R (f s) (g s)) :
    approxCouple (Weight.eventProb law bad) R (pushforward f law) (pushforward g law) := by
  refine ⟨pushforward (fun s => (f s, g s)) law, ⟨?_, ?_, fun _ _ _ => trivial⟩, ?_⟩
  · rw [← pushforward_fst, pushforward_pushforward]
  · rw [← pushforward_snd, pushforward_pushforward]
  · rw [Weight.eventProb, Weight.expectation_pushforward]
    change Weight.eventProb law (fun s => ¬ R (f s) (g s)) ≤ _
    exact Weight.eventProb_mono fun s hs h =>
      Classical.byContradiction fun ok => h (agree s hs ok)

/-- A joint with at most δ failing mass bounds every event gap for events
that agree on the related pairs. -/
theorem approxCouple.eventGap_le (h : approxCouple δ R μ ν)
    (agree : ∀ a b, R a b → (A a ↔ B b)) : eventGap A B μ ν ≤ δ := by
  obtain ⟨J, j, bound⟩ := h
  have left : Weight.eventProb μ A = Weight.eventProb J (fun p => A p.1) := by
    rw [← j.margL_eq, Weight.eventProb, expectation_margL]
    rfl
  have right : Weight.eventProb ν B = Weight.eventProb J (fun p => B p.2) := by
    rw [← j.margR_eq, Weight.eventProb, expectation_margR]
    rfl
  rw [eventGap, left, right]
  apply max_le
  · rw [tsub_le_iff_right, add_comm δ]
    refine le_trans (Weight.eventProb_le_add ?_) (add_le_add le_rfl bound)
    exact fun p _ ha => or_iff_not_imp_left.mpr fun hb hr => hb ((agree _ _ hr).mp ha)
  · rw [tsub_le_iff_right, add_comm δ]
    refine le_trans (Weight.eventProb_le_add ?_) (add_le_add le_rfl bound)
    exact fun p _ hb => or_iff_not_imp_left.mpr fun ha hr => ha ((agree _ _ hr).mpr hb)

/-- Fundamental lemma of game playing. When coupled executions agree on
the observation outside a failure event, its probability bounds their gap. -/
theorem fundamental_lemma (h : Coupled R μ ν) (bad : α → Prop)
    (good : ∀ a b, R a b → ¬ bad a → (A a ↔ B b)) :
    eventGap A B μ ν ≤ Weight.eventProb μ bad :=
  (approxCouple_of_bad h bad good).eventGap_le (fun _ _ h => h)

-- On an already failing path, independently resample the two outputs.
-- Losslessness makes the resulting unconditional coupling possible.
private theorem unit_budget (S : γ → η → Prop) {x : Weight γ} {y : Weight η}
    (hx : Weight.IsProbability x) (hy : Weight.IsProbability y) :
    approxCouple 1 S x y := by
  have paired : Coupled (fun _ _ => True) x y := by
    have h := (Coupled.refl x).bind Weight.pure (fun _ => y) (S := fun _ _ => True)
      (fun _ _ _ => Coupled.pure_left_iff.mpr ⟨hy, fun _ _ => trivial⟩)
    rwa [Weight.bind_pure, Weight.bind_const_of_isProbability x hx] at h
  have h := approxCouple_of_bad (S := S) paired (fun _ => True)
    (fun _ _ _ n => (n trivial).elim)
  change Weight.mass x = 1 at hx
  simpa only [Weight.eventProb, if_true, Weight.expectation_const, hx, mul_one] using h

/-- Compose with lossless kernels. A fresh per-draw error ε costs
`mass μ * ε` in total, even if the input is unnormalized. -/
theorem approxCouple.bind (h : approxCouple δ R μ ν)
    {k : α → Weight γ} {l : β → Weight η} {T : γ → η → Prop}
    (left : ∀ a, Weight.IsProbability (k a)) (right : ∀ b, Weight.IsProbability (l b))
    (step : ∀ a b, R a b → approxCouple ε T (k a) (l b)) :
    approxCouple (δ + Weight.mass μ * ε) T (Weight.bind μ k) (Weight.bind ν l) := by
  classical
  obtain ⟨J, j, bound⟩ := h
  let fail := fun p : α × β => if ¬ R p.1 p.2 then (1 : ℝ≥0∞) else 0
  have spent : Weight.expectation J fail ≤ δ := by
    refine le_trans (Weight.expectation_mono_on_support J ?_) bound
    intro p _
    by_cases ok : R p.1 p.2 <;> simp [fail, ok]
  have next (p : α × β) : approxCouple (fail p + ε) T (k p.1) (l p.2) := by
    by_cases ok : R p.1 p.2
    · simpa [fail, ok] using step _ _ ok
    · exact (unit_budget T (left _) (right _)).mono (by simp [fail, ok]) (fun _ _ ht => ht)
  choose H joint budget using next
  refine ⟨Weight.bind J H, j.bind k l H (fun p _ => joint p), ?_⟩
  rw [Weight.eventProb, Weight.expectation_bind]
  have mass : Weight.mass J = Weight.mass μ := (mass_margL J).symm.trans (congrArg _ j.margL_eq)
  calc
    _ ≤ Weight.expectation J (fun p => fail p + ε) :=
      Weight.expectation_mono_on_support J fun p _ => budget p
    _ = Weight.expectation J fail + Weight.mass μ * ε := by
      rw [Weight.expectation_add_cost, Weight.expectation_const, mass]
    _ ≤ _ := add_le_add spent le_rfl

end RelOL.Prob

namespace RelOL.Generic

/-- The probability of a mismatch at any exit is bounded by the sum of
the local failure budgets. The joint is the sum of the exit joints. -/
theorem SumConverges.approxCouple {α β : Type u} (R : α → β → Prop) (δ : ℕ → ℝ≥0∞) :
    SumConverges (fun n => Prob.approxCouple (δ n) R) (Prob.approxCouple (∑' n, δ n) R) := by
  intro e f h
  choose J joint budget using h
  refine ⟨OutcomeModel.osum J, Prob.isCoupling_osum joint, ?_⟩
  rw [Weight.eventProb, Weight.expectation_osum]
  exact ENNReal.tsum_le_tsum budget

instance SumClosed.approxCoupleZero {α β : Type u} (R : α → β → Prop) :
    SumClosed (Prob.approxCouple 0 R) := by
  constructor
  simpa only [tsum_zero] using SumConverges.approxCouple R (fun _ => 0)

/-- A named overall mismatch budget can dominate the sum of the layer budgets. -/
theorem SumConverges.approxCouple_of_sum {α β : Type u} {R : α → β → Prop}
    {δ : ℕ → ℝ≥0∞} {ε : ℝ≥0∞} (total : (∑' n, δ n) ≤ ε) :
    SumConverges (fun n => Prob.approxCouple (δ n) R) (Prob.approxCouple ε R) :=
  (SumConverges.approxCouple R δ).consequence (fun _ => entail_refl _)
    (fun _ _ h => h.mono total (fun _ _ r => r))

end RelOL.Generic

namespace RelOL.Generic.Derives

variable {α β : Type u} {c : Prob.Cmd α} {d : Prob.Cmd β} {P : Prob.RAssn α β}
  {R S : α → β → Prop} {δ ε : ℝ≥0∞}

/-- Combine an exact coupling and a bound on the left failure event into a
derivable additive approximation. -/
theorem up_to_bad (bad : α → Prop) (paired : Derives P c d (couple R))
    (failure : Derives P c d (fun μ _ => Weight.eventProb μ bad ≤ δ))
    (good : ∀ a b, R a b → ¬ bad a → S a b) :
    Derives P c d (Prob.approxCouple δ S) :=
  (paired.both_post failure).post fun _ _ h =>
    (Prob.approxCouple_of_bad h.1 bad good).mono h.2 (fun _ _ r => r)

/-- Turn an approximate coupling into a bound on the observed event gap. -/
theorem event_gap (paired : Derives P c d (Prob.approxCouple δ R))
    {A : α → Prop} {B : β → Prop} (agree : ∀ a b, R a b → (A a ↔ B b)) :
    Derives P c d (fun μ ν => Prob.eventGap A B μ ν ≤ δ) :=
  paired.post fun _ _ h => h.eventGap_le agree

/-- A pair of lossless samples on subprobability inputs adds at most the
local error budget. The subprobability bound is preserved for the next step. -/
theorem approx_sample {k : α → Weight α} {l : β → Weight β}
    (left : ∀ a, Weight.IsProbability (k a)) (right : ∀ b, Weight.IsProbability (l b))
    (step : ∀ a b, R a b → Prob.approxCouple ε S (k a) (l b)) :
    Derives (both (Prob.approxCouple δ R) (fun μ _ => Weight.IsSubprob μ))
      (.act k) (.act l)
      (both (Prob.approxCouple (δ + ε) S) (fun μ _ => Weight.IsSubprob μ)) := by
  apply act
  intro μ ν h
  have le : Weight.mass μ * ε ≤ ε := (mul_le_mul_left h.2 ε).trans (one_mul ε).le
  refine ⟨(h.1.bind left right step).mono (add_le_add le_rfl le) (fun _ _ p => p), ?_⟩
  change Weight.mass (Weight.bind μ k) ≤ 1
  rw [Weight.mass_bind_of_isProbability μ k (fun a _ => left a)]
  exact h.2

end RelOL.Generic.Derives
