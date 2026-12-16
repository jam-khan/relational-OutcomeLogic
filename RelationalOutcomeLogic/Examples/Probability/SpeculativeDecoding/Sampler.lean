import RelationalOutcomeLogic.Prob.Language

/-!
# Speculative decoding: one sampling step

A proposal `x` is drawn from the draft `q` and accepted with probability
`min (p x / q x) 1`. On rejection, a token is drawn from a fallback. With the
normalized residual of `p` as fallback (`step`), the output is exactly `p`
(`step_output`); `Faults` uses the plain target as fallback.

`step_outcome_contract` keeps more than the output law: it splits the output
into the accepted overlap and the corrected residual, each with its own mass.
It is derived by the sequencing and choice rules. Zero proposal weights and
zero rejection mass need no special assumptions.
-/

namespace RelOL.Prob.Speculative

open scoped ENNReal

variable {α : Type}

/-- An exact discrete probability distribution. -/
structure Distribution (α : Type) where
  weight : Weight α
  normalized : Weight.IsProbability weight

namespace Distribution

theorem weight_le_one (p : Distribution α) (x : α) : p.weight x ≤ 1 :=
  (ENNReal.le_tsum x).trans_eq p.normalized

theorem weight_ne_top (p : Distribution α) (x : α) : p.weight x ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (p.weight_le_one x)

end Distribution

noncomputable section

attribute [local instance] Classical.propDecidable

/-- The accepted output subweight. -/
def overlap (p q : Distribution α) : Weight α := fun x => min (p.weight x) (q.weight x)

/-- The target mass left after accepting the common subweight. -/
def residual (p q : Distribution α) : Weight α := fun x => p.weight x - overlap p q x

/-- The proposal mass rejected by the acceptance test. -/
def rejectedProposal (p q : Distribution α) : Weight α :=
  fun x => q.weight x - overlap p q x

/-- Probability that a proposal is accepted. -/
def acceptanceMass (p q : Distribution α) : ℝ≥0∞ := Weight.mass (overlap p q)

/-- Probability that a proposal is rejected. -/
def rejectionMass (p q : Distribution α) : ℝ≥0∞ := Weight.mass (residual p q)

theorem overlap_add_residual (p q : Distribution α) :
    overlap p q + residual p q = p.weight := by
  funext x
  exact add_tsub_cancel_of_le (min_le_left _ _)

theorem overlap_add_rejectedProposal (p q : Distribution α) :
    overlap p q + rejectedProposal p q = q.weight := by
  funext x
  exact add_tsub_cancel_of_le (min_le_right _ _)

theorem acceptance_add_rejection (p q : Distribution α) :
    acceptanceMass p q + rejectionMass p q = 1 := by
  rw [acceptanceMass, rejectionMass, ← Weight.mass_add, overlap_add_residual]
  exact p.normalized

theorem acceptanceMass_le_one (p q : Distribution α) : acceptanceMass p q ≤ 1 :=
  le_add_right (le_refl _) |>.trans_eq (acceptance_add_rejection p q)

theorem rejectionMass_le_one (p q : Distribution α) : rejectionMass p q ≤ 1 :=
  le_add_left (le_refl _) |>.trans_eq (acceptance_add_rejection p q)

theorem mass_rejectedProposal (p q : Distribution α) :
    Weight.mass (rejectedProposal p q) = rejectionMass p q := by
  apply (ENNReal.add_right_inj
    (ne_top_of_le_ne_top ENNReal.one_ne_top (acceptanceMass_le_one p q))).mp
  change Weight.mass (overlap p q) + _ = acceptanceMass p q + _
  rw [← Weight.mass_add, overlap_add_rejectedProposal, q.normalized,
    acceptance_add_rejection]

/-- Acceptance probability of a proposal; `1` on impossible proposals. -/
def accept (p q : Distribution α) (x : α) : ℝ≥0∞ :=
  if q.weight x = 0 then 1 else overlap p q x / q.weight x

theorem accept_le_one (p q : Distribution α) (x : α) : accept p q x ≤ 1 := by
  unfold accept
  split
  · exact le_rfl
  · exact (ENNReal.div_le_div_right (min_le_right _ _) _).trans ENNReal.div_self_le_one

/-- On possible proposals this is the usual clipped probability ratio. -/
theorem accept_eq_min_ratio (p q : Distribution α) (x : α) (hq : q.weight x ≠ 0) :
    accept p q x = min (p.weight x / q.weight x) 1 := by
  by_cases h : p.weight x ≤ q.weight x
  · have hd : p.weight x / q.weight x ≤ 1 := by
      simpa only [ENNReal.div_self hq (q.weight_ne_top x)] using
        ENNReal.div_le_div_right h (q.weight x)
    simp only [accept, if_neg hq, overlap, min_eq_left h, min_eq_left hd]
  · have h' : q.weight x ≤ p.weight x := le_of_not_ge h
    have hd : 1 ≤ p.weight x / q.weight x := by
      simpa only [ENNReal.div_self hq (q.weight_ne_top x)] using
        ENNReal.div_le_div_right h' (q.weight x)
    simp only [accept, if_neg hq, overlap, min_eq_right h',
      ENNReal.div_self hq (q.weight_ne_top x), min_eq_right hd]

theorem proposal_mul_accept (p q : Distribution α) (x : α) :
    q.weight x * accept p q x = overlap p q x := by
  by_cases h : q.weight x = 0
  · simp [accept, h, overlap]
  · simp only [accept, if_neg h]
    exact ENNReal.mul_div_cancel h (q.weight_ne_top x)

theorem proposal_mul_reject (p q : Distribution α) (x : α) :
    q.weight x * (1 - accept p q x) = rejectedProposal p q x := by
  rw [ENNReal.mul_sub (fun _ _ => q.weight_ne_top x), mul_one, proposal_mul_accept]
  rfl

/-- The normalized residual; `p` itself when rejection is impossible. -/
def correction (p q : Distribution α) : Weight α :=
  if rejectionMass p q = 0 then p.weight
  else (rejectionMass p q)⁻¹ • residual p q

theorem correction_isProbability (p q : Distribution α) :
    Weight.IsProbability (correction p q) := by
  unfold correction
  split
  · exact p.normalized
  · rename_i h
    rw [Weight.IsProbability, Weight.mass_smul]
    exact ENNReal.inv_mul_cancel h
      (ne_top_of_le_ne_top ENNReal.one_ne_top (rejectionMass_le_one p q))

theorem rejection_smul_correction (p q : Distribution α) :
    rejectionMass p q • correction p q = residual p q := by
  by_cases h : rejectionMass p q = 0
  · have hz : residual p q = 0 := (Weight.mass_eq_zero_iff _).mp h
    simp [h, hz]
  · funext x
    simp only [correction, if_neg h, Pi.smul_apply, smul_eq_mul]
    exact ENNReal.mul_inv_cancel_left h
      (ne_top_of_le_ne_top ENNReal.one_ne_top (rejectionMass_le_one p q))

/-- Verify a proposal; on rejection sample `fallback`. `true` marks acceptance. -/
def verifyWith (fallback : Weight α) (p q : Distribution α) (x : α) : Weight (Bool × α) :=
  accept p q x • Weight.pure (true, x) +
    (1 - accept p q x) • pushforward (fun y => (false, y)) fallback

/-- Draw a proposal and verify it with the given fallback. -/
def stepWith (fallback : Weight α) (p q : Distribution α) : Weight (Bool × α) :=
  Weight.bind q.weight (verifyWith fallback p q)

/-- The verifier: the fallback is the normalized residual. -/
def verify (p q : Distribution α) : α → Weight (Bool × α) := verifyWith (correction p q) p q

/-- One speculative sampling step. -/
def step (p q : Distribution α) : Weight (Bool × α) := Weight.bind q.weight (verify p q)

theorem verifyWith_isProbability {fallback : Weight α} (hf : Weight.IsProbability fallback)
    (p q : Distribution α) (x : α) : Weight.IsProbability (verifyWith fallback p q x) := by
  rw [Weight.IsProbability, verifyWith, Weight.mass_add, Weight.mass_smul,
    Weight.mass_smul, Weight.mass_pure, mass_pushforward,
    show Weight.mass fallback = 1 from hf, mul_one, mul_one]
  exact add_tsub_cancel_of_le (accept_le_one p q x)

theorem stepWith_isProbability {fallback : Weight α} (hf : Weight.IsProbability fallback)
    (p q : Distribution α) : Weight.IsProbability (stepWith fallback p q) :=
  q.normalized.bind (verifyWith_isProbability hf p q)

theorem verify_isProbability (p q : Distribution α) (x : α) :
    Weight.IsProbability (verify p q x) :=
  verifyWith_isProbability (correction_isProbability p q) p q x

theorem step_isProbability (p q : Distribution α) : Weight.IsProbability (step p q) :=
  stepWith_isProbability (correction_isProbability p q) p q

theorem verifyWith_apply_true (f : Weight α) (p q : Distribution α) (x y : α) :
    verifyWith f p q x (true, y) = if y = x then accept p q x else 0 := by
  classical
  simp [verifyWith, pushforward, Weight.bind, Weight.pure, mul_ite]

theorem verifyWith_apply_false (f : Weight α) (p q : Distribution α) (x y : α) :
    verifyWith f p q x (false, y) = (1 - accept p q x) * f y := by
  classical
  simp [verifyWith, pushforward, Weight.bind, Weight.pure, mul_ite]

/-- An accepted outcome is the proposed token itself. -/
theorem verify_accepts_same (p q : Distribution α) (x y : α)
    (h : verify p q x (true, y) ≠ 0) : y = x := by
  by_contra hne
  exact h (by simp [verify, verifyWith_apply_true, hne])

theorem stepWith_apply_true (f : Weight α) (p q : Distribution α) (x : α) :
    stepWith f p q (true, x) = overlap p q x := by
  classical
  simp only [stepWith, Weight.bind_apply, verifyWith_apply_true, mul_ite, mul_zero]
  rw [tsum_eq_single x]
  · simpa using proposal_mul_accept p q x
  · intro y hy
    simp [Ne.symm hy]

theorem stepWith_apply_false (f : Weight α) (p q : Distribution α) (x : α) :
    stepWith f p q (false, x) = rejectionMass p q * f x := by
  simp only [stepWith, Weight.bind_apply, verifyWith_apply_false, ← mul_assoc,
    proposal_mul_reject]
  rw [ENNReal.tsum_mul_right]
  exact congrArg (fun r => r * f x) (mass_rejectedProposal p q)

theorem step_apply_true (p q : Distribution α) (x : α) :
    step p q (true, x) = overlap p q x :=
  stepWith_apply_true (correction p q) p q x

theorem step_apply_false (p q : Distribution α) (x : α) :
    step p q (false, x) = residual p q x := by
  rw [show step p q = stepWith (correction p q) p q from rfl, stepWith_apply_false]
  exact congrFun (rejection_smul_correction p q) x

/-- Discarding the acceptance flag gives exactly the target distribution. -/
theorem step_output (p q : Distribution α) :
    pushforward Prod.snd (step p q) = p.weight := by
  rw [pushforward_snd]
  funext x
  simp only [margR, Algebra.ennreal_sum_eq_tsum, tsum_bool, step_apply_true, step_apply_false]
  simpa only [Pi.add_apply, add_comm] using congrFun (overlap_add_residual p q) x

@[simp] theorem overlap_self (p : Distribution α) : overlap p p = p.weight := by
  funext x
  simp [overlap]

@[simp] theorem residual_self (p : Distribution α) : residual p p = 0 := by
  funext x
  simp [residual, overlap]

@[simp] theorem rejectionMass_self (p : Distribution α) : rejectionMass p p = 0 := by
  simp [rejectionMass]

@[simp] theorem acceptanceMass_self (p : Distribution α) : acceptanceMass p p = 1 := by
  simpa [acceptanceMass, Weight.IsProbability] using p.normalized

/-- Identical draft and target distributions never reject. -/
theorem step_self (p : Distribution α) :
    step p p = pushforward (fun x => (true, x)) p.weight := by
  classical
  funext bx
  rcases bx with ⟨b, x⟩
  cases b <;> simp [step_apply_true, step_apply_false, pushforward, Weight.bind,
    Weight.pure, mul_ite]

theorem step_decomposition (p q : Distribution α) :
    step p q = pushforward (fun x => (true, x)) (overlap p q) +
      pushforward (fun x => (false, x)) (residual p q) := by
  classical
  funext v
  rcases v with ⟨b, x⟩
  cases b <;> simp [step_apply_true, step_apply_false, pushforward,
    Weight.bind, Weight.pure, mul_ite]

/-! ## The step's outcome contract, by the rules -/

/-- Agreement on the token, a fixed verification outcome, and a mass. -/
def branchSpec (accepted : Bool) (mass : ℝ≥0∞) : RAssn α (Bool × α) :=
  fun μ ν => couple (fun x v => x = v.2 ∧ v.1 = accepted) μ ν ∧ massEq mass mass μ ν

/-- The accepted overlap and the corrected residual, each with its own mass. -/
def stepSpec (p q : Distribution α) : RAssn α (Bool × α) :=
  oplus (branchSpec true (acceptanceMass p q)) (branchSpec false (rejectionMass p q))

private def coupledMass {σ : Type} (r : ℝ≥0∞) : RAssn σ σ :=
  fun μ ν => couple Eq μ ν ∧ massEq r r μ ν

/-- Sampling `w` on both sides keeps agreement and scales mass by `mass w`. -/
private theorem sample_mass_quad {σ : Type} (w : Weight α) (r : ℝ≥0∞) :
    Generic.quad (coupledMass (σ := σ) r) (fun _ => w) (fun _ => w)
      (coupledMass (r * Weight.mass w)) := by
  rintro μ ν ⟨hc, hμ, hν⟩
  refine ⟨hc.bind (fun _ => w) (fun _ => w)
    (fun _ _ _ => coupled_eq_iff.mpr rfl), ?_, ?_⟩
  · change Weight.mass (Weight.bind μ (fun _ => w)) = r * Weight.mass w
    rw [Weight.mass_bind, Algebra.ennreal_sum_eq_tsum, ENNReal.tsum_mul_right]
    change Weight.mass μ * Weight.mass w = r * Weight.mass w
    rw [hμ]
  · change Weight.mass (Weight.bind ν (fun _ => w)) = r * Weight.mass w
    rw [Weight.mass_bind, Algebra.ennreal_sum_eq_tsum, ENNReal.tsum_mul_right]
    change Weight.mass ν * Weight.mass w = r * Weight.mass w
    rw [hν]

/-- Tagging with a verification outcome keeps mass. -/
private theorem tag_mass_quad (b : Bool) (r : ℝ≥0∞) :
    Generic.quad (coupledMass (σ := α) r) Weight.pure
      (fun x => Weight.pure (b, x)) (branchSpec b r) := by
  rintro μ ν ⟨hc, hμ, hν⟩
  refine ⟨hc.bind Weight.pure (fun x => Weight.pure (b, x))
    (fun a c hac => Coupled.pure (show a = c ∧ b = b from ⟨hac, rfl⟩)), ?_, ?_⟩
  · simpa only [Weight.outcome_bind, Weight.bind_pure] using hμ
  · change Weight.mass (pushforward (fun x => (b, x)) ν) = r
    rw [mass_pushforward, hν]

private theorem tagged_sampler_quad {σ : Type} (w : Weight α) (b : Bool)
    (r : ℝ≥0∞) :
    Generic.quad (coupledMass (σ := σ) r) (fun _ => w)
      (fun _ => pushforward (fun x => (b, x)) w)
      (branchSpec b (r * Weight.mass w)) := by
  simpa only [Weight.outcome_bind, Weight.bind_pure, pushforward] using
    Generic.quad_seq (sample_mass_quad (σ := σ) w r)
      (tag_mass_quad b (r * Weight.mass w))

/-- The choice rule joins the accepted and corrected branches, for any coupled
inputs of mass `r`. -/
theorem step_outcome_quad_mass {σ : Type} (p q : Distribution α) (r : ℝ≥0∞) :
    Generic.quad (fun μ ν : Weight σ => couple Eq μ ν ∧ massEq r r μ ν)
      (fun _ => p.weight) (fun _ => step p q)
      (oplus (branchSpec true (r * acceptanceMass p q))
        (branchSpec false (r * rejectionMass p q))) := by
  change Generic.quad (coupledMass r) _ _ _
  simpa only [Weight.outcome_add,
    overlap_add_residual, ← step_decomposition, acceptanceMass, rejectionMass] using
    Generic.quad_choice (tagged_sampler_quad (σ := σ) (overlap p q) true r)
      (tagged_sampler_quad (σ := σ) (residual p q) false r)

/-- The step meets `stepSpec` against the target. -/
theorem step_outcome_contract (p q : Distribution α) :
    stepSpec p q p.weight (step p q) := by
  have h := step_outcome_quad_mass (σ := Unit) p q 1
    (Weight.pure ()) (Weight.pure ())
    ⟨Coupled.pure rfl, by simp [massEq]⟩
  simpa only [Weight.outcome_bind, Weight.pure_bind, one_mul, stepSpec] using h

theorem stepSpec_mass_one (p q : Distribution α) :
    entail (stepSpec p q) (massEq 1 1) := by
  intro μ ν h
  have hm := oplus_mono (fun _ _ h => h.2) (fun _ _ h => h.2) μ ν h
  have hs := oplus_massEq (acceptanceMass p q) (acceptanceMass p q)
    (rejectionMass p q) (rejectionMass p q) μ ν hm
  simpa only [acceptance_add_rejection] using hs

theorem stepSpec_token_agreement (p q : Distribution α) :
    entail (stepSpec p q) (couple (fun x v => x = v.2)) := by
  intro μ ν h
  apply oplus_couple_same μ ν
  exact oplus_mono (fun _ _ hb => hb.1.mono (fun _ _ hv => hv.1))
    (fun _ _ hb => hb.1.mono (fun _ _ hv => hv.1)) μ ν h

theorem stepSpec_observed_eq (p q : Distribution α) {μ : Weight α}
    {ν : Weight (Bool × α)} (h : stepSpec p q μ ν) :
    μ = pushforward Prod.snd ν := by
  have hc := (stepSpec_token_agreement p q μ ν h).pushforward id Prod.snd
    (S := Eq) (fun _ _ h => h)
  have he := coupled_eq_iff.mp hc
  simpa only [pushforward, id_eq, Weight.bind_pure] using he

/-- The step's contract as a judgment from a fixed input. -/
theorem step_outcome_quad (p q : Distribution α) :
    quadSem (fun μ : Weight Unit => Weight.bind μ (fun _ => p.weight))
      (fun μ : Weight Unit => Weight.bind μ (fun _ => step p q))
      (exactly (Weight.pure ()) (Weight.pure ())) (stepSpec p q) := by
  rintro _ _ ⟨rfl, rfl⟩
  simpa only [Weight.pure_bind] using step_outcome_contract p q

end

end RelOL.Prob.Speculative
