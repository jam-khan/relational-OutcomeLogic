import RelationalOutcomeLogic.Examples.Probability.Basics
import RelationalOutcomeLogic.Examples.Probability.SpeculativeDecoding.RoundLaw

/-!
# Speculative decoding: faults

Each fault keeps unit mass and the support of the correct output, and each is
refuted by a mass-deficit certificate.

* **Wrong fallback.** On rejection, sample the target instead of its residual.
* **Bonus from the draft.** After a fully accepted block, take the bonus token
  from the draft. This abstracts the DSD entry of "Batch Speculative Decoding
  Done Right" (arXiv 2510.22876v3, App. A, Table 3); it is not extracted from
  that code.
* **Packet leak.** A streaming observer sees how many tokens each round
  releases. Two draft models with different acceptance masses give different
  packet laws, although the token law is the same. This reduces the
  private-datastore mechanism of "When Speculation Spills Secrets"
  (arXiv 2411.01076v4, §5) to two draft models with a common target.
-/

namespace RelOL.Prob.Speculative

open scoped ENNReal

noncomputable section

variable {α : Type}

/-! ## Wrong fallback -/

/-- The step with the target, not the residual, as fallback. -/
def wrongFallbackStep (p q : Distribution α) : Weight (Bool × α) := stepWith p.weight p q

/-- The output adds a scaled copy of the target, not the missing mass. -/
theorem wrongFallback_output (p q : Distribution α) :
    pushforward Prod.snd (wrongFallbackStep p q) =
      overlap p q + rejectionMass p q • p.weight := by
  rw [pushforward_snd]
  funext x
  simp only [margR, Algebra.ennreal_sum_eq_tsum, tsum_bool, wrongFallbackStep,
    stepWith_apply_true, stepWith_apply_false, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact add_comm _ _

/-- A fair coin. -/
def fairTarget : Distribution Bool := ⟨Examples.fair, Examples.fair_isProbability⟩

/-- A draft that always proposes `true`. -/
def alwaysTrueDraft : Distribution Bool := ⟨Weight.pure true, Weight.isProbability_pure true⟩

@[simp] theorem fairTarget_weight (b : Bool) : fairTarget.weight b = 1 / 2 := by
  cases b <;> norm_num [fairTarget, Examples.fair, Examples.half, Weight.pure]

@[simp] theorem rejectionMass_fair_true : rejectionMass fairTarget alwaysTrueDraft = 1 / 2 := by
  norm_num [rejectionMass, Weight.mass, tsum_bool, residual, excess, alwaysTrueDraft,
    Weight.pure]
  exact tsub_eq_zero_of_le (ENNReal.inv_le_one.mpr (by norm_num))

/-- With the fair target and the point draft, the fault outputs `true` with
probability three quarters. -/
theorem wrongFallback_fair_true_output :
    pushforward Prod.snd (wrongFallbackStep fairTarget alwaysTrueDraft) = Examples.biased := by
  rw [wrongFallback_output, rejectionMass_fair_true]
  funext b
  cases b <;> norm_num [overlap, alwaysTrueDraft, Examples.biased,
    Weight.pure]
  · apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num
  · apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num

theorem wrongFallback_isProbability (p q : Distribution α) :
    Weight.IsProbability (wrongFallbackStep p q) :=
  stepWith_isProbability p.normalized p q

theorem wrongFallback_same_support :
    Weight.support (pushforward Prod.snd (wrongFallbackStep fairTarget alwaysTrueDraft)) =
      Weight.support fairTarget.weight := by
  rw [wrongFallback_fair_true_output]
  exact Examples.same_support.symm

/-- `false` has mass `1/2` in the target and `1/4` in the faulty output. -/
def wrongFallbackDeficit :
    MassDeficitCert Eq fairTarget.weight
      (pushforward Prod.snd (wrongFallbackStep fairTarget alwaysTrueDraft)) where
  left := {false}
  right := {false}
  cover := by
    intro a ha b hab
    simpa only [← hab] using ha
  deficit := by
    rw [wrongFallback_fair_true_output]
    norm_num [Weight.eventMass, Examples.biased, Weight.pure]

/-- The wrong fallback fails the step's contract `stepSpec`. -/
theorem wrongFallback_outcome_contract_refuted :
    ¬ quadSem
      (fun μ : Weight Unit => Weight.bind μ (fun _ => fairTarget.weight))
      (fun μ : Weight Unit => Weight.bind μ
        (fun _ => wrongFallbackStep fairTarget alwaysTrueDraft))
      (exactly (Weight.pure ()) (Weight.pure ()))
      (stepSpec fairTarget alwaysTrueDraft) := by
  intro h
  have hs := h (Weight.pure ()) (Weight.pure ()) (exactly_self _ _)
  simp only [Weight.pure_bind] at hs
  exact wrongFallbackDeficit.refutes
    (coupled_eq_iff.mpr (stepSpec_observed_eq _ _ hs))

/-! ## Bonus from the draft -/

namespace Implementation

/-- Ordinary decoding of two tokens. -/
def reference (p : Distribution α) (next : α → Distribution α) : Weight (α × α) :=
  Weight.bind p.weight (fun x => pushforward (fun y => (x, y)) (next x).weight)

theorem reference_apply (p : Distribution α) (next : α → Distribution α) (x y : α) :
    reference p next (x, y) = p.weight x * (next x).weight y := by
  classical
  simp only [reference, pushforward, Weight.bind_apply, Weight.pure, mul_ite, mul_one,
    mul_zero, Prod.mk.injEq]
  rw [tsum_eq_single x]
  · simp
  · intro a ha
    simp [Ne.symm ha]

/-- One step, then a second token; `bonusFromDraft` takes it from the draft
after an acceptance. -/
def program (bonusFromDraft : Bool) (p q : Distribution α)
    (targetNext draftNext : α → Distribution α) : Weight (α × α) :=
  Weight.bind (step p q) (fun v =>
    pushforward (fun y => (v.2, y))
      (if bonusFromDraft && v.1 then (draftNext v.2).weight else (targetNext v.2).weight))

theorem program_isProbability (bonusFromDraft : Bool) (p q : Distribution α)
    (targetNext draftNext : α → Distribution α) :
    Weight.IsProbability (program bonusFromDraft p q targetNext draftNext) := by
  apply (step_isProbability p q).bind
  intro v
  change Weight.mass (pushforward _ _) = 1
  rw [mass_pushforward]
  split
  · exact (draftNext v.2).normalized
  · exact (targetNext v.2).normalized

/-- With the target bonus, the two-token law is exact. -/
theorem correct (p q : Distribution α) (targetNext draftNext : α → Distribution α) :
    program false p q targetNext draftNext = reference p targetNext := by
  simp only [program, Bool.false_and, Bool.false_eq_true, if_false]
  rw [← bind_pushforward Prod.snd (step p q)
    (fun x => pushforward (fun y => (x, y)) (targetNext x).weight), step_output]
  rfl

/-- With a perfect first draft, the fault always takes the draft's second token. -/
theorem mutant_of_same_first (p : Distribution α)
    (targetNext draftNext : α → Distribution α) :
    program true p p targetNext draftNext = reference p draftNext := by
  rw [program, step_self, bind_pushforward]
  rfl

theorem reference_second_const (p r : Distribution α) :
    pushforward Prod.snd (reference p (fun _ => r)) = r.weight := by
  simp only [reference, pushforward_bind, pushforward_pushforward]
  simp only [pushforward, Weight.bind_pure]
  exact Weight.bind_const_of_isProbability p.weight p.normalized r.weight

/-- A second-token draft biased towards `true`. -/
def biasedDraft : Distribution Bool := ⟨Examples.biased, Examples.biased_isProbability⟩

/-- The correct program on the fair coin. -/
def correctRun : Weight (Bool × Bool) :=
  program false fairTarget fairTarget (fun _ => fairTarget) (fun _ => biasedDraft)

/-- The faulty program on the fair coin. -/
def mutantRun : Weight (Bool × Bool) :=
  program true fairTarget fairTarget (fun _ => fairTarget) (fun _ => biasedDraft)

/-- Every pair of tokens stays possible. -/
theorem same_output_support : Weight.support correctRun = Weight.support mutantRun := by
  rw [correctRun, mutantRun, correct, mutant_of_same_first]
  ext xy
  rcases xy with ⟨x, y⟩
  cases x <;> cases y <;>
    norm_num [Weight.mem_support_iff, reference_apply, biasedDraft, Examples.biased,
      Weight.pure]

/-- A second `false` has mass `1/2` when correct and `1/4` when faulty. -/
def bonusDeficit : MassDeficitCert Eq
    (pushforward Prod.snd correctRun) (pushforward Prod.snd mutantRun) where
  left := {false}
  right := {false}
  cover := by
    intro a ha b hab
    simpa only [← hab] using ha
  deficit := by
    rw [correctRun, correct, reference_second_const, mutantRun, mutant_of_same_first,
      reference_second_const]
    norm_num [Weight.eventMass, biasedDraft, Examples.biased, Weight.pure]

/-- Run a fixed program from any input. -/
def sampler (w : Weight (Bool × Bool)) (μ : Weight Unit) : Weight (Bool × Bool) :=
  Weight.bind μ (fun _ => w)

/-- The second-token deficit refutes equality of the whole outputs. -/
theorem bonus_output_contract_refuted :
    ¬ quadSem (sampler correctRun) (sampler mutantRun)
      (exactly (Weight.pure ()) (Weight.pure ())) (couple Eq) := by
  let bug : BugCert (fun μ => pushforward Prod.snd (sampler correctRun μ))
      (fun μ => pushforward Prod.snd (sampler mutantRun μ)) Eq :=
    ⟨(), (), by simpa only [sampler, Weight.pure_bind] using bonusDeficit⟩
  apply bug.refutes_of_observation (exactly_self _ _)
  intro μ ν h
  exact h.pushforward Prod.snd Prod.snd (fun _ _ he => congrArg Prod.snd he)

end Implementation

/-! ## Packet leak -/

/-- Two tokens are released in the first round with probability `acceptanceMass`. -/
theorem two_token_packets_mass (p q : Model α) (h : List α) :
    Weight.eventMass (pushforward Run.packets (run p q (fixedWidth 1) 2 h)) {[2]} =
      acceptanceMass (p h) (q h) := by
  classical
  rw [two_token_packets, Weight.eventMass_singleton]
  simp only [pushforward, Weight.bind_apply, Weight.pure]
  rw [ENNReal.tsum_prod']
  simp [step_apply_true, acceptanceMass, Weight.mass]

/-- Unequal acceptance masses give a deficit on the packets. -/
def acceptanceGapPacketLeak (p q₀ q₁ : Model α) (h : List α)
    (hgap : acceptanceMass (p h) (q₁ h) < acceptanceMass (p h) (q₀ h)) :
    MassDeficitCert Eq (pushforward Run.packets (run p q₀ (fixedWidth 1) 2 h))
      (pushforward Run.packets (run p q₁ (fixedWidth 1) 2 h)) where
  left := {[2]}
  right := {[2]}
  cover := by
    intro a ha b hab
    simpa only [← hab] using ha
  deficit := by
    rw [two_token_packets_mass, two_token_packets_mass]
    exact hgap

/-- Run the two-token decoder from any input. -/
def twoTokenSampler (p q : Model α) (h : List α) (μ : Weight Unit) : Weight (Run α) :=
  Weight.bind μ (fun _ => run p q (fixedWidth 1) 2 h)

/-- Packet privacy fails for any two drafts with unequal acceptance masses. -/
theorem acceptance_gap_contract_refuted (p q₀ q₁ : Model α) (h : List α)
    (hgap : acceptanceMass (p h) (q₁ h) < acceptanceMass (p h) (q₀ h)) :
    ¬ quadSem (twoTokenSampler p q₀ h) (twoTokenSampler p q₁ h)
      (exactly (Weight.pure ()) (Weight.pure ()))
      (fun μ ν => Coupled Eq (pushforward Run.packets μ) (pushforward Run.packets ν)) := by
  let bug : BugCert (fun μ => pushforward Run.packets (twoTokenSampler p q₀ h μ))
      (fun μ => pushforward Run.packets (twoTokenSampler p q₁ h μ)) Eq :=
    ⟨(), (), by simpa only [twoTokenSampler, Weight.pure_bind] using
      acceptanceGapPacketLeak p q₀ q₁ h hgap⟩
  exact bug.refutes_of_observation (exactly_self _ _) (fun _ _ h => h)

/-- A secret picks a perfect or a point draft for the fair target. -/
def secretDraft (secret : Bool) : Distribution Bool :=
  if secret then alwaysTrueDraft else fairTarget

theorem secretDraft_acceptance_gap :
    acceptanceMass fairTarget (secretDraft true) <
      acceptanceMass fairTarget (secretDraft false) := by
  simp only [secretDraft, Bool.false_eq_true, if_false, if_true, acceptanceMass_self]
  norm_num [acceptanceMass, Weight.mass, tsum_bool, overlap, alwaysTrueDraft,
    Weight.pure]

/-- The secret leaks through the packets. -/
theorem secret_packet_contract_refuted :
    ¬ quadSem (twoTokenSampler (fun _ => fairTarget) (fun _ => secretDraft false) [])
      (twoTokenSampler (fun _ => fairTarget) (fun _ => secretDraft true) [])
      (exactly (Weight.pure ()) (Weight.pure ()))
      (fun μ ν => Coupled Eq (pushforward Run.packets μ) (pushforward Run.packets ν)) :=
  acceptance_gap_contract_refuted _ _ _ [] secretDraft_acceptance_gap

end
end RelOL.Prob.Speculative
