import RelationalOutcomeLogic.Examples.Probability.SpeculativeDecoding.Faults
import RelationalOutcomeLogic.Examples.Probability.SpeculativeDecoding.Structured

/-!
# Speculative decoding

A cheap draft model proposes a block of tokens and the target model verifies
the block in one call. Read `Sampler` and `Programs`, then `Spec` and `Proof`,
then `RoundLaw` and `Faults`. For an executable three-token example with a
grammar mask, see `Structured`.

For every draft model and every width policy that sees only the emitted history
and remaining budget, `decoder_outcome_quad` gives the target's token law, unit
mass, the requested length and consistent work counters. With widths at most
`K`, `decoder_cost_quad` budgets for one target call and `K` draft tokens per
output token. It also accounts for subsequent work on the output tokens.
One round's acceptance count has an exact finite law
(`RoundLaw.round_count_contract`), which gives the expected tokens per round.

The token law does not depend on the draft (`run_payload_private`), but the
packet sizes of a streamed release do (`Faults`). Releasing the whole output at
once hides the draft (`bufferedRelease_private`).

The budget is finite and public. The model omits KV caches, batching across
requests, floating point, continuous distributions, secret-dependent stopping
and real time. A target call is one verification round. The accept/correct step
follows Leviathan, Kalman and Matias (ICML 2023).
-/

namespace RelOL.Prob.Speculative

open scoped ENNReal

variable {α : Type}

noncomputable section

/-- A width policy: three proposals after a `true`, one otherwise. -/
def adaptiveWidth (h : List Bool) (remaining : ℕ) : ℕ :=
  min (if h.getLast? = some true then 3 else 1) remaining

theorem adaptiveWidth_le (h : List Bool) (n : ℕ) : adaptiveWidth h n ≤ 3 := by
  dsimp only [adaptiveWidth]
  split <;> omega

/-- The contract for an imperfect draft and the adaptive policy. -/
theorem adaptive_example (n : ℕ) (h : List Bool) :
    quadSem (fun μ => Weight.bind μ (autoregressive (fun _ => fairTarget) n))
      (fun μ => Weight.bind μ
        (run (fun _ => fairTarget) (fun _ => alwaysTrueDraft) adaptiveWidth n))
      (exactly (Weight.pure h) (Weight.pure h)) (resultSpec adaptiveWidth n h) :=
  decoder_outcome_quad _ _ _ n h

/-- The adaptive policy uses at most `n` target calls and `3 * n` draft tokens in expectation. -/
theorem adaptive_work (n : ℕ) (h : List Bool) :
    Weight.expectation
        (run (fun _ => fairTarget) (fun _ => alwaysTrueDraft) adaptiveWidth n h)
        (fun result => (result.targetCalls : ℝ≥0∞)) ≤ n ∧
    Weight.expectation
        (run (fun _ => fairTarget) (fun _ => alwaysTrueDraft) adaptiveWidth n h)
        (fun result => (result.draftTokens : ℝ≥0∞)) ≤ (3 * n : ℕ) := by
  simpa only [Nat.cast_mul] using (run_quantitative_bounds
    (fun _ => fairTarget) (fun _ => alwaysTrueDraft) adaptiveWidth 3 adaptiveWidth_le n h).2

/-- The point draft is accepted with probability one half at every history, so
a round emits a geometric number of tokens. -/
theorem imperfect_round_expected_emitted (K n : ℕ) (h : List Bool) :
    Weight.expectation
      (RoundLaw.round (fun _ => fairTarget) (fun _ => alwaysTrueDraft) K n h)
      (fun out => (out.2.emitted : ℝ≥0∞)) =
      (1 - (1 / 2 : ℝ≥0∞) ^ min (K + 1) n) / (1 - (1 / 2 : ℝ≥0∞)) := by
  apply RoundLaw.expected_emitted_geometric
  · intro i _ h' _
    norm_num [acceptanceMass, Weight.mass, tsum_bool, overlap, alwaysTrueDraft, Weight.pure]
  · norm_num

/-- A perfect draft emits `min (K + 1) n` tokens per round. -/
theorem perfect_round_expected_emitted (p : Model α) (K n : ℕ) (h : List α) :
    Weight.expectation (RoundLaw.round p p K n h)
      (fun out => (out.2.emitted : ℝ≥0∞)) = (min (K + 1) n : ℕ) := by
  apply RoundLaw.expected_emitted_rate_one
  intro i _ h' _
  exact acceptanceMass_self (p h')

/-- The token law does not depend on the draft model or the width policy. -/
theorem run_payload_private (p q₀ q₁ : Model α)
    (width₀ width₁ : List α → ℕ → ℕ) (n : ℕ) (h : List α) :
    Coupled Eq (pushforward Run.tokens (run p q₀ width₀ n h))
      (pushforward Run.tokens (run p q₁ width₁ n h)) := by
  apply coupled_eq_iff.mpr
  rw [run_output, run_output]

/-- A buffered release is determined by ordinary decoding. -/
theorem bufferedRelease_law (p q : Model α) (width : List α → ℕ → ℕ)
    (n : ℕ) (h : List α) :
    bufferedRelease (run p q width n h) =
      pushforward (fun out : List α => (out, [out.length])) (autoregressive p n h) := by
  rw [← run_output p q width n h, pushforward_pushforward]
  rfl

/-- A buffered release hides the draft model and the width policy. -/
theorem bufferedRelease_private (p q₀ q₁ : Model α)
    (width₀ width₁ : List α → ℕ → ℕ) (n : ℕ) (h : List α) :
    Coupled Eq (bufferedRelease (run p q₀ width₀ n h))
      (bufferedRelease (run p q₁ width₁ n h)) := by
  apply coupled_eq_iff.mpr
  rw [bufferedRelease_law, bufferedRelease_law]

end
end RelOL.Prob.Speculative
