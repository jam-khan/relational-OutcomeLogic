import RelationalOutcomeLogic.Examples.Probability.SpeculativeDecoding.Programs
import RelationalOutcomeLogic.Prob.Cost

/-!
# Speculative decoding: the specification

The decoder must produce the token law of ordinary decoding,
`autoregressive p n h`, for every draft model and width policy. `resultSpec`
asks for that, for unit mass, and for consistent work counters on every run
(`Accounted`). The costed decoder charges both target calls and draft tokens,
including proposals discarded after a rejection.
-/

namespace RelOL.Prob.Speculative

open scoped ENNReal

variable {α β γ : Type}

/-- Agreement after observing the concrete side. -/
def observedBy (observe : β → γ) : Generic.RAssn Weight γ β :=
  fun μ ν => pushforward observe ν = μ

/-- Work invariants of a complete run with budget `n`. -/
structure Accounted (width : List α → ℕ → ℕ) (n : ℕ) (result : Run α) : Prop where
  emitted : result.emittedTokens = n
  rounds_le : result.targetCalls ≤ n
  traces : ∀ trace ∈ result.rounds,
    trace.accepted ≤ trace.drafted ∧ 0 < trace.emitted ∧
      (trace.corrected && trace.bonus) = false ∧ ∃ h m, trace.drafted = width h m

/-- Output agreement, unit mass, output length and accounting. -/
def resultSpec (width : List α → ℕ → ℕ) (n : ℕ) (h : List α) : RAssn (List α) (Run α) :=
  fun μ ν => couple (fun tokens result => tokens = result.tokens) μ ν ∧
    massEq 1 1 μ ν ∧
    ∀ result ∈ Weight.support ν,
      result.tokens.length = h.length + n ∧ Accounted width n result

/-- Model each target verification and each sampled draft token at a fixed price. -/
noncomputable def operationCost (callPrice draftPrice : ℝ≥0∞) (result : Run α) : ℝ≥0∞ :=
  callPrice * result.targetCalls + draftPrice * result.draftTokens

/-- Every run finishes within the token budget, so its trace records all the work. -/
noncomputable def costedRun (p q : Model α) (width : List α → ℕ → ℕ) (n : ℕ)
    (callPrice draftPrice : ℝ≥0∞) : CostedKernel (List α) (Run α) :=
  ⟨run p q width n, fun h => Weight.expectation (run p q width n h)
    (operationCost callPrice draftPrice)⟩

end RelOL.Prob.Speculative
