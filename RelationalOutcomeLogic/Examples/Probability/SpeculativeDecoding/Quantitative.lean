import RelationalOutcomeLogic.Examples.Probability.SpeculativeDecoding.DecoderRules
import RelationalOutcomeLogic.Algebra.ENNReal.Expectation

/-!
# Quantitative contracts retained through decoder recursion

The indexed recursion postcondition retains the target output law and expected
operation budgets together. Each buffered round reconstructs the delayed verifier
and consumes an arbitrary continuation's quantitative contract. No theorem about
a completed decoder's accounting or expected work is used as a premise.

The costs count abstract target-verification rounds and draft-token evaluations,
including proposals subsequently discarded. The bounds are conservative and do
not claim an acceptance-sensitive speedup or a physical latency guarantee.
-/

namespace RelOL.Prob.Speculative

open scoped ENNReal

variable {α β : Type*}

noncomputable section

/-- A nonnegative combination of the two operation counters. Infinite prices
are permitted; in particular a zero operation count has zero cost. -/
def operationCost (callPrice draftPrice : ℝ≥0∞) (result : Run α) : ℝ≥0∞ :=
  callPrice * result.targetCalls + draftPrice * result.draftTokens

@[simp] theorem operationCost_empty (callPrice draftPrice : ℝ≥0∞) (h : List α) :
    operationCost callPrice draftPrice (⟨h, []⟩ : Run α) = 0 := by
  simp [operationCost, Run.targetCalls, Run.draftTokens]

/-- Recording a completed round charges its work once, independently of which
proposals were accepted. -/
theorem operationCost_prepend (callPrice draftPrice : ℝ≥0∞)
    (trace : RoundTrace) (result : Run α) :
    operationCost callPrice draftPrice (Run.prepend trace result) =
      callPrice + draftPrice * trace.drafted + operationCost callPrice draftPrice result := by
  simp only [operationCost, Run.prepend, Run.targetCalls, Run.draftTokens,
    List.length_cons, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
  ring

/-- Local expectation law for charging a round. A nonnormalized continuation
scales the round charge by its mass; this factor cannot be dropped. -/
theorem expectation_operationCost_prepend (callPrice draftPrice : ℝ≥0∞)
    (trace : RoundTrace) (μ : Weight (Run α)) :
    Weight.expectation (pushforward (Run.prepend trace) μ) (operationCost callPrice draftPrice) =
      Weight.mass μ * (callPrice + draftPrice * trace.drafted) +
        Weight.expectation μ (operationCost callPrice draftPrice) := by
  rw [pushforward, Weight.expectation_bind]
  simp_rw [Weight.expectation_pure, operationCost_prepend]
  rw [Weight.expectation_add_cost, Weight.expectation_const]

/-- Normalized continuations pay the round charge exactly once. -/
theorem expectation_operationCost_prepend_of_probability (callPrice draftPrice : ℝ≥0∞)
    (trace : RoundTrace) (μ : Weight (Run α)) (hμ : Weight.IsProbability μ) :
    Weight.expectation (pushforward (Run.prepend trace) μ) (operationCost callPrice draftPrice) =
      callPrice + draftPrice * trace.drafted +
        Weight.expectation μ (operationCost callPrice draftPrice) := by
  rw [expectation_operationCost_prepend, hμ, one_mul]

/-- A verifier uses its continuation only within the supplied remaining budget.
This local quantitative rule does not inspect any completed decoder. -/
theorem delayed_expectation_le (p q : Model α)
    (resume : ℕ → List α → RoundTrace → Weight β) (cost : β → ℝ≥0∞)
    (n : ℕ) (drafted : ℕ) (budget : ℝ≥0∞)
    (hresume : ∀ m ≤ n, ∀ h trace, trace.drafted = drafted →
      Weight.expectation (resume m h trace) cost ≤ budget)
    (h : List α) (pending accepted : ℕ) :
    Weight.expectation (delayed p q resume n h pending drafted accepted) cost ≤ budget := by
  induction n generalizing h pending accepted with
  | zero => exact hresume 0 le_rfl h _ rfl
  | succ n ih =>
    cases pending with
    | zero =>
      rw [delayed, Weight.expectation_bind]
      apply Weight.expectation_le_of_bound (p h).normalized
      intro y _
      exact hresume n (by omega) _ _ rfl
    | succ pending =>
      rw [delayed, Weight.expectation_bind]
      apply Weight.expectation_le_of_bound (step_isProbability _ _)
      intro v _
      cases hb : v.1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact hresume n (by omega) _ _ rfl
      | true =>
        simp only [↓reduceIte]
        exact ih (fun m hm => hresume m (by omega)) _ _ _

/-- A nonempty round consumes at least one token before resuming. Consequently
only strictly smaller continuation budgets are needed. -/
theorem delayed_positive_expectation_le (p q : Model α)
    (resume : ℕ → List α → RoundTrace → Weight β) (cost : β → ℝ≥0∞)
    (n drafted : ℕ) (budget : ℝ≥0∞)
    (hresume : ∀ m ≤ n, ∀ h trace, trace.drafted = drafted →
      Weight.expectation (resume m h trace) cost ≤ budget)
    (h : List α) (pending accepted : ℕ) :
    Weight.expectation (delayed p q resume (n + 1) h pending drafted accepted) cost ≤ budget := by
  cases pending with
  | zero =>
    rw [delayed, Weight.expectation_bind]
    apply Weight.expectation_le_of_bound (p h).normalized
    intro y _
    exact hresume n le_rfl _ _ rfl
  | succ pending =>
    rw [delayed, Weight.expectation_bind]
    apply Weight.expectation_le_of_bound (step_isProbability _ _)
    intro v _
    cases hb : v.1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact hresume n le_rfl _ _ rfl
    | true =>
      simp only [↓reduceIte]
      exact delayed_expectation_le p q resume cost n drafted budget hresume _ _ _

/-- Output agreement and all nonnegative linear work budgets are retained by
one indexed recursion judgment. -/
def quantitativeDecoderPost (p : Model α) (K : ℕ) (r : ℕ) (s : DecoderIndex α) :
    Generic.RAssn Weight (List α) (Run α) :=
  fun μ ν => decoderPost p r s μ ν ∧
    ∀ callPrice draftPrice : ℝ≥0∞,
      Weight.expectation ν (operationCost callPrice draftPrice) ≤
        (callPrice + draftPrice * K) * s.remaining

/-- Strengthened decoder derivation. Its induction hypothesis carries the
expected work bound, rather than adding accounting after an output-only proof. -/
theorem decoder_quantitative_quad_family (p q : Model α)
    (width : List α → ℕ → ℕ) (K : ℕ) (hwidth : ∀ h n, width h n ≤ K)
    (r : ℕ) (s : DecoderIndex α) :
    Generic.quad (decoderInput r s)
      (fun s => autoregressive p (min r s.remaining) s.history)
      (fun s => decode p q width r s.remaining s.history)
      (quantitativeDecoderPost p K r s) := by
  apply Generic.quad_recursion_family (P := decoderInput) (Q := quantitativeDecoderPost p K)
    (F := fun r s => autoregressive p (min r s.remaining) s.history)
    (G := fun r s => decode p q width r s.remaining s.history)
    (layerF := targetDecoderLayer p) (layerG := bufferedDecoderLayer p q width)
  · intro r
    funext s
    rcases s with ⟨n, h⟩
    cases n with
    | zero => simp only [Nat.min_zero, autoregressive, targetDecoderLayer]
    | succ n => simp only [Nat.succ_min_succ, autoregressive, targetDecoderLayer]
  · intro r
    funext s
    rcases s with ⟨n, h⟩
    cases n <;> rfl
  · intro s μ ν hpre
    obtain ⟨hzero, rfl, rfl⟩ := hpre
    have hz : s.remaining = 0 := Nat.eq_zero_of_le_zero hzero
    simp only [quantitativeDecoderPost, decoderPost, observedBy,
      Generic.weight_bind_eq, Weight.pure_bind, hz, Nat.min_zero,
      autoregressive, decode, pushforward_pure,
      Weight.expectation_pure, operationCost_empty, Nat.cast_zero, mul_zero, le_refl,
      implies_true, and_self]
  · intro r k l hkl s μ ν hpre
    obtain ⟨hr, rfl, rfl⟩ := hpre
    have hlocal (t : DecoderIndex α) (ht : t.remaining ≤ r) :
        (k t = autoregressive p t.remaining t.history ∧
          pushforward Run.tokens (l t) = k t) ∧
        ∀ callPrice draftPrice : ℝ≥0∞,
          Weight.expectation (l t) (operationCost callPrice draftPrice) ≤
            (callPrice + draftPrice * K) * t.remaining := by
      have hh := hkl t (Weight.pure t) (Weight.pure t) ⟨ht, rfl, rfl⟩
      simpa only [Generic.weight_bind_eq, Weight.pure_bind, quantitativeDecoderPost,
        decoderPost, observedBy] using hh
    simp only [quantitativeDecoderPost, decoderPost, observedBy,
      Generic.weight_bind_eq, Weight.pure_bind]
    rcases s with ⟨n, h⟩
    cases n with
    | zero =>
      simp [targetDecoderLayer, bufferedDecoderLayer, autoregressive]
    | succ n =>
      have hn : n ≤ r := by simpa using hr
      have hleft : targetDecoderLayer p r k ⟨n + 1, h⟩ = autoregressive p (n + 1) h := by
        unfold targetDecoderLayer
        rw [autoregressive]
        apply congrArg (Weight.bind (p h).weight)
        funext x
        exact (hlocal ⟨n, h ++ [x]⟩ hn).1.1
      refine ⟨⟨hleft, ?_⟩, ?_⟩
      · rw [hleft]
        change pushforward Run.tokens
          (Weight.bind (draftBlock q h (width h (n + 1))) (fun buffer =>
            verifyBuffer p q (fun m h' trace => pushforward (Run.prepend trace) (l ⟨m, h'⟩))
              (n + 1) h buffer (width h (n + 1)) 0)) = _
        rw [buffered_eq_delayed]
        apply delayed_output
        intro m hm h' trace
        rw [pushforward_tokens_prepend]
        have hm' : m ≤ r := by simp only [Nat.pred_succ] at hm; omega
        exact (hlocal ⟨m, h'⟩ hm').1.2.trans (hlocal ⟨m, h'⟩ hm').1.1
      · intro callPrice draftPrice
        change Weight.expectation
          (Weight.bind (draftBlock q h (width h (n + 1))) (fun buffer =>
            verifyBuffer p q (fun m h' trace => pushforward (Run.prepend trace) (l ⟨m, h'⟩))
              (n + 1) h buffer (width h (n + 1)) 0)) _ ≤ _
        rw [buffered_eq_delayed]
        apply delayed_positive_expectation_le
        intro m hm h' trace hd
        have hm' : m ≤ r := by omega
        have hl := hlocal ⟨m, h'⟩ hm'
        have hprob : Weight.IsProbability (l ⟨m, h'⟩) := by
          have he := congrArg Weight.mass (hl.1.2.trans hl.1.1)
          rw [mass_pushforward, autoregressive_isProbability] at he
          exact he
        rw [expectation_operationCost_prepend_of_probability _ _ _ _ hprob, hd]
        calc
          _ ≤ (callPrice + draftPrice * K) + (callPrice + draftPrice * K) * m :=
            add_le_add (add_le_add_right (mul_le_mul_right
              (show (width h (n + 1) : ℝ≥0∞) ≤ K by exact_mod_cast hwidth h (n + 1))
              draftPrice) callPrice) (hl.2 callPrice draftPrice)
          _ ≤ (callPrice + draftPrice * K) + (callPrice + draftPrice * K) * n :=
            add_le_add_right (mul_le_mul_right
              (show (m : ℝ≥0∞) ≤ n by exact_mod_cast hm) _) _
          _ = (callPrice + draftPrice * K) * (n + 1 : ℕ) := by
            rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_comm]

/-- Public complete-run contract extracted from the strengthened recursion. -/
theorem run_quantitative_contract (p q : Model α) (width : List α → ℕ → ℕ)
    (K : ℕ) (hwidth : ∀ h n, width h n ≤ K) (n : ℕ) (h : List α) :
    pushforward Run.tokens (run p q width n h) = autoregressive p n h ∧
      ∀ callPrice draftPrice : ℝ≥0∞,
        Weight.expectation (run p q width n h) (operationCost callPrice draftPrice) ≤
          (callPrice + draftPrice * K) * n := by
  have hh := decoder_quantitative_quad_family p q width K hwidth n ⟨n, h⟩
    (Weight.pure ⟨n, h⟩) (Weight.pure ⟨n, h⟩) ⟨le_rfl, rfl, rfl⟩
  simp only [Generic.weight_bind_eq, Weight.pure_bind, quantitativeDecoderPost,
    decoderPost, observedBy, Nat.min_self] at hh
  exact ⟨hh.1.2, hh.2⟩

/-- Both counters are projections of the same quantitative recursion contract.
The target law and expected budgets are established together. -/
theorem run_quantitative_bounds (p q : Model α) (width : List α → ℕ → ℕ)
    (K : ℕ) (hwidth : ∀ h n, width h n ≤ K) (n : ℕ) (h : List α) :
    pushforward Run.tokens (run p q width n h) = autoregressive p n h ∧
      Weight.expectation (run p q width n h) (fun result => (result.targetCalls : ℝ≥0∞)) ≤ n ∧
      Weight.expectation (run p q width n h) (fun result => (result.draftTokens : ℝ≥0∞)) ≤
        (K : ℝ≥0∞) * n := by
  have hc := run_quantitative_contract p q width K hwidth n h
  refine ⟨hc.1, ?_, ?_⟩
  · simpa only [Weight.expectation, operationCost, one_mul, zero_mul, add_zero] using hc.2 1 0
  · simpa only [Weight.expectation, operationCost, one_mul, zero_mul, zero_add] using hc.2 0 1

end
end RelOL.Prob.Speculative
