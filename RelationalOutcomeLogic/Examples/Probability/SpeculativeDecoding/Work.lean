import RelationalOutcomeLogic.Examples.Probability.SpeculativeDecoding.Decoder

/-!
# Work

The output law together with expected operation budgets, and exact operation
accounting.
-/

/-!
## Quantitative contracts retained through decoder recursion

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

variable {α β : Type}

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
      Weight.outcome_bind, Weight.pure_bind, hz, Nat.min_zero,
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
      simpa only [Weight.outcome_bind, Weight.pure_bind, quantitativeDecoderPost,
        decoderPost, observedBy] using hh
    simp only [quantitativeDecoderPost, decoderPost, observedBy,
      Weight.outcome_bind, Weight.pure_bind]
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
  simp only [Weight.outcome_bind, Weight.pure_bind, quantitativeDecoderPost,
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

/-!
## Exact operation accounting for buffered decoding

Counters refer to abstract batched target-verification rounds and draft-token
evaluations. They are not measurements of latency. These support theorems apply
to the actual pre-sampled decoder and charge proposals even when later discarded.
-/

namespace RelOL.Prob.Speculative

variable {α β : Type}

noncomputable section

theorem draftBlock_length (q : Model α) (h buffer : List α) (k : ℕ)
    (hb : buffer ∈ Weight.support (draftBlock q h k)) : buffer.length = k := by
  induction k generalizing h buffer with
  | zero =>
    have : buffer = [] := by simpa only [draftBlock, Weight.support_pure,
      Set.mem_singleton_iff] using hb
    simp [this]
  | succ k ih =>
    obtain ⟨x, _, hx⟩ := (Weight.mem_support_bind_iff _ _ _).mp hb
    obtain ⟨xs, hxs, hcons⟩ := (Weight.mem_support_bind_iff _ _ _).mp hx
    have : buffer = x :: xs := by simpa only [Weight.support_pure,
      Set.mem_singleton_iff] using hcons
    subst buffer
    simp only [List.length_cons, ih (h ++ [x]) xs hxs]

/-- The precise obligations at the boundary between verification rounds. -/
structure RoundExit (n : ℕ) (h buffer : List α) (drafted accepted : ℕ)
    (m : ℕ) (h' : List α) (trace : RoundTrace) : Prop where
  remaining_le : m ≤ n
  history_length : h'.length + m = h.length + n
  emitted : trace.emitted + m = accepted + n
  drafted_eq : trace.drafted = drafted
  accepted_le : trace.accepted ≤ accepted + buffer.length
  progress : 0 < n → m < n
  exclusive : (trace.corrected && trace.bonus) = false

/-- Every execution of a verifier leaves through a continuation satisfying the
same budget and trace accounting invariant, irrespective of acceptance choices. -/
theorem verifyBuffer_support (p q : Model α)
    (resume : ℕ → List α → RoundTrace → Weight β)
    (n : ℕ) (h buffer : List α) (drafted accepted : ℕ) (result : β)
    (hr : result ∈ Weight.support
      (verifyBuffer p q resume n h buffer drafted accepted)) :
    ∃ m h' trace, RoundExit n h buffer drafted accepted m h' trace ∧
      result ∈ Weight.support (resume m h' trace) := by
  induction n generalizing h buffer accepted with
  | zero =>
    refine ⟨0, h, ⟨drafted, accepted, false, false⟩, ?_, hr⟩
    constructor <;> simp [RoundTrace.emitted]
  | succ n ih =>
    cases buffer with
    | nil =>
      obtain ⟨y, _, hy⟩ := (Weight.mem_support_bind_iff _ _ _).mp hr
      refine ⟨n, h ++ [y], ⟨drafted, accepted, false, true⟩, ?_, hy⟩
      constructor <;> simp [RoundTrace.emitted] <;> omega
    | cons x xs =>
      obtain ⟨v, _, hv⟩ := (Weight.mem_support_bind_iff _ _ _).mp hr
      cases hb : v.1 with
      | false =>
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at hv
        refine ⟨n, h ++ [v.2], ⟨drafted, accepted, true, false⟩, ?_, hv⟩
        constructor <;> simp [RoundTrace.emitted] <;> omega
      | true =>
        simp only [hb, ↓reduceIte] at hv
        obtain ⟨m, h', trace, he, hr'⟩ := ih (h ++ [x]) xs (accepted + 1) hv
        refine ⟨m, h', trace, ?_, hr'⟩
        have hh := he.history_length
        have hm := he.remaining_le
        have hem := he.emitted
        have ha := he.accepted_le
        simp only [List.length_append, List.length_singleton] at hh
        constructor
        · omega
        · omega
        · omega
        · exact he.drafted_eq
        · simp only [List.length_cons]; omega
        · omega
        · exact he.exclusive

/-- Accounting invariant for a completed decoder execution. -/
structure Accounted (n : ℕ) (result : Run α) : Prop where
  emitted : result.emittedTokens = n
  rounds_le : result.targetCalls ≤ n
  traces : ∀ trace ∈ result.rounds,
    trace.accepted ≤ trace.drafted ∧ 0 < trace.emitted ∧
      (trace.corrected && trace.bonus) = false

/-- Each round makes progress, every emitted token is charged exactly once,
and discarded proposals remain charged to their original round. -/
theorem decode_accounted (p q : Model α) (width : List α → ℕ → ℕ)
    (r n : ℕ) (hn : n ≤ r) (h : List α) (result : Run α)
    (hr : result ∈ Weight.support (decode p q width r n h)) : Accounted n result := by
  induction r generalizing n h result with
  | zero =>
    have : n = 0 := Nat.eq_zero_of_le_zero hn
    subst n
    have : result = ⟨h, []⟩ := by simpa only [decode, Weight.support_pure,
      Set.mem_singleton_iff] using hr
    subst result
    constructor <;> simp [Run.emittedTokens, Run.targetCalls]
  | succ r ih =>
    cases n with
    | zero =>
      have : result = ⟨h, []⟩ := by simpa only [decode, Weight.support_pure,
        Set.mem_singleton_iff] using hr
      subst result
      constructor <;> simp [Run.emittedTokens, Run.targetCalls]
    | succ n =>
      obtain ⟨buffer, hb, hv⟩ := (Weight.mem_support_bind_iff _ _ _).mp hr
      obtain ⟨m, h', trace, he, hr'⟩ := verifyBuffer_support p q _
        (n + 1) h buffer (width h (n + 1)) 0 result hv
      obtain ⟨tail, htail, hresult⟩ := (Weight.mem_support_bind_iff _ _ _).mp hr'
      have hresult : result = Run.prepend trace tail := by
        simpa only [Weight.support_pure, Set.mem_singleton_iff] using hresult
      subst result
      have hm : m < n + 1 := he.progress (by omega)
      have hc := ih m (by omega) h' tail htail
      have hb := draftBlock_length q h buffer (width h (n + 1)) hb
      have hem := he.emitted
      have ha := he.accepted_le
      have hd := he.drafted_eq
      constructor
      · simp only [Run.emittedTokens, Run.prepend, List.map_cons, List.sum_cons]
        change trace.emitted + tail.emittedTokens = n + 1
        rw [hc.emitted]
        omega
      · simp only [Run.targetCalls, Run.prepend, List.length_cons]
        have ht := hc.rounds_le
        change tail.rounds.length ≤ m at ht
        omega
      · intro t ht
        simp only [Run.prepend, List.mem_cons] at ht
        rcases ht with rfl | ht
        · exact ⟨by omega, by omega, he.exclusive⟩
        · exact hc.traces t ht

/-- A uniform adaptive-width bound applies to every charged round, including a
round whose proposed suffix is later discarded or clipped by the token budget. -/
theorem decode_trace_bound (p q : Model α) (width : List α → ℕ → ℕ)
    (K : ℕ) (hwidth : ∀ h n, width h n ≤ K)
    (r n : ℕ) (h : List α) (result : Run α)
    (hr : result ∈ Weight.support (decode p q width r n h)) :
    ∀ trace ∈ result.rounds, trace.drafted ≤ K := by
  induction r generalizing n h result with
  | zero =>
    have : result = ⟨h, []⟩ := by simpa only [decode, Weight.support_pure,
      Set.mem_singleton_iff] using hr
    subst result
    simp
  | succ r ih =>
    cases n with
    | zero =>
      have : result = ⟨h, []⟩ := by simpa only [decode, Weight.support_pure,
        Set.mem_singleton_iff] using hr
      subst result
      simp
    | succ n =>
      obtain ⟨buffer, _, hv⟩ := (Weight.mem_support_bind_iff _ _ _).mp hr
      obtain ⟨m, h', trace, he, hr'⟩ := verifyBuffer_support p q _
        (n + 1) h buffer (width h (n + 1)) 0 result hv
      obtain ⟨tail, htail, hresult⟩ := (Weight.mem_support_bind_iff _ _ _).mp hr'
      have hresult : result = Run.prepend trace tail := by
        simpa only [Weight.support_pure, Set.mem_singleton_iff] using hresult
      subst result
      intro t ht
      simp only [Run.prepend, List.mem_cons] at ht
      rcases ht with rfl | ht
      · rw [he.drafted_eq]
        exact hwidth _ _
      · exact ih m h' tail htail t ht

private theorem sum_drafted_le (traces : List RoundTrace) (K : ℕ)
    (hb : ∀ t ∈ traces, t.drafted ≤ K) :
    (traces.map RoundTrace.drafted).sum ≤ K * traces.length := by
  induction traces with
  | nil => simp
  | cons t ts ih =>
    have ht := hb t (by simp)
    have hs := ih (fun t hm => hb t (by simp [hm]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

/-- Pathwise bound on all draft evaluations, including discarded work. -/
theorem decode_draft_bound (p q : Model α) (width : List α → ℕ → ℕ)
    (K : ℕ) (hwidth : ∀ h n, width h n ≤ K)
    (r n : ℕ) (hn : n ≤ r) (h : List α) (result : Run α)
    (hr : result ∈ Weight.support (decode p q width r n h)) :
    result.draftTokens ≤ K * n := by
  have hb := sum_drafted_le result.rounds K
    (decode_trace_bound p q width K hwidth r n h result hr)
  exact hb.trans (Nat.mul_le_mul_left K (decode_accounted p q width r n hn h result hr).rounds_le)

/-- Fixed-width drafting is a specialization of the adaptive accounting theorem. -/
theorem fixed_draft_bound (p q : Model α) (K n : ℕ) (h : List α) (result : Run α)
    (hr : result ∈ Weight.support (run p q (fixedWidth K) n h)) :
    result.draftTokens ≤ K * n :=
  decode_draft_bound p q (fixedWidth K) K (fun _ _ => Nat.min_le_left _ _)
    n n le_rfl h result hr

open scoped ENNReal

/-- Expected abstract target-verification rounds are at most the token budget. -/
theorem expected_targetCalls_le (p q : Model α) (width : List α → ℕ → ℕ)
    (n : ℕ) (h : List α) :
    Weight.expectation (run p q width n h) (fun r => (r.targetCalls : ℝ≥0∞)) ≤ n := by
  apply Weight.expectation_le_of_bound (run_isProbability p q width n h)
  intro result hr
  exact_mod_cast (decode_accounted p q width n n le_rfl h result hr).rounds_le

/-- Expected work includes every sampled draft token, even rejected suffixes. -/
theorem expected_draftTokens_le (p q : Model α) (width : List α → ℕ → ℕ)
    (K : ℕ) (hwidth : ∀ h n, width h n ≤ K) (n : ℕ) (h : List α) :
    Weight.expectation (run p q width n h) (fun r => (r.draftTokens : ℝ≥0∞)) ≤
      (K * n : ℕ) := by
  apply Weight.expectation_le_of_bound (run_isProbability p q width n h)
  intro result hr
  exact_mod_cast decode_draft_bound p q width K hwidth n n le_rfl h result hr

/-- A perfect draft consumes each proposal, then obtains one bonus token.
The accumulated acceptance count is reflected in the final round boundary. -/
theorem delayed_perfect (p : Model α)
    (resume : ℕ → List α → RoundTrace → Weight β)
    (k : ℕ) (h : List α) (drafted accepted : ℕ) :
    delayed p p resume (k + 1) h k drafted accepted =
      Weight.bind (autoregressive p (k + 1) h)
        (fun out => resume 0 out ⟨drafted, accepted + k, false, true⟩) := by
  induction k generalizing h accepted with
  | zero =>
    simp only [delayed, autoregressive, Weight.bind_assoc, Weight.pure_bind,
      Nat.add_zero]
  | succ k ih =>
    simp only [delayed, step_self, bind_pushforward, ↓reduceIte]
    rw [autoregressive, Weight.bind_assoc]
    apply congrArg (Weight.bind (p h).weight)
    funext x
    simpa only [Nat.add_assoc, Nat.add_comm 1 k] using ih (h ++ [x]) (accepted + 1)

/-- An arbitrary perfect width-`k` draft emits `k+1` exact target tokens in one
batched target-verification call, with exactly `k` draft evaluations. -/
theorem perfect_single_round (p : Model α) (k : ℕ) (h : List α) :
    run p p (fixedWidth k) (k + 1) h =
      pushforward (fun out => (⟨out, [⟨k, k, false, true⟩]⟩ : Run α))
        (autoregressive p (k + 1) h) := by
  have hwidth : fixedWidth k h (k + 1) = k := Nat.min_eq_left (by omega)
  simp only [run, decode, hwidth]
  rw [buffered_eq_delayed, delayed_perfect]
  simp only [decode_zero_budget, pushforward_pure, Run.prepend, Nat.zero_add]
  rfl

/-- Exact expected cost of the perfect-draft batching witness. -/
theorem expected_perfect_single_round_calls (p : Model α) (k : ℕ) (h : List α) :
    Weight.expectation (run p p (fixedWidth k) (k + 1) h)
      (fun result => (result.targetCalls : ℝ≥0∞)) = 1 := by
  rw [perfect_single_round, pushforward, Weight.expectation_bind]
  simp only [Weight.expectation_pure, Run.targetCalls, List.length_cons,
    List.length_nil, Nat.zero_add, Nat.cast_one]
  rw [Weight.expectation_const, autoregressive_isProbability, one_mul]

/-- With a perfect draft, one proposal plus its target bonus emits two tokens in
one target-verification round. This equality retains the exact output law and
the entire accounting trace, not just an upper bound on its expectation. -/
theorem perfect_two_token_run (p : Model α) (h : List α) :
    run p p (fixedWidth 1) 2 h =
      pushforward (fun out => (⟨out, [⟨1, 1, false, true⟩]⟩ : Run α))
        (autoregressive p 2 h) := perfect_single_round p 1 h

/-- A concrete strict saving: two exact target-distributed tokens cost one
abstract target-verification call with a perfect width-one draft. -/
theorem expected_perfect_two_token_calls (p : Model α) (h : List α) :
    Weight.expectation (run p p (fixedWidth 1) 2 h)
      (fun result => (result.targetCalls : ℝ≥0∞)) = 1 :=
  expected_perfect_single_round_calls p 1 h

/-- A completed one-token run has exactly one target-verification round. -/
theorem Accounted.one_target_call {result : Run α} (ha : Accounted 1 result) :
    result.targetCalls = 1 := by
  cases hrounds : result.rounds with
  | nil =>
    have he := ha.emitted
    simp [Run.emittedTokens, hrounds] at he
  | cons trace tail =>
    have hb := ha.rounds_le
    simp only [Run.targetCalls, hrounds, List.length_cons] at hb ⊢
    omega

private theorem calls_prepend_one (trace : RoundTrace) (μ : Weight (Run α))
    (hμ : Weight.IsProbability μ) (ha : ∀ result ∈ Weight.support μ, Accounted 1 result) :
    pushforward Run.targetCalls (pushforward (Run.prepend trace) μ) = Weight.pure 2 := by
  change Weight.bind (pushforward (Run.prepend trace) μ)
    (fun result => Weight.pure result.targetCalls) = _
  rw [bind_pushforward]
  change Weight.bind μ (fun result => Weight.pure (result.targetCalls + 1)) = _
  trans Weight.bind μ (fun _ => Weight.pure 2)
  · apply Weight.bind_congr_on_support
    intro result hr
    rw [(ha result hr).one_target_call]
  · exact Weight.bind_const_of_isProbability μ hμ _

/-- The complete two-token run costs one call on first acceptance and two on
first rejection, independently of how its remaining token is produced. -/
theorem two_token_targetCalls (p q : Model α) (h : List α) :
    pushforward Run.targetCalls (run p q (fixedWidth 1) 2 h) =
      pushforward (fun v : Bool × α => if v.1 then 1 else 2) (step (p h) (q h)) := by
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
  · simp only [Bool.false_eq_true, if_false]
    rw [calls_prepend_one _ _ (decode_isProbability p q _ 1 1 le_rfl _)
      (fun result hr => decode_accounted p q _ 1 1 le_rfl _ result hr)]
  · simp only [if_true]
    rw [pushforward_bind]
    simp only [decode, pushforward_pure, Run.targetCalls, Run.prepend,
      List.length_cons, List.length_nil, Nat.zero_add]
    exact Weight.bind_const_of_isProbability _ (p _).normalized _

/-- Exact expected target-call cost for arbitrary, potentially imperfect drafts.
The saving over two autoregressive calls is their accepted overlap mass. -/
theorem expected_two_token_calls (p q : Model α) (h : List α) :
    Weight.expectation (run p q (fixedWidth 1) 2 h)
      (fun result => (result.targetCalls : ℝ≥0∞)) =
        1 + rejectionMass (p h) (q h) := by
  have ho := congrArg (fun μ : Weight ℕ =>
    Weight.expectation μ (fun n => (n : ℝ≥0∞))) (two_token_targetCalls p q h)
  simp only [pushforward, Weight.expectation_bind, Weight.expectation_pure] at ho
  rw [ho]
  unfold Weight.expectation
  rw [ENNReal.tsum_prod']
  simp only [tsum_bool, Bool.false_eq_true, ↓reduceIte, Nat.cast_ofNat,
    Nat.cast_one, step_apply_true, step_apply_false, mul_one, ENNReal.tsum_mul_right]
  change rejectionMass (p h) (q h) * 2 + acceptanceMass (p h) (q h) = _
  calc
    _ = (acceptanceMass (p h) (q h) + rejectionMass (p h) (q h)) +
        rejectionMass (p h) (q h) := by ring
    _ = _ := by rw [acceptance_add_rejection]

end
end RelOL.Prob.Speculative

/-!
## Complete-run relational outcome contracts for speculative decoding

The complete-run contract combines target-distributed payloads with normalization
and accounting of the actual eager-buffer trace. Decoder correctness consumes the
rule-derived local split in `Sampler`; this part assembles its final
observable and accounting consequences into one pRelOL postcondition.
-/

namespace RelOL.Prob.Speculative

variable {α : Type}

noncomputable section

/-- Output agreement, completion, and exact trace accounting in one postcondition. -/
def resultSpec (n : ℕ) (h : List α) : RAssn (List α) (Run α) :=
  fun μ ν => couple (fun tokens result => tokens = result.tokens) μ ν ∧
    massEq 1 1 μ ν ∧
    ∀ result ∈ Weight.support ν,
      result.tokens.length = h.length + n ∧ Accounted n result

theorem run_outcome_contract (p q : Model α) (width : List α → ℕ → ℕ)
    (n : ℕ) (h : List α) :
    resultSpec n h (autoregressive p n h) (run p q width n h) := by
  refine ⟨?_, ⟨autoregressive_isProbability p n h,
    run_isProbability p q width n h⟩, ?_⟩
  · rw [← run_output p q width n h]
    have hc := (coupled_eq_iff.mpr (rfl : run p q width n h = run p q width n h)).pushforward
      (S := fun tokens result => tokens = result.tokens)
      Run.tokens id (fun a b hab => congrArg Run.tokens hab)
    simpa only [couple, pushforward, id_eq, Weight.bind_pure] using hc
  · intro result hr
    exact ⟨decode_length p q width n n le_rfl h result hr,
      decode_accounted p q width n n le_rfl h result hr⟩

/-- The complete buffered program satisfies the same pRelOL judgment used by
the rest of the development, instantiated with its denotational kernels. -/
theorem decoder_outcome_quad (p q : Model α) (width : List α → ℕ → ℕ)
    (n : ℕ) (h : List α) :
    quadSem (fun μ => Weight.bind μ (autoregressive p n))
      (fun μ => Weight.bind μ (run p q width n))
      (exactly (Weight.pure h) (Weight.pure h)) (resultSpec n h) := by
  rintro μ ν ⟨rfl, rfl⟩
  simpa only [Weight.pure_bind] using run_outcome_contract p q width n h

end
end RelOL.Prob.Speculative
