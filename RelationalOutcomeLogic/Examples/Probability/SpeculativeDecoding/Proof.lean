import RelationalOutcomeLogic.Examples.Probability.SpeculativeDecoding.Spec

/-!
# Speculative decoding: the proof

* `buffered_eq_delayed`: verifying a buffer sampled up front has the same law as
  sampling each proposal when it is verified. The invariant `expansion` rebuilds
  the unsampled part of the buffer from the draft model. One transition is
  checked by hand (`local_square`); the reconstruction and bounded-recursion
  rules give the rest.
* `decoder_quad_family`: the decoder against ordinary decoding, by the indexed
  bounded-recursion rule. Each verification step uses the sampler contract.
* `decoder_cost_quad` combines the output law and the work counters from
  `decode_accounted`. A continuation can charge the emitted tokens using the
  ordinary decoder's distribution.
-/

namespace RelOL.Prob.Speculative

open scoped ENNReal

variable {α β γ δ σ : Type}

noncomputable section

theorem autoregressive_isProbability (p : Model α) (n : ℕ) (h : List α) :
    Weight.IsProbability (autoregressive p n h) := by
  induction n generalizing h with
  | zero => exact Weight.isProbability_pure _
  | succ n ih => exact (p h).normalized.bind (fun x => ih (h ++ [x]))

theorem draftBlock_isProbability (q : Model α) (h : List α) (k : ℕ) :
    Weight.IsProbability (draftBlock q h k) := by
  induction k generalizing h with
  | zero => exact Weight.isProbability_pure _
  | succ k ih =>
    apply (q h).normalized.bind
    intro x
    simpa only [Weight.IsProbability, mass_pushforward] using ih (h ++ [x])

theorem autoregressive_length (p : Model α) (n : ℕ) (h out : List α)
    (hout : out ∈ Weight.support (autoregressive p n h)) :
    out.length = h.length + n := by
  induction n generalizing h with
  | zero =>
    have : out = h := by simpa only [autoregressive, Weight.support_pure,
      Set.mem_singleton_iff] using hout
    simp [this]
  | succ n ih =>
    obtain ⟨x, _, hx⟩ := (Weight.mem_support_bind_iff _ _ _).mp hout
    have := ih (h ++ [x]) hx
    simp only [List.length_append, List.length_singleton] at this
    omega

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

/-! ## Sampled buffers, by reconstruction -/

namespace BufferRefinement

/-- Verifier state with `pending` proposals not yet sampled. -/
structure Pending (α : Type) where
  history : List α
  pending : ℕ
  drafted : ℕ
  accepted : ℕ

/-- Verifier state with the proposals already sampled. -/
structure Buffered (α : Type) where
  history : List α
  buffer : List α
  drafted : ℕ
  accepted : ℕ

/-- Rebuild the sampled buffer from the draft model. -/
def expansion (q : Model α) (s : Pending α) : Weight (Buffered α) :=
  pushforward (fun buffer => ⟨s.history, buffer, s.drafted, s.accepted⟩)
    (draftBlock q s.history s.pending)

/-- One step of `delayed`: continue, or finish. -/
def abstractStep (p q : Model α) (resume : ℕ → List α → RoundTrace → Weight β)
    (n : ℕ) (s : Pending α) : Weight (Sum (Pending α) β) :=
  match s.pending with
  | 0 => Weight.bind (p s.history).weight (fun y =>
      pushforward Sum.inr
        (resume n (s.history ++ [y]) ⟨s.drafted, s.accepted, false, true⟩))
  | k + 1 => Weight.bind (step (p s.history) (q s.history)) (fun v =>
      if v.1 then Weight.pure (.inl ⟨s.history ++ [v.2], k, s.drafted, s.accepted + 1⟩)
      else pushforward Sum.inr
        (resume n (s.history ++ [v.2]) ⟨s.drafted, s.accepted, true, false⟩))

/-- One step of `verifyBuffer`: consume the head of the buffer. -/
def concreteStep (p q : Model α) (resume : ℕ → List α → RoundTrace → Weight β)
    (n : ℕ) (s : Buffered α) : Weight (Sum (Buffered α) β) :=
  match s.buffer with
  | [] => Weight.bind (p s.history).weight (fun y =>
      pushforward Sum.inr
        (resume n (s.history ++ [y]) ⟨s.drafted, s.accepted, false, true⟩))
  | x :: xs => Weight.bind (verify (p s.history) (q s.history) x) (fun v =>
      if v.1 then Weight.pure (.inl ⟨s.history ++ [x], xs, s.drafted, s.accepted + 1⟩)
      else pushforward Sum.inr
        (resume n (s.history ++ [v.2]) ⟨s.drafted, s.accepted, true, false⟩))

private theorem return_reconstruct (q : Model α) (μ : Weight β) :
    Weight.bind (pushforward (Sum.inr : β → Sum (Pending α) β) μ)
      (Generic.extendReconstruction (expansion q)) =
      pushforward (Sum.inr : β → Sum (Buffered α) β) μ := by
  simp only [bind_pushforward, Generic.extendReconstruction]
  rfl

/-- The one hand-checked square: after acceptance the rest of the buffer keeps
its conditional law; after rejection it is discarded. -/
theorem local_square (p q : Model α)
    (resume : ℕ → List α → RoundTrace → Weight β) (n : ℕ) (s : Pending α) :
    Weight.bind (expansion q s) (concreteStep p q resume n) =
      Weight.bind (abstractStep p q resume n s)
        (Generic.extendReconstruction (expansion q)) := by
  rcases s with ⟨h, k, drafted, accepted⟩
  cases k with
  | zero =>
    simp only [expansion, draftBlock, pushforward_pure, Weight.pure_bind,
      concreteStep, abstractStep, Weight.bind_assoc, return_reconstruct]
  | succ k =>
    simp only [expansion, bind_pushforward, draftBlock, Weight.bind_assoc,
      concreteStep, abstractStep, step]
    apply congrArg (Weight.bind (q h).weight)
    funext x
    rw [Weight.bind_comm]
    apply Weight.bind_congr_on_support
    intro v hv
    rcases v with ⟨b, y⟩
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, return_reconstruct]
      exact Weight.bind_const_of_isProbability _ (draftBlock_isProbability q (h ++ [x]) k) _
    | true =>
      have hy := verify_accepts_same (p h) (q h) x y hv
      subst y
      simp only [↓reduceIte, Weight.pure_bind, Generic.extendReconstruction,
        Weight.outcome_bind, Weight.outcome_pure, expansion, bind_pushforward]

def abstractLayer (p q : Model α) (resume : ℕ → List α → RoundTrace → Weight β)
    (n : ℕ) (k : Pending α → Weight β) (s : Pending α) : Weight β :=
  Weight.bind (abstractStep p q resume n s) (Generic.dispatch k)

def concreteLayer (p q : Model α) (resume : ℕ → List α → RoundTrace → Weight β)
    (n : ℕ) (k : Buffered α → Weight β) (s : Buffered α) : Weight β :=
  Weight.bind (concreteStep p q resume n s) (Generic.dispatch k)

/-- One layer: the square, then any continuations that meet the invariant. -/
theorem layer_quad (p q : Model α)
    (resume : ℕ → List α → RoundTrace → Weight β) (n : ℕ)
    (k : Pending α → Weight β) (l : Buffered α → Weight β)
    (hkl : Generic.quad (Generic.lifted (expansion q)) k l
      (Generic.lifted (Weight.pure : β → Weight β))) :
    Generic.quad (Generic.lifted (expansion q))
      (abstractLayer p q resume n k) (concreteLayer p q resume n l)
      (Generic.lifted (Weight.pure : β → Weight β)) :=
  Generic.quad_seq (Generic.quad_lifted (local_square p q resume n))
    (Generic.quad_lifted_dispatch hkl)

theorem abstract_unfold (p q : Model α)
    (resume : ℕ → List α → RoundTrace → Weight β) (n : ℕ) :
    (fun s : Pending α => delayed p q resume (n + 1) s.history s.pending s.drafted s.accepted) =
      abstractLayer p q resume n
        (fun s => delayed p q resume n s.history s.pending s.drafted s.accepted) := by
  funext s
  rcases s with ⟨h, k, drafted, accepted⟩
  cases k with
  | zero =>
    simp [abstractLayer, abstractStep, delayed, Weight.bind_assoc,
      bind_pushforward, Generic.dispatch]
  | succ k =>
    simp only [abstractLayer, abstractStep, delayed, Weight.bind_assoc]
    apply congrArg (Weight.bind (step (p h) (q h)))
    funext v
    cases v.1 <;> simp [Weight.pure_bind, bind_pushforward, Generic.dispatch]

theorem concrete_unfold (p q : Model α)
    (resume : ℕ → List α → RoundTrace → Weight β) (n : ℕ) :
    (fun s : Buffered α =>
      verifyBuffer p q resume (n + 1) s.history s.buffer s.drafted s.accepted) =
      concreteLayer p q resume n
        (fun s => verifyBuffer p q resume n s.history s.buffer s.drafted s.accepted) := by
  funext s
  rcases s with ⟨h, buffer, drafted, accepted⟩
  cases buffer with
  | nil =>
    simp [concreteLayer, concreteStep, verifyBuffer, Weight.bind_assoc,
      bind_pushforward, Generic.dispatch]
  | cons x xs =>
    simp only [concreteLayer, concreteStep, verifyBuffer, Weight.bind_assoc]
    apply congrArg (Weight.bind (verify (p h) (q h) x))
    funext v
    cases v.1 <;> simp [Weight.pure_bind, bind_pushforward, Generic.dispatch]

/-- The verifier refines `delayed` on every mixture of pending states, by the
bounded-recursion rule. -/
theorem verifier_quad (p q : Model α)
    (resume : ℕ → List α → RoundTrace → Weight β) (n : ℕ) :
    Generic.quad (Generic.lifted (expansion q))
      (fun s => delayed p q resume n s.history s.pending s.drafted s.accepted)
      (fun s => verifyBuffer p q resume n s.history s.buffer s.drafted s.accepted)
      (Generic.lifted (Weight.pure : β → Weight β)) := by
  apply Generic.quad_recursion (fun _ => Generic.lifted (expansion q))
    (Generic.lifted Weight.pure)
    (fun n s => delayed p q resume n s.history s.pending s.drafted s.accepted)
    (fun n s => verifyBuffer p q resume n s.history s.buffer s.drafted s.accepted)
    (abstractLayer p q resume) (concreteLayer p q resume)
    (abstract_unfold p q resume) (concrete_unfold p q resume) ?_ ?_ n
  · apply Generic.quad_lifted
    intro s
    simp only [Weight.outcome_bind, expansion, bind_pushforward, delayed, verifyBuffer,
      Weight.bind_pure]
    exact Weight.bind_const_of_isProbability _
      (draftBlock_isProbability q s.history s.pending) _
  · exact layer_quad p q resume

end BufferRefinement

/-- Verifying a sampled buffer equals sampling proposals on demand. -/
theorem buffered_eq_delayed (p q : Model α)
    (resume : ℕ → List α → RoundTrace → Weight β)
    (n : ℕ) (h : List α) (k drafted accepted : ℕ) :
    Weight.bind (draftBlock q h k)
      (fun buffer => verifyBuffer p q resume n h buffer drafted accepted) =
      delayed p q resume n h k drafted accepted := by
  have hj := BufferRefinement.verifier_quad p q resume n
    (Weight.pure ⟨h, k, drafted, accepted⟩)
    (BufferRefinement.expansion q ⟨h, k, drafted, accepted⟩)
    (Generic.lifted_pure _ _)
  simpa only [Generic.lifted, Weight.outcome_bind, Weight.pure_bind,
    Weight.bind_pure, BufferRefinement.expansion, bind_pushforward] using hj

/-! ## Output law, by indexed bounded recursion -/

/-- Observations agree before sequencing, and each concrete continuation refines
its abstract one, so observations agree after. -/
theorem quad_observed_continuation (project : δ → α) (observe : β → γ)
    (k : α → Weight γ) (l : δ → Weight β)
    (h : ∀ v, pushforward observe (l v) = k (project v)) :
    Generic.quad (observedBy project) k l (observedBy observe) := by
  intro μ ν hμν
  change pushforward observe (Weight.bind ν l) = Weight.bind μ k
  rw [pushforward_bind]
  simp_rw [h]
  rw [← bind_pushforward project ν k, show pushforward project ν = μ from hμν]

/-- A sampler that refines `μ` through `project`, followed by refining
continuations, by the sequencing rule. -/
theorem quad_observed_sequence (s : σ) (μ : Weight α) (ν : Weight δ)
    (project : δ → α) (observe : β → γ)
    (hsample : pushforward project ν = μ)
    (k : α → Weight γ) (l : δ → Weight β)
    (hcontinue : ∀ v, pushforward observe (l v) = k (project v)) :
    Generic.quad (Generic.exactly (Weight.pure s) (Weight.pure s))
      (fun _ => Weight.bind μ k) (fun _ => Weight.bind ν l) (observedBy observe) := by
  have hs : Generic.quad (Generic.exactly (Weight.pure s) (Weight.pure s))
      (fun _ : σ => μ) (fun _ : σ => ν) (observedBy project) := by
    rintro _ _ ⟨rfl, rfl⟩
    simpa only [Weight.outcome_bind, Weight.pure_bind, observedBy] using hsample
  exact Generic.quad_seq hs (quad_observed_continuation project observe k l hcontinue)

private theorem observed_sequence (s : σ) (μ : Weight α) (ν : Weight δ)
    (project : δ → α) (observe : β → γ)
    (hsample : pushforward project ν = μ)
    (k : α → Weight γ) (l : δ → Weight β)
    (hcontinue : ∀ v, pushforward observe (l v) = k (project v)) :
    pushforward observe (Weight.bind ν l) = Weight.bind μ k := by
  have hh := quad_observed_sequence s μ ν project observe hsample k l hcontinue
    (Weight.pure s) (Weight.pure s) ⟨rfl, rfl⟩
  simpa only [Weight.outcome_bind, Weight.pure_bind, observedBy] using hh

open BufferRefinement in
def delayInput (N n : ℕ) (s : Pending α) : Generic.RAssn Weight (Pending α) (Pending α) :=
  fun μ ν => n ≤ N ∧ Generic.exactly (Weight.pure s) (Weight.pure s) μ ν

open BufferRefinement in
def delayPost (p : Model α) (observe : β → List α) (n : ℕ) (s : Pending α) :
    Generic.RAssn Weight (List α) β :=
  fun μ ν => μ = autoregressive p n s.history ∧ observedBy observe μ ν

open BufferRefinement in
def targetDelayLayer (p : Model α) (_ : ℕ) (k : Pending α → Weight (List α))
    (s : Pending α) : Weight (List α) :=
  Weight.bind (p s.history).weight (fun x => k { s with history := s.history ++ [x] })

open BufferRefinement in
def verifierLayer (p q : Model α) (resume : ℕ → List α → RoundTrace → Weight β)
    (n : ℕ) (l : Pending α → Weight β) (s : Pending α) : Weight β :=
  match s.pending with
  | 0 => Weight.bind (p s.history).weight (fun y =>
      resume n (s.history ++ [y]) ⟨s.drafted, s.accepted, false, true⟩)
  | k + 1 => Weight.bind (step (p s.history) (q s.history)) (fun v =>
      if v.1 then l ⟨s.history ++ [v.2], k, s.drafted, s.accepted + 1⟩
      else resume n (s.history ++ [v.2]) ⟨s.drafted, s.accepted, true, false⟩)

open BufferRefinement in
/-- `delayed` against ordinary decoding, for continuations that are correct
below budget `N`. -/
theorem delayed_quad_family (p q : Model α)
    (resume : ℕ → List α → RoundTrace → Weight β) (observe : β → List α)
    (N : ℕ)
    (hresume : ∀ m ≤ N.pred, ∀ h trace,
      pushforward observe (resume m h trace) = autoregressive p m h)
    (n : ℕ) (s : Pending α) :
    Generic.quad (delayInput N n s)
      (fun s => autoregressive p n s.history)
      (fun s => delayed p q resume n s.history s.pending s.drafted s.accepted)
      (delayPost p observe n s) := by
  apply Generic.quad_recursion_family (P := delayInput N) (Q := delayPost p observe)
    (F := fun n s => autoregressive p n s.history)
    (G := fun n s => delayed p q resume n s.history s.pending s.drafted s.accepted)
    (layerF := targetDelayLayer p) (layerG := verifierLayer p q resume)
  · intro n
    rfl
  · intro n
    funext s
    rcases s with ⟨h, k, d, a⟩
    cases k <;> rfl
  · intro s μ ν hpre
    obtain ⟨_, rfl, rfl⟩ := hpre
    change Weight.bind (Weight.pure s) _ = autoregressive p 0 s.history ∧
      pushforward observe (Weight.bind (Weight.pure s) _) = Weight.bind (Weight.pure s) _
    constructor
    · exact Weight.pure_bind _ _
    · simpa only [Weight.pure_bind, delayed] using hresume 0 (Nat.zero_le _) s.history _
  · intro n k l hkl s μ ν hpre
    obtain ⟨hN, rfl, rfl⟩ := hpre
    have hn : n ≤ N := by omega
    have hnp : n ≤ N.pred := Nat.le_pred_of_lt (by omega)
    have hlocal (t : Pending α) :
        k t = autoregressive p n t.history ∧ pushforward observe (l t) = k t := by
      have hh := hkl t (Weight.pure t) (Weight.pure t) ⟨hn, rfl, rfl⟩
      simpa only [Weight.outcome_bind, Weight.pure_bind, delayPost, observedBy] using hh
    change Weight.bind (Weight.pure s) _ = autoregressive p (n + 1) s.history ∧
      pushforward observe (Weight.bind (Weight.pure s) _) = Weight.bind (Weight.pure s) _
    simp only [Weight.pure_bind]
    constructor
    · unfold targetDelayLayer
      rw [autoregressive]
      apply congrArg (Weight.bind (p s.history).weight)
      funext x
      exact (hlocal _).1
    · rcases s with ⟨h, pending, drafted, accepted⟩
      cases pending with
      | zero =>
        apply observed_sequence (⟨h, 0, drafted, accepted⟩ : Pending α)
          (p h).weight (p h).weight id observe
          (by simp only [pushforward, id_eq, Weight.bind_pure])
        intro y
        exact (hresume n hnp _ _).trans
          (hlocal ⟨h ++ [y], 0, drafted, accepted⟩).1.symm
      | succ pending =>
        apply observed_sequence (⟨h, pending + 1, drafted, accepted⟩ : Pending α)
          (p h).weight (step (p h) (q h)) Prod.snd observe
          (stepSpec_observed_eq _ _ (step_outcome_contract _ _)).symm
        intro v
        cases hb : v.1 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact (hresume n hnp _ _).trans
            (hlocal ⟨h ++ [v.2], pending + 1, drafted, accepted⟩).1.symm
        | true =>
          simp only [↓reduceIte]
          exact (hlocal ⟨h ++ [v.2], pending, drafted, accepted + 1⟩).2.trans
            ((hlocal ⟨h ++ [v.2], pending, drafted, accepted + 1⟩).1.trans
              (hlocal ⟨h ++ [v.2], pending + 1, drafted, accepted⟩).1.symm)

theorem delayed_output (p q : Model α)
    (resume : ℕ → List α → RoundTrace → Weight β) (observe : β → List α)
    (n : ℕ)
    (hresume : ∀ m ≤ n.pred, ∀ h trace,
      pushforward observe (resume m h trace) = autoregressive p m h)
    (h : List α) (k drafted accepted : ℕ) :
    pushforward observe (delayed p q resume n h k drafted accepted) =
      autoregressive p n h := by
  let s : BufferRefinement.Pending α := ⟨h, k, drafted, accepted⟩
  have hh := delayed_quad_family p q resume observe n hresume n s
    (Weight.pure s) (Weight.pure s) ⟨le_rfl, rfl, rfl⟩
  simpa only [Weight.outcome_bind, Weight.pure_bind, delayPost, observedBy] using hh.2

theorem pushforward_tokens_prepend (trace : RoundTrace) (μ : Weight (Run α)) :
    pushforward Run.tokens (pushforward (Run.prepend trace) μ) =
      pushforward Run.tokens μ := by
  simp only [pushforward, Weight.bind_assoc, Weight.pure_bind, Run.prepend]

/-- Remaining budget and emitted history. -/
structure DecoderIndex (α : Type) where
  remaining : ℕ
  history : List α

def decoderInput (r : ℕ) (s : DecoderIndex α) :
    Generic.RAssn Weight (DecoderIndex α) (DecoderIndex α) :=
  fun μ ν => s.remaining ≤ r ∧ Generic.exactly (Weight.pure s) (Weight.pure s) μ ν

def decoderPost (p : Model α) (_ : ℕ) (s : DecoderIndex α) :
    Generic.RAssn Weight (List α) (Run α) :=
  fun μ ν => μ = autoregressive p s.remaining s.history ∧ observedBy Run.tokens μ ν

def targetDecoderLayer (p : Model α) (_ : ℕ)
    (k : DecoderIndex α → Weight (List α)) (s : DecoderIndex α) : Weight (List α) :=
  match s.remaining with
  | 0 => Weight.pure s.history
  | n + 1 => Weight.bind (p s.history).weight (fun x => k ⟨n, s.history ++ [x]⟩)

def bufferedDecoderLayer (p q : Model α) (width : List α → ℕ → ℕ) (_ : ℕ)
    (l : DecoderIndex α → Weight (Run α)) (s : DecoderIndex α) : Weight (Run α) :=
  match s.remaining with
  | 0 => Weight.pure ⟨s.history, []⟩
  | n + 1 =>
      let k := width s.history (n + 1)
      Weight.bind (draftBlock q s.history k) (fun buffer =>
        verifyBuffer p q (fun m h' trace => pushforward (Run.prepend trace) (l ⟨m, h'⟩))
          (n + 1) s.history buffer k 0)

/-- The decoder against ordinary decoding: one decoder round per layer on the
right, one token per layer on the left. -/
theorem decoder_quad_family (p q : Model α) (width : List α → ℕ → ℕ)
    (r : ℕ) (s : DecoderIndex α) :
    Generic.quad (decoderInput r s)
      (fun s => autoregressive p (min r s.remaining) s.history)
      (fun s => decode p q width r s.remaining s.history) (decoderPost p r s) := by
  apply Generic.quad_recursion_family (P := decoderInput) (Q := decoderPost p)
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
    change Weight.bind (Weight.pure s) _ = autoregressive p s.remaining s.history ∧
      pushforward Run.tokens (Weight.bind (Weight.pure s) _) = Weight.bind (Weight.pure s) _
    simp only [Weight.pure_bind, hz, Nat.min_zero, autoregressive, decode, pushforward_pure]
    constructor <;> trivial
  · intro r k l hkl s μ ν hpre
    obtain ⟨hr, rfl, rfl⟩ := hpre
    have hlocal (t : DecoderIndex α) (ht : t.remaining ≤ r) :
        k t = autoregressive p t.remaining t.history ∧
          pushforward Run.tokens (l t) = k t := by
      have hh := hkl t (Weight.pure t) (Weight.pure t) ⟨ht, rfl, rfl⟩
      simpa only [Weight.outcome_bind, Weight.pure_bind, decoderPost, observedBy] using hh
    change Weight.bind (Weight.pure s) _ = autoregressive p s.remaining s.history ∧
      pushforward Run.tokens (Weight.bind (Weight.pure s) _) = Weight.bind (Weight.pure s) _
    simp only [Weight.pure_bind]
    rcases s with ⟨n, h⟩
    cases n with
    | zero =>
      simp only [targetDecoderLayer, bufferedDecoderLayer, autoregressive, pushforward_pure]
      constructor <;> trivial
    | succ n =>
      have hn : n ≤ r := by simpa using hr
      have hleft : targetDecoderLayer p r k ⟨n + 1, h⟩ = autoregressive p (n + 1) h := by
        unfold targetDecoderLayer
        rw [autoregressive]
        apply congrArg (Weight.bind (p h).weight)
        funext x
        exact (hlocal ⟨n, h ++ [x]⟩ hn).1
      refine ⟨hleft, ?_⟩
      rw [hleft]
      change pushforward Run.tokens
        (Weight.bind (draftBlock q h (width h (n + 1))) (fun buffer =>
          verifyBuffer p q (fun m h' trace => pushforward (Run.prepend trace) (l ⟨m, h'⟩))
            (n + 1) h buffer (width h (n + 1)) 0)) = _
      rw [buffered_eq_delayed]
      apply delayed_output
      intro m hm h' trace
      rw [pushforward_tokens_prepend]
      have hm' : m ≤ r := by simp only [Nat.pred_succ] at hm; omega
      exact (hlocal ⟨m, h'⟩ hm').2.trans (hlocal ⟨m, h'⟩ hm').1

theorem decode_output (p q : Model α) (width : List α → ℕ → ℕ)
    (r n : ℕ) (hn : n ≤ r) (h : List α) :
    pushforward Run.tokens (decode p q width r n h) = autoregressive p n h := by
  let s : DecoderIndex α := ⟨n, h⟩
  have hh := decoder_quad_family p q width r s
    (Weight.pure s) (Weight.pure s) ⟨hn, rfl, rfl⟩
  have he := hh.2.trans hh.1
  simpa only [Weight.outcome_bind, Weight.pure_bind, observedBy] using he

@[simp] theorem decode_zero_budget (p q : Model α) (width : List α → ℕ → ℕ)
    (r : ℕ) (h : List α) : decode p q width r 0 h = Weight.pure ⟨h, []⟩ := by
  cases r <;> rfl

theorem decode_isProbability (p q : Model α) (width : List α → ℕ → ℕ)
    (r n : ℕ) (hn : n ≤ r) (h : List α) :
    Weight.IsProbability (decode p q width r n h) := by
  have hm := congrArg Weight.mass (decode_output p q width r n hn h)
  rw [mass_pushforward, autoregressive_isProbability p n h] at hm
  exact hm

theorem decode_length (p q : Model α) (width : List α → ℕ → ℕ)
    (r n : ℕ) (hn : n ≤ r) (h : List α) (result : Run α)
    (hr : result ∈ Weight.support (decode p q width r n h)) :
    result.tokens.length = h.length + n := by
  apply autoregressive_length p n h
  rw [← decode_output p q width r n hn h]
  exact (Weight.mem_support_bind_iff _ _ _).mpr
    ⟨result, hr, by simp only [Weight.support_pure, Set.mem_singleton_iff]⟩

/-- The decoder's token law is ordinary decoding. -/
theorem run_output (p q : Model α) (width : List α → ℕ → ℕ) (n : ℕ) (h : List α) :
    pushforward Run.tokens (run p q width n h) = autoregressive p n h :=
  decode_output p q width n n le_rfl h

theorem run_isProbability (p q : Model α) (width : List α → ℕ → ℕ)
    (n : ℕ) (h : List α) : Weight.IsProbability (run p q width n h) :=
  decode_isProbability p q width n n le_rfl h

/-! ## Round fuel -/

/-- A nonempty round resumes with a strictly smaller budget. -/
theorem verifyBuffer_congr (p q : Model α)
    (resume resume' : ℕ → List α → RoundTrace → Weight β)
    (n : ℕ)
    (hresume : ∀ m ≤ n.pred, ∀ h trace, resume m h trace = resume' m h trace)
    (h buffer : List α) (drafted accepted : ℕ) :
    verifyBuffer p q resume n h buffer drafted accepted =
      verifyBuffer p q resume' n h buffer drafted accepted := by
  induction n generalizing h buffer accepted with
  | zero => exact hresume 0 le_rfl h _
  | succ n ih =>
    cases buffer with
    | nil =>
      simp only [verifyBuffer]
      apply congrArg (Weight.bind (p h).weight)
      funext y
      exact hresume n (by simp) _ _
    | cons x xs =>
      simp only [verifyBuffer]
      apply congrArg (Weight.bind (verify (p h) (q h) x))
      funext v
      cases hv : v.1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact hresume n (by simp) _ _
      | true =>
        simp only [↓reduceIte]
        exact ih (fun m hm => hresume m (by
          simpa only [Nat.pred_succ] using hm.trans (Nat.pred_le n))) _ xs _

/-- Any fuel that covers the budget gives the same runs, traces included. -/
theorem decode_fuel_irrelevant (p q : Model α) (width : List α → ℕ → ℕ)
    (n r s : ℕ) (hr : n ≤ r) (hs : n ≤ s) (h : List α) :
    decode p q width r n h = decode p q width s n h := by
  induction r generalizing n s h with
  | zero =>
    have : n = 0 := Nat.eq_zero_of_le_zero hr
    subst n
    simp only [decode_zero_budget]
  | succ r ih =>
    cases n with
    | zero => simp only [decode_zero_budget]
    | succ n =>
      cases s with
      | zero => omega
      | succ s =>
        rw [decode, decode]
        apply congrArg (Weight.bind (draftBlock q h (width h (n + 1))))
        funext buffer
        apply verifyBuffer_congr
        intro m hm h' trace
        simp only [Nat.pred_succ] at hm
        exact congrArg (pushforward (Run.prepend trace))
          (ih m s (by omega) (by omega) h')

theorem decode_eq_run (p q : Model α) (width : List α → ℕ → ℕ)
    (r n : ℕ) (hn : n ≤ r) (h : List α) :
    decode p q width r n h = run p q width n h :=
  decode_fuel_irrelevant p q width n r n hn le_rfl h

/-! ## Work -/

/-- What holds when a round hands over to the next one. -/
structure RoundExit (n : ℕ) (h buffer : List α) (drafted accepted : ℕ)
    (m : ℕ) (h' : List α) (trace : RoundTrace) : Prop where
  remaining_le : m ≤ n
  history_length : h'.length + m = h.length + n
  emitted : trace.emitted + m = accepted + n
  drafted_eq : trace.drafted = drafted
  accepted_le : trace.accepted ≤ accepted + buffer.length
  progress : 0 < n → m < n
  exclusive : (trace.corrected && trace.bonus) = false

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

/-- Every run emits `n` tokens in at most `n` rounds, and every round is
consistent. -/
theorem decode_accounted (p q : Model α) (width : List α → ℕ → ℕ)
    (r n : ℕ) (hn : n ≤ r) (h : List α) (result : Run α)
    (hr : result ∈ Weight.support (decode p q width r n h)) :
    Accounted width n result := by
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
        · exact ⟨by omega, by omega, he.exclusive, h, n + 1, hd⟩
        · exact hc.traces t ht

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

/-- With widths at most `K`, a run samples at most `K * n` draft tokens,
discarded ones included. -/
theorem decode_draft_bound (p q : Model α) (width : List α → ℕ → ℕ)
    (K : ℕ) (hwidth : ∀ h n, width h n ≤ K)
    (r n : ℕ) (hn : n ≤ r) (h : List α) (result : Run α)
    (hr : result ∈ Weight.support (decode p q width r n h)) :
    result.draftTokens ≤ K * n := by
  have ha := decode_accounted p q width r n hn h result hr
  have hb := sum_drafted_le result.rounds K (fun t ht => by
    obtain ⟨_, _, _, h', m, he⟩ := ha.traces t ht
    rw [he]
    exact hwidth h' m)
  exact hb.trans (Nat.mul_le_mul_left K ha.rounds_le)

theorem expected_targetCalls_le (p q : Model α) (width : List α → ℕ → ℕ)
    (n : ℕ) (h : List α) :
    Weight.expectation (run p q width n h) (fun r => (r.targetCalls : ℝ≥0∞)) ≤ n := by
  apply Weight.expectation_le_of_bound (run_isProbability p q width n h)
  intro result hr
  exact_mod_cast (decode_accounted p q width n n le_rfl h result hr).rounds_le

theorem run_outcome_contract (p q : Model α) (width : List α → ℕ → ℕ)
    (n : ℕ) (h : List α) :
    resultSpec width n h (autoregressive p n h) (run p q width n h) := by
  refine ⟨?_, ⟨autoregressive_isProbability p n h,
    run_isProbability p q width n h⟩, ?_⟩
  · exact Coupled.of_pushforward Run.tokens (run_output p q width n h) (fun _ _ => rfl)
  · intro result hr
    exact ⟨decode_length p q width n n le_rfl h result hr,
      decode_accounted p q width n n le_rfl h result hr⟩

/-- The decoder meets `resultSpec` against ordinary decoding. -/
theorem decoder_outcome_quad (p q : Model α) (width : List α → ℕ → ℕ)
    (n : ℕ) (h : List α) :
    quadSem (fun μ => Weight.bind μ (autoregressive p n))
      (fun μ => Weight.bind μ (run p q width n))
      (exactly (Weight.pure h) (Weight.pure h)) (resultSpec width n h) := by
  rintro μ ν ⟨rfl, rfl⟩
  simpa only [Weight.pure_bind] using run_outcome_contract p q width n h

/-- The two decoders can reserve the same budget for any subsequent work on the
tokens. The reference pays for one target call per token. Speculation additionally
budgets for up to `K` draft proposals per token, including discarded proposals. -/
theorem decoder_cost_quad (p q : Model α) (width : List α → ℕ → ℕ)
    (K : ℕ) (hwidth : ∀ h n, width h n ≤ K) (n : ℕ) (h : List α)
    (callPrice draftPrice : ℝ≥0∞) (post : List α → ℝ≥0∞) :
    CostQuad (exactly (Weight.pure h) (Weight.pure h))
      ⟨autoregressive p n, fun _ => callPrice * n⟩
      (costedRun p q width n callPrice draftPrice) (resultSpec width n h)
      (fun x => callPrice * n + Weight.expectation (autoregressive p n x) post)
      (fun x => (callPrice + draftPrice * K) * n + Weight.expectation (autoregressive p n x) post)
      post (fun result => post result.tokens) := by
  apply CostQuad.of_pointwise
  · exact decoder_outcome_quad p q width n h
  · exact fun _ => le_rfl
  intro x
  simp only [CostedKernel.wp, costedRun, ← run_output p q width n x, Weight.expectation_pushforward]
  apply add_le_add_left
  apply Weight.expectation_le_of_bound (run_isProbability p q width n x)
  intro result hr
  have ht := (decode_accounted p q width n n le_rfl x result hr).rounds_le
  have hd := decode_draft_bound p q width K hwidth n n le_rfl x result hr
  rw [operationCost, add_mul, mul_assoc]
  exact add_le_add (mul_le_mul_right (Nat.cast_le.mpr ht) _)
    (mul_le_mul_right (by exact_mod_cast hd) _)

/-- With no continuation, the contract bounds every nonnegative combination
of the two counters while preserving the target law. -/
theorem run_quantitative_contract (p q : Model α) (width : List α → ℕ → ℕ)
    (K : ℕ) (hwidth : ∀ h n, width h n ≤ K) (n : ℕ) (h : List α) :
    pushforward Run.tokens (run p q width n h) = autoregressive p n h ∧
      ∀ callPrice draftPrice : ℝ≥0∞,
        Weight.expectation (run p q width n h) (operationCost callPrice draftPrice) ≤
          (callPrice + draftPrice * K) * n := by
  refine ⟨run_output p q width n h, fun c d => ?_⟩
  have hc := (decoder_cost_quad p q width K hwidth n h c d (fun _ => 0)).right
    (Weight.pure h) (Weight.pure h) ⟨rfl, rfl⟩
  simpa only [Weight.expectation_pure, CostedKernel.wp, costedRun, Weight.expectation_const,
    Weight.mass_pure, one_mul, mul_zero, add_zero] using hc

/-- Pricing each counter separately gives both expected work bounds. -/
theorem run_quantitative_bounds (p q : Model α) (width : List α → ℕ → ℕ)
    (K : ℕ) (hwidth : ∀ h n, width h n ≤ K) (n : ℕ) (h : List α) :
    pushforward Run.tokens (run p q width n h) = autoregressive p n h ∧
      Weight.expectation (run p q width n h) (fun r => (r.targetCalls : ℝ≥0∞)) ≤ n ∧
      Weight.expectation (run p q width n h) (fun r => (r.draftTokens : ℝ≥0∞)) ≤
        (K : ℝ≥0∞) * n := by
  have hc := run_quantitative_contract p q width K hwidth n h
  refine ⟨hc.1, ?_, ?_⟩
  · simpa only [Weight.expectation, operationCost, one_mul, zero_mul, add_zero] using hc.2 1 0
  · simpa only [Weight.expectation, operationCost, one_mul, zero_mul, zero_add] using hc.2 0 1

theorem expected_draftTokens_le (p q : Model α) (width : List α → ℕ → ℕ)
    (K : ℕ) (hwidth : ∀ h n, width h n ≤ K) (n : ℕ) (h : List α) :
    Weight.expectation (run p q width n h) (fun r => (r.draftTokens : ℝ≥0∞)) ≤
      (K * n : ℕ) := by
  simpa only [Nat.cast_mul] using (run_quantitative_bounds p q width K hwidth n h).2.2

/-- With a perfect draft, a round accepts every proposal and adds a bonus. -/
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

/-- A perfect width-`k` draft emits `k + 1` tokens in one round. -/
theorem perfect_single_round (p : Model α) (k : ℕ) (h : List α) :
    run p p (fixedWidth k) (k + 1) h =
      pushforward (fun out => (⟨out, [⟨k, k, false, true⟩]⟩ : Run α))
        (autoregressive p (k + 1) h) := by
  have hwidth : fixedWidth k h (k + 1) = k := Nat.min_eq_left (by omega)
  simp only [run, decode, hwidth]
  rw [buffered_eq_delayed, delayed_perfect]
  simp only [decode_zero_budget, pushforward_pure, Run.prepend, Nat.zero_add]
  rfl

/-- A perfect draft of width `k` emits `k + 1` tokens in exactly one target call. -/
theorem expected_perfect_single_round_calls (p : Model α) (k : ℕ) (h : List α) :
    Weight.expectation (run p p (fixedWidth k) (k + 1) h)
      (fun result => (result.targetCalls : ℝ≥0∞)) = 1 := by
  rw [perfect_single_round, Weight.expectation_pushforward]
  simp only [Run.targetCalls, List.length_cons, List.length_nil, Nat.zero_add, Nat.cast_one]
  rw [Weight.expectation_const, autoregressive_isProbability, one_mul]

end

end RelOL.Prob.Speculative
