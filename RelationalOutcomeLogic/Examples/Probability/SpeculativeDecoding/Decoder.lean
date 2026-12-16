import RelationalOutcomeLogic.Examples.Probability.SpeculativeDecoding.Sampler

/-!
# The buffered decoder

The decoder programs, and their correctness derived from local rules by bounded
recursion.
-/

/-!
## Buffered speculative decoding programs

`decode` samples an entire autoregressive draft block before inspecting any
acceptance result. Rejection discards its unconsumed suffix. Complete acceptance
is followed by a target-model bonus token, unless the output budget is exhausted.
The result retains round counters independently of its token projection.

The width policy sees only the already emitted history and remaining budget.
`roundsBudget` makes the program structurally recursive; the correctness theorem
below shows that `outputBudget` rounds always suffice, including width zero.
These kernels are denotational programs, using the same `Weight.bind` as `Cmd`.
-/

namespace RelOL.Prob.Speculative

variable {α : Type}

/-- A next-token model conditioned on the emitted or proposed history. -/
abbrev Model (α : Type) := List α → Distribution α

/-- One verification round, including work on subsequently discarded proposals. -/
structure RoundTrace where
  drafted : ℕ
  accepted : ℕ
  corrected : Bool
  bonus : Bool
  deriving DecidableEq, Repr

/-- Observable token payload and internal accounting are kept separate. -/
structure Run (α : Type) where
  tokens : List α
  rounds : List RoundTrace

namespace RoundTrace

/-- Tokens emitted by this round; correction and bonus are mutually exclusive. -/
def emitted (r : RoundTrace) : ℕ :=
  r.accepted + (if r.corrected then 1 else 0) + (if r.bonus then 1 else 0)

end RoundTrace

namespace Run

def prepend (r : RoundTrace) (run : Run α) : Run α :=
  { tokens := run.tokens, rounds := r :: run.rounds }

def targetCalls (run : Run α) : ℕ := run.rounds.length

def draftTokens (run : Run α) : ℕ := (run.rounds.map RoundTrace.drafted).sum

def acceptedTokens (run : Run α) : ℕ := (run.rounds.map RoundTrace.accepted).sum

def emittedTokens (run : Run α) : ℕ := (run.rounds.map RoundTrace.emitted).sum

end Run

noncomputable section

/-- Ordinary autoregressive decoding, retaining the supplied history. -/
def autoregressive (p : Model α) : ℕ → List α → Weight (List α)
  | 0, h => Weight.pure h
  | n + 1, h => Weight.bind (p h).weight (fun x => autoregressive p n (h ++ [x]))

/-- Sample a complete draft block, conditioning each proposal on earlier proposals. -/
def draftBlock (q : Model α) : List α → ℕ → Weight (List α)
  | _, 0 => Weight.pure []
  | h, k + 1 => Weight.bind (q h).weight (fun x =>
      pushforward (List.cons x) (draftBlock q (h ++ [x]) k))

/-- Verify a pre-sampled buffer. `resume` starts the next round and records the
finished round. Its history contains emitted tokens only, never discarded drafts. -/
def verifyBuffer {β : Type} (p q : Model α)
    (resume : ℕ → List α → RoundTrace → Weight β) :
    ℕ → List α → List α → ℕ → ℕ → Weight β
  | 0, h, _, drafted, accepted =>
      resume 0 h ⟨drafted, accepted, false, false⟩
  | n + 1, h, [], drafted, accepted =>
      Weight.bind (p h).weight (fun y =>
        resume n (h ++ [y]) ⟨drafted, accepted, false, true⟩)
  | n + 1, h, x :: xs, drafted, accepted =>
      Weight.bind (verify (p h) (q h) x) (fun v =>
        if v.1 then
          verifyBuffer p q resume n (h ++ [x]) xs drafted (accepted + 1)
        else resume n (h ++ [v.2]) ⟨drafted, accepted, true, false⟩)

/-- A delayed-sampling specification. Unlike `verifyBuffer`, this samples the
next proposal only when it is needed. Equality holds after averaging the actual
buffer distribution; it is deliberately not asserted for individual buffers. -/
def delayed {β : Type} (p q : Model α)
    (resume : ℕ → List α → RoundTrace → Weight β) :
    ℕ → List α → ℕ → ℕ → ℕ → Weight β
  | 0, h, _, drafted, accepted =>
      resume 0 h ⟨drafted, accepted, false, false⟩
  | n + 1, h, 0, drafted, accepted =>
      Weight.bind (p h).weight (fun y =>
        resume n (h ++ [y]) ⟨drafted, accepted, false, true⟩)
  | n + 1, h, k + 1, drafted, accepted =>
      Weight.bind (step (p h) (q h)) (fun v =>
        if v.1 then
          delayed p q resume n (h ++ [v.2]) k drafted (accepted + 1)
        else resume n (h ++ [v.2]) ⟨drafted, accepted, true, false⟩)

/-- The actual buffered decoder, including round-level operation counters.
Widths may vary with public history and remaining budget. Widths larger than
the budget are allowed but cause unnecessary draft work. -/
def decode (p q : Model α) (width : List α → ℕ → ℕ) :
    ℕ → ℕ → List α → Weight (Run α)
  | 0, _, h => Weight.pure ⟨h, []⟩
  | _ + 1, 0, h => Weight.pure ⟨h, []⟩
  | r + 1, n + 1, h =>
      let k := width h (n + 1)
      Weight.bind (draftBlock q h k) (fun buffer =>
        verifyBuffer p q (fun m h' trace =>
          pushforward (Run.prepend trace) (decode p q width r m h'))
          (n + 1) h buffer k 0)

/-- Fixed-width decoding with proposals clipped to the remaining output budget. -/
def fixedWidth (k : ℕ) : List α → ℕ → ℕ := fun _ n => min k n

/-- A complete run uses at most one round per requested token. -/
def run (p q : Model α) (width : List α → ℕ → ℕ)
    (n : ℕ) (h : List α) : Weight (Run α) := decode p q width n n h

end
end RelOL.Prob.Speculative

/-!
## Verifying a random buffer with distributional invariant rules

The invariant reconstructs a pending buffer from the draft model at its current
history. `BufferRefinement.local_square` verifies one transition; its proof uses
the elementary sampling laws. Sequencing, dispatch, and bounded recursion then
derive the complete verifier judgment for arbitrary input mixtures. The final
`buffered_eq_delayed` equality is a consequence of that derivation.
-/

namespace RelOL.Prob.Speculative

variable {α β : Type}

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

namespace BufferRefinement

/-- Abstract verifier state records the law of the pending proposals. -/
structure Pending (α : Type) where
  history : List α
  pending : ℕ
  drafted : ℕ
  accepted : ℕ

/-- Concrete verifier state holds proposals that have already been sampled. -/
structure Buffered (α : Type) where
  history : List α
  buffer : List α
  drafted : ℕ
  accepted : ℕ

/-- Conditional reconstruction of hidden random state. -/
def expansion (q : Model α) (s : Pending α) : Weight (Buffered α) :=
  pushforward (fun buffer => ⟨s.history, buffer, s.drafted, s.accepted⟩)
    (draftBlock q s.history s.pending)

/-- One delayed transition, returning either a pending state or a completed result. -/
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

/-- One eager transition consumes the stored head and preserves the stored suffix. -/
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

/-- The only buffer-specific commuting-square obligation: one transition keeps
the conditional suffix law after acceptance and discards it after rejection. -/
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

/-- The local square is lifted to a judgment on arbitrary weighted histories. -/
theorem step_quad (p q : Model α)
    (resume : ℕ → List α → RoundTrace → Weight β) (n : ℕ) :
    Generic.quad (Generic.lifted (expansion q))
      (abstractStep p q resume n) (concreteStep p q resume n)
      (Generic.lifted (Generic.extendReconstruction (expansion q))) :=
  Generic.quad_lifted (local_square p q resume n)

def abstractLayer (p q : Model α) (resume : ℕ → List α → RoundTrace → Weight β)
    (n : ℕ) (k : Pending α → Weight β) (s : Pending α) : Weight β :=
  Weight.bind (abstractStep p q resume n s) (Generic.dispatch k)

def concreteLayer (p q : Model α) (resume : ℕ → List α → RoundTrace → Weight β)
    (n : ℕ) (k : Buffered α → Weight β) (s : Buffered α) : Weight β :=
  Weight.bind (concreteStep p q resume n s) (Generic.dispatch k)

/-- Sequencing a verified transition with a verified continuation establishes
the recursive layer. Its premise is a continuation specification, not the result
of executing the completed verifier. -/
theorem layer_quad (p q : Model α)
    (resume : ℕ → List α → RoundTrace → Weight β) (n : ℕ)
    (k : Pending α → Weight β) (l : Buffered α → Weight β)
    (hkl : Generic.quad (Generic.lifted (expansion q)) k l
      (Generic.lifted (Weight.pure : β → Weight β))) :
    Generic.quad (Generic.lifted (expansion q))
      (abstractLayer p q resume n k) (concreteLayer p q resume n l)
      (Generic.lifted (Weight.pure : β → Weight β)) :=
  Generic.quad_seq (step_quad p q resume n) (Generic.quad_lifted_dispatch hkl)

def abstractRun (p q : Model α) (resume : ℕ → List α → RoundTrace → Weight β)
    (n : ℕ) (s : Pending α) : Weight β :=
  delayed p q resume n s.history s.pending s.drafted s.accepted

def concreteRun (p q : Model α) (resume : ℕ → List α → RoundTrace → Weight β)
    (n : ℕ) (s : Buffered α) : Weight β :=
  verifyBuffer p q resume n s.history s.buffer s.drafted s.accepted

theorem abstractRun_unfold (p q : Model α)
    (resume : ℕ → List α → RoundTrace → Weight β) (n : ℕ) :
    abstractRun p q resume (n + 1) = abstractLayer p q resume n (abstractRun p q resume n) := by
  funext s
  rcases s with ⟨h, k, drafted, accepted⟩
  cases k with
  | zero =>
    simp [abstractRun, abstractLayer, abstractStep, delayed, Weight.bind_assoc,
      bind_pushforward, Generic.dispatch]
  | succ k =>
    simp only [abstractRun, abstractLayer, abstractStep, delayed, Weight.bind_assoc]
    apply congrArg (Weight.bind (step (p h) (q h)))
    funext v
    cases v.1 <;>
      simp [Weight.pure_bind, bind_pushforward, Generic.dispatch, abstractRun]

theorem concreteRun_unfold (p q : Model α)
    (resume : ℕ → List α → RoundTrace → Weight β) (n : ℕ) :
    concreteRun p q resume (n + 1) = concreteLayer p q resume n (concreteRun p q resume n) := by
  funext s
  rcases s with ⟨h, buffer, drafted, accepted⟩
  cases buffer with
  | nil =>
    simp [concreteRun, concreteLayer, concreteStep, verifyBuffer, Weight.bind_assoc,
      bind_pushforward, Generic.dispatch]
  | cons x xs =>
    simp only [concreteRun, concreteLayer, concreteStep, verifyBuffer, Weight.bind_assoc]
    apply congrArg (Weight.bind (verify (p h) (q h) x))
    funext v
    cases v.1 <;>
      simp [Weight.pure_bind, bind_pushforward, Generic.dispatch, concreteRun]

/-- Full verifier correctness is derived by the reusable bounded-recursion rule.
The input assertion retains the conditional buffer law for arbitrary mixtures. -/
theorem verifier_quad (p q : Model α)
    (resume : ℕ → List α → RoundTrace → Weight β) (n : ℕ) :
    Generic.quad (Generic.lifted (expansion q))
      (abstractRun p q resume n) (concreteRun p q resume n)
      (Generic.lifted (Weight.pure : β → Weight β)) := by
  apply Generic.quad_recursion (fun _ => Generic.lifted (expansion q))
    (Generic.lifted Weight.pure) (abstractRun p q resume) (concreteRun p q resume)
    (abstractLayer p q resume) (concreteLayer p q resume)
    (abstractRun_unfold p q resume) (concreteRun_unfold p q resume) ?_ ?_ n
  · apply Generic.quad_lifted
    intro s
    simp only [Weight.outcome_bind, expansion, bind_pushforward, abstractRun,
      concreteRun, delayed, verifyBuffer, Weight.bind_pure]
    exact Weight.bind_const_of_isProbability _
      (draftBlock_isProbability q s.history s.pending) _
  · exact layer_quad p q resume

end BufferRefinement

/-- The full-trace buffer equality follows from the distributional invariant
judgment. Local arithmetic occurs in `BufferRefinement.local_square`; recursion
and continuation composition are applications of the reusable logic rules. -/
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
    Weight.bind_pure, BufferRefinement.expansion, bind_pushforward,
    BufferRefinement.abstractRun, BufferRefinement.concreteRun] using hj

end
end RelOL.Prob.Speculative

/-!
## Deriving bounded decoder correctness from local relational rules

The delayed verifier and complete decoder are derived by the indexed-family
bounded-recursion rule. Each layer is proved for arbitrary continuations that
satisfy the previous contracts. Sampling and observation use relational
sequencing; no correctness theorem for a completed decoder is a premise.
-/

namespace RelOL.Prob.Speculative

variable {α β γ δ σ : Type}

noncomputable section

/-- Agreement after forgetting a concrete program's internal observations. -/
def observedBy (observe : β → γ) : Generic.RAssn Weight γ β :=
  fun μ ν => pushforward observe ν = μ

/-- Local continuation rule: matching observations before sequencing remain
matched when each concrete continuation refines its corresponding abstract one. -/
theorem quad_observed_continuation (project : δ → α) (observe : β → γ)
    (k : α → Weight γ) (l : δ → Weight β)
    (h : ∀ v, pushforward observe (l v) = k (project v)) :
    Generic.quad (observedBy project) k l (observedBy observe) := by
  intro μ ν hμν
  change pushforward observe (Weight.bind ν l) = Weight.bind μ k
  rw [pushforward_bind]
  simp_rw [h]
  rw [← bind_pushforward project ν k, show pushforward project ν = μ from hμν]

/-- Sequencing a sampler's local observation contract with a continuation
contract. The proof explicitly uses the common relational sequencing rule. -/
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

/-- The ghost parameters needed to retain each pending continuation's contract. -/
abbrev DelayIndex (α : Type) := BufferRefinement.Pending α

def delayInput (N n : ℕ) (s : DelayIndex α) : Generic.RAssn Weight (DelayIndex α) (DelayIndex α) :=
  fun μ ν => n ≤ N ∧ Generic.exactly (Weight.pure s) (Weight.pure s) μ ν

def delayPost (p : Model α) (observe : β → List α) (n : ℕ) (s : DelayIndex α) :
    Generic.RAssn Weight (List α) β :=
  fun μ ν => μ = autoregressive p n s.history ∧ observedBy observe μ ν

def targetDelayLayer (p : Model α) (_ : ℕ) (k : DelayIndex α → Weight (List α))
    (s : DelayIndex α) : Weight (List α) :=
  Weight.bind (p s.history).weight (fun x => k { s with history := s.history ++ [x] })

def verifierLayer (p q : Model α) (resume : ℕ → List α → RoundTrace → Weight β)
    (n : ℕ) (l : DelayIndex α → Weight β) (s : DelayIndex α) : Weight β :=
  match s.pending with
  | 0 => Weight.bind (p s.history).weight (fun y =>
      resume n (s.history ++ [y]) ⟨s.drafted, s.accepted, false, true⟩)
  | k + 1 => Weight.bind (step (p s.history) (q s.history)) (fun v =>
      if v.1 then l ⟨s.history ++ [v.2], k, s.drafted, s.accepted + 1⟩
      else resume n (s.history ++ [v.2]) ⟨s.drafted, s.accepted, true, false⟩)

/-- Rule-derived family for the delayed verifier. The reference postcondition
records each budget/history benchmark, allowing acceptance and resumed rounds
to consume the appropriate continuation contract. -/
theorem delayed_quad_family (p q : Model α)
    (resume : ℕ → List α → RoundTrace → Weight β) (observe : β → List α)
    (N : ℕ)
    (hresume : ∀ m ≤ N.pred, ∀ h trace,
      pushforward observe (resume m h trace) = autoregressive p m h)
    (n : ℕ) (s : DelayIndex α) :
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
    have hlocal (t : DelayIndex α) :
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
        apply observed_sequence (⟨h, 0, drafted, accepted⟩ : DelayIndex α)
          (p h).weight (p h).weight id observe
          (by simp only [pushforward, id_eq, Weight.bind_pure])
        intro y
        exact (hresume n hnp _ _).trans
          (hlocal ⟨h ++ [y], 0, drafted, accepted⟩).1.symm
      | succ pending =>
        apply observed_sequence (⟨h, pending + 1, drafted, accepted⟩ : DelayIndex α)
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

/-- The observable statement extracted from the rule-derived verifier family. -/
theorem delayed_output (p q : Model α)
    (resume : ℕ → List α → RoundTrace → Weight β) (observe : β → List α)
    (n : ℕ)
    (hresume : ∀ m ≤ n.pred, ∀ h trace,
      pushforward observe (resume m h trace) = autoregressive p m h)
    (h : List α) (k drafted accepted : ℕ) :
    pushforward observe (delayed p q resume n h k drafted accepted) =
      autoregressive p n h := by
  let s : DelayIndex α := ⟨h, k, drafted, accepted⟩
  have hh := delayed_quad_family p q resume observe n hresume n s
    (Weight.pure s) (Weight.pure s) ⟨le_rfl, rfl, rfl⟩
  simpa only [Weight.outcome_bind, Weight.pure_bind, delayPost, observedBy] using hh.2

/-- Token projection erases a prepended round without changing the payload. -/
theorem pushforward_tokens_prepend (trace : RoundTrace) (μ : Weight (Run α)) :
    pushforward Run.tokens (pushforward (Run.prepend trace) μ) =
      pushforward Run.tokens μ := by
  simp only [pushforward, Weight.bind_assoc, Weight.pure_bind, Run.prepend]

/-- A continuation's remaining output budget and already emitted history. -/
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

/-- Indexed recursive derivation for the complete decoder. The reference kernel
uses its own one-token layers; the optimized kernel uses one entire buffered
round. The continuation family relates all remaining budgets covered by fuel. -/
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

/-- Output equality is extracted from the complete indexed derivation. -/
theorem decode_output (p q : Model α) (width : List α → ℕ → ℕ)
    (r n : ℕ) (hn : n ≤ r) (h : List α) :
    pushforward Run.tokens (decode p q width r n h) = autoregressive p n h := by
  let s : DecoderIndex α := ⟨n, h⟩
  have hh := decoder_quad_family p q width r s
    (Weight.pure s) (Weight.pure s) ⟨hn, rfl, rfl⟩
  have he := hh.2.trans hh.1
  simpa only [Weight.outcome_bind, Weight.pure_bind, observedBy] using he

end
end RelOL.Prob.Speculative

/-!
## Complete buffered decoder: normalization, length, and public run API

The distributional buffer invariant and the rule derivation of verifier and decoder
correctness are above. This part collects their consequences for complete,
sufficiently fueled executions.
-/

namespace RelOL.Prob.Speculative

variable {α : Type}

noncomputable section

@[simp] theorem decode_zero_budget (p q : Model α) (width : List α → ℕ → ℕ)
    (r : ℕ) (h : List α) : decode p q width r 0 h = Weight.pure ⟨h, []⟩ := by
  cases r <;> rfl

/-- The observable equality also establishes almost-sure completion of each
finite run: no mass is lost in rejection, suffix disposal, or round recursion. -/
theorem decode_isProbability (p q : Model α) (width : List α → ℕ → ℕ)
    (r n : ℕ) (hn : n ≤ r) (h : List α) :
    Weight.IsProbability (decode p q width r n h) := by
  have hm := congrArg Weight.mass (decode_output p q width r n hn h)
  rw [mass_pushforward, autoregressive_isProbability p n h] at hm
  exact hm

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

/-- The instrumented decoder emits exactly the budgeted number of new tokens. -/
theorem decode_length (p q : Model α) (width : List α → ℕ → ℕ)
    (r n : ℕ) (hn : n ≤ r) (h : List α) (result : Run α)
    (hr : result ∈ Weight.support (decode p q width r n h)) :
    result.tokens.length = h.length + n := by
  apply autoregressive_length p n h
  rw [← decode_output p q width r n hn h]
  exact (Weight.mem_support_bind_iff _ _ _).mpr
    ⟨result, hr, by simp only [Weight.support_pure, Set.mem_singleton_iff]⟩

theorem run_output (p q : Model α) (width : List α → ℕ → ℕ) (n : ℕ) (h : List α) :
    pushforward Run.tokens (run p q width n h) = autoregressive p n h :=
  decode_output p q width n n le_rfl h

theorem run_isProbability (p q : Model α) (width : List α → ℕ → ℕ)
    (n : ℕ) (h : List α) : Weight.IsProbability (run p q width n h) :=
  decode_isProbability p q width n n le_rfl h

end
end RelOL.Prob.Speculative

/-!
## Sufficient round fuel does not change a decoding run

Each nonempty verifier round consults its continuation with a strictly smaller
token budget. Consequently all round-fuel bounds covering the requested token
budget give the same distribution of complete `Run` values, including accounting
traces. Fuel is a device for structural recursion, not an observable parameter
once the sufficient-fuel condition is met. No unbounded-loop semantics is used.
-/

namespace RelOL.Prob.Speculative

variable {α β : Type}

noncomputable section

/-- The verifier only consults continuation budgets at most `n.pred`: a
nonempty round has emitted a token before it starts another round. -/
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

/-- Sufficient round fuel is irrelevant to the complete run distribution,
including every round's work counters and rejection/bonus flags. -/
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

/-- The canonical run is the complete distribution computed by every
sufficient-fuel decoder, not merely an equal token projection. -/
theorem decode_eq_run (p q : Model α) (width : List α → ℕ → ℕ)
    (r n : ℕ) (hn : n ≤ r) (h : List α) :
    decode p q width r n h = run p q width n h :=
  decode_fuel_irrelevant p q width n r n hn le_rfl h

end
end RelOL.Prob.Speculative
