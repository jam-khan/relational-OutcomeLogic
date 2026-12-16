import RelationalOutcomeLogic.Examples.Probability.SpeculativeDecoding.Sampler

/-!
# Speculative decoding: the programs

A target model `p` and a draft model `q` give a next-token distribution for each
history. Ordinary decoding (`autoregressive`) samples `p` once per token.

A speculative round (`decode`) first samples a block of `width` draft tokens,
each conditioned on the ones before it. It then verifies the block in order
with `verify`. The first rejection ends the round with a corrected token and
discards the rest of the block. If the whole block is accepted, the round ends
with a bonus token from `p`. Rounds repeat until `n` tokens are emitted. The
width may depend on the emitted history and the remaining budget.

`delayed` samples each draft token only when it is verified. It is the proof's
intermediate program, not an implementation.
-/

namespace RelOL.Prob.Speculative

variable {α : Type}

/-- A next-token model conditioned on the history. -/
abbrev Model (α : Type) := List α → Distribution α

/-- The work and outcome of one verification round. -/
structure RoundTrace where
  drafted : ℕ
  accepted : ℕ
  corrected : Bool
  bonus : Bool
  deriving DecidableEq, Repr

/-- Emitted tokens, kept apart from the per-round traces. -/
structure Run (α : Type) where
  tokens : List α
  rounds : List RoundTrace

/-- Tokens emitted by a round. -/
def RoundTrace.emitted (r : RoundTrace) : ℕ :=
  r.accepted + (if r.corrected then 1 else 0) + (if r.bonus then 1 else 0)

namespace Run

/-- Record a finished round in front of the rest of the run. -/
def prepend (r : RoundTrace) (run : Run α) : Run α :=
  { tokens := run.tokens, rounds := r :: run.rounds }

/-- Number of target verification rounds. -/
def targetCalls (run : Run α) : ℕ := run.rounds.length

/-- Number of sampled draft tokens, discarded ones included. -/
def draftTokens (run : Run α) : ℕ := (run.rounds.map RoundTrace.drafted).sum

/-- Number of emitted tokens. -/
def emittedTokens (run : Run α) : ℕ := (run.rounds.map RoundTrace.emitted).sum

/-- What a streaming observer sees: the tokens released by each round. -/
def packets (run : Run α) : List ℕ := run.rounds.map RoundTrace.emitted

end Run

noncomputable section

/-- Ordinary decoding of `n` tokens after history `h`. -/
def autoregressive (p : Model α) : ℕ → List α → Weight (List α)
  | 0, h => Weight.pure h
  | n + 1, h => Weight.bind (p h).weight (fun x => autoregressive p n (h ++ [x]))

/-- Sample `k` draft tokens, each conditioned on the earlier ones. -/
def draftBlock (q : Model α) : List α → ℕ → Weight (List α)
  | _, 0 => Weight.pure []
  | h, k + 1 => Weight.bind (q h).weight (fun x =>
      pushforward (List.cons x) (draftBlock q (h ++ [x]) k))

/-- Verify a sampled buffer with budget `n`; `resume` receives the remaining
budget, the new history and the round's trace. -/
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

/-- `verifyBuffer` with `k` pending proposals, each sampled when verified. -/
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

/-- Speculative decoding with at most `r` rounds and budget `n`. -/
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

/-- Width `k`, clipped to the remaining budget. -/
def fixedWidth (k : ℕ) : List α → ℕ → ℕ := fun _ n => min k n

/-- A complete run: `n` rounds always suffice (`decode_eq_run`). -/
def run (p q : Model α) (width : List α → ℕ → ℕ)
    (n : ℕ) (h : List α) : Weight (Run α) := decode p q width n n h

/-- Buffer the whole output and release it as one packet. -/
def bufferedRelease (μ : Weight (Run α)) : Weight (List α × List ℕ) :=
  pushforward (fun r => (r.tokens, [r.tokens.length])) μ

/-- One round of width `K` with remaining budget `n`. -/
def RoundLaw.round (p q : Model α) (K : ℕ) : ℕ → List α → Weight (List α × RoundTrace)
  | 0, h => Weight.pure (h, ⟨0, 0, false, false⟩)
  | n + 1, h => Weight.bind (draftBlock q h K) (fun buffer =>
      verifyBuffer p q (fun _ h' trace => Weight.pure (h', trace)) (n + 1) h buffer K 0)

end
end RelOL.Prob.Speculative
