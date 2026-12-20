import Kuno.Lang.Refill

/-!
# What a caller can distinguish

A contract fixes the permitted stores and sources of randomness, and the
projection of each exit that crosses the interface. All projections preserve
mass. A finite tape request is an exit even if the caller hides its cursor.
-/

namespace Kuno.Lang

open RelOL RelOL.Prob
open scoped ENNReal

/-- Each call starts at cursor zero. Random supplies are independent across calls. -/
inductive Supply (w : ℕ) where
  | replay (xs : Tape w)
  | finite (words : ℕ)
  | fresh

variable {w : ℕ} {g : Shape} {β γ : Type}

/-- An isolated caller sees every exit field and buffer, but cannot inspect
the cursor or access the tape. Use `id` for the full result. -/
def Result.closed (r : Result w) := (r.control, r.memory)

/-- Only admitted calls can be made. A caller may use all previous replies
to select the next store and supply. -/
structure Contract (w : ℕ) (g : Shape) (β : Type) where
  allowed : Store w g → Supply w → Prop
  observe : Result w → β

noncomputable section

/-- The unprojected exit law. Divergence contributes zero weight. -/
def Supply.law (c : Stmt w g) (s : Store w g) : Supply w → Weight (Result w)
  | .replay xs => pushforward State.result (sem (interpret .tape c) { store := s, tape := xs })
  | .finite k => finiteLaw c s k
  | .fresh => freshLaw c s

theorem Supply.subprob (u : Supply w) (c : Stmt w g) (s : Store w g) :
    Weight.IsSubprob (u.law c s) := by
  cases u with
  | replay xs =>
    simpa only [law, Weight.IsSubprob, mass_pushforward] using
      Lang.subprob .tape c { store := s, tape := xs }
  | finite k =>
    apply (iid_probability (uniform_prob (by positivity : 0 < 2 ^ w)) k).isSubprob.bind
    intro xs
    simpa only [Weight.IsSubprob, mass_pushforward] using
      Lang.subprob .tape c { store := s, tape := xs }
  | fresh =>
    simpa only [law, freshLaw, Weight.IsSubprob, mass_pushforward] using
      Lang.subprob .fresh c { store := s }

/-- Expected words recorded on exits, including faults and requests. For
expected consumption of the entire run one must also prove total mass one. -/
def exitWords (μ : Weight (Result w)) : ℝ≥0∞ :=
  Weight.expectation μ fun r => r.cursor

/-- A fixed cursor certifies both termination and the expected word count. -/
theorem exitWords_of_cursor {μ : Weight (Result w)} {n : ℕ}
    (h : pushforward Result.cursor μ = Weight.pure n) :
    Weight.IsProbability μ ∧ exitWords μ = n := by
  constructor
  · rw [Weight.IsProbability, ← mass_pushforward Result.cursor μ, h, Weight.mass_pure]
  · have e := Weight.expectation_pushforward Result.cursor μ (fun i => (i : ℝ≥0∞))
    rw [h, Weight.expectation_pure] at e
    exact e.symm

/-- An observation constant on all tapes of the specified length is a point
mass. There is no need to enumerate the words. -/
theorem observe_iid_const {α : Type} {μ : Weight α} (prob : Weight.IsProbability μ)
    (k : ℕ) (f : List α → β) (y : β) (h : ∀ xs, xs.length = k → f xs = y) :
    pushforward f (iid μ k) = Weight.pure y := by
  induction k generalizing f with
  | zero => rw [iid, pushforward_pure, h [] rfl]
  | succ k ih =>
    rw [iid, pushforward_bind, ← Weight.bind_const_of_isProbability μ prob (Weight.pure y)]
    apply Weight.bind_congr_on_support
    intro x _
    rw [pushforward_pushforward]
    exact ih _ fun xs len => h (x :: xs) (by simp [len])

/-- Recover any request-aware observation of the fresh law from the
increasing limit of completed finite observations, starting at any capacity. -/
theorem fresh_observed (c : Stmt w g) {s : Store w g} (live : s.control.needs = false)
    (obs : Result w → β) (needs : β → Bool) (detect : ∀ r, needs (obs r) = r.control.needs)
    (start : ℕ) :
    pushforward obs (freshLaw c s) =
      ⨆ k, Weight.bind (pushforward obs (finiteLaw c s (max start k)))
        (fun y => if needs y then 0 else Weight.pure y) := by
  let completed := fun k =>
    Weight.restrict (finiteLaw c s k) (fun r => r.control.needs = false)
  have lim : freshLaw c s = ⨆ k, completed (max start k) := by
    rw [fresh_eq_iSup c s live]
    exact le_antisymm (iSup_le fun k =>
      le_iSup_of_le k (completed_mono c s (le_max_right start k)))
      (iSup_le fun k => le_iSup completed (max start k))
  rw [lim, pushforward_iSup obs (fun k => completed (max start k))
    (fun _ _ h => completed_mono c s (max_le_max_left _ h))]
  apply iSup_congr
  intro k
  rw [bind_pushforward]
  funext y
  rw [pushforward, Weight.bind_apply, Weight.bind_apply]
  apply tsum_congr
  intro r
  cases h : r.control.needs <;> simp [completed, detect, h]

/-- Agreement at all sufficiently large capacities suffices when the
projection retains enough information to recognize refill requests. -/
theorem fresh_of_finite {a b : Stmt w g} {s : Store w g} (live : s.control.needs = false)
    (obs : Result w → β) (needs : β → Bool) (detect : ∀ r, needs (obs r) = r.control.needs)
    (start : ℕ) (eq : ∀ k, start ≤ k →
      pushforward obs (finiteLaw a s k) = pushforward obs (finiteLaw b s k)) :
    pushforward obs (freshLaw a s) = pushforward obs (freshLaw b s) := by
  rw [fresh_observed a live obs needs detect start, fresh_observed b live obs needs detect start]
  exact iSup_congr fun k => by rw [eq _ (le_max_left _ _)]

/-- A per-tape simulation transfers to every supply, with all fields public. -/
theorem Supply.eq_of_replay {a b : Stmt w g} {s : Store w g} (u : Supply w)
    (live : s.control.needs = false)
    (eq : ∀ xs, law a s (.replay xs) = law b s (.replay xs)) :
    u.law a s = u.law b s := by
  have finite (k : ℕ) : finiteLaw a s k = finiteLaw b s k :=
    Weight.bind_congr_on_support _ fun xs _ => eq xs
  cases u with
  | replay xs => exact eq xs
  | finite k => exact finite k
  | fresh =>
    rw [law, law, fresh_eq_iSup a s live, fresh_eq_iSup b s live]
    exact iSup_congr fun k => by rw [finite k]

namespace Contract

/-- A finite-buffer rule also applies under fresh input if all sufficiently
large capacities are allowed and the observation identifies refill requests. -/
def buffered (obs : Result w → β) (ok : Store w g → ℕ → Prop) : Contract w g β where
  observe := obs
  allowed s
    | .replay _ => False
    | .finite k => ok s k
    | .fresh => s.control.needs = false ∧ ∃ start, ∀ k, start ≤ k → ok s k

variable (I : Contract w g β)

/-- Pointwise equality of the projected subprobabilities, including termination mass. -/
def Equivalent (a b : Stmt w g) : Prop :=
  ∀ s u, I.allowed s u → pushforward I.observe (Supply.law a s u) =
    pushforward I.observe (Supply.law b s u)

/-- A further public transformation cannot distinguish equivalent entries. -/
theorem Equivalent.map {I : Contract w g β} {a b : Stmt w g} (h : I.Equivalent a b)
    (f : β → γ) : (Contract.mk I.allowed (f ∘ I.observe)).Equivalent a b := by
  intro s u ok
  have e := congrArg (pushforward f) (h s u ok)
  rw [pushforward_pushforward, pushforward_pushforward] at e
  exact e

/-- Requests carry the proof of the caller's input obligations. -/
abbrev Request := {p : Store w g × Supply w // I.allowed p.1 p.2}

/-- Most recent call first, including its inputs and visible reply. -/
abbrev History := List (I.Request × β)

/-- A client may randomize or stop. Only the public history is available. -/
structure Client where
  next : I.History → Weight (Option I.Request)
  valid : ∀ h, Weight.IsSubprob (next h)

/-- Up to `n` more calls. A stop returns the current history. A divergent
call loses that path's mass, as in the one-call semantics. -/
def transcript (c : Stmt w g) (client : I.Client) : ℕ → I.History → Weight I.History
  | 0, h => Weight.pure h
  | n + 1, h => Weight.bind (client.next h) fun
    | none => Weight.pure h
    | some q =>
      Weight.bind (pushforward I.observe (q.val.2.law c q.val.1)) fun y =>
        transcript c client n ((q, y) :: h)

theorem transcript_subprob (c : Stmt w g) (client : I.Client) (n : ℕ) (h : I.History) :
    Weight.IsSubprob (I.transcript c client n h) := by
  induction n generalizing h with
  | zero => exact Weight.isSubprob_pure _
  | succ n ih =>
    rw [transcript]
    apply (client.valid h).bind
    rintro (_ | q)
    · exact Weight.isSubprob_pure _
    · apply Weight.IsSubprob.bind _ (fun y => ih ((q, y) :: h))
      simpa only [Weight.IsSubprob, mass_pushforward] using q.val.2.subprob c q.val.1

/-- The one-call proof obligation characterizes all bounded adaptive
experiments on this interface, including clients that stop early. -/
theorem equivalent_iff_transcript (a b : Stmt w g) :
    I.Equivalent a b ↔ ∀ (client : I.Client) (n : ℕ),
      I.transcript a client n [] = I.transcript b client n [] := by
  constructor
  · intro eq client n
    suffices ∀ h, I.transcript a client n h = I.transcript b client n h from this []
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro h
      rw [transcript, transcript]
      apply Weight.bind_congr_on_support
      rintro (_ | q) _
      · rfl
      · simp only [eq _ _ q.property, ih]
  · intro all s u ok
    let q : I.Request := ⟨(s, u), ok⟩
    let once : I.Client := ⟨fun _ => Weight.pure (some q), fun _ => Weight.isSubprob_pure _⟩
    let reply : I.History → Weight β
      | (_, y) :: _ => Weight.pure y
      | [] => 0
    have h := congrArg (fun μ => Weight.bind μ reply) (all once 1)
    simpa only [transcript, once, q, Weight.pure_bind, Weight.bind_assoc, reply,
      Weight.bind_pure] using h

end Contract
end
end Kuno.Lang
