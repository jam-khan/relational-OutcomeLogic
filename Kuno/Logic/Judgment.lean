import Kuno.Logic.Rules

/-!
# Closing a relational proof at a sampler boundary

The two executions start with the same marginal input law. The proof may
couple their inputs differently. Only a final projection can hide the cursor.
-/

namespace Kuno.Logic
open Lang RelOL RelOL.Prob
open Generic (Derives couple exactly)
open scoped ENNReal

variable {w : ℕ} {g : Shape} {β : Type}
  {a b c : Stmt w g} {s : Store w g} {u : Supply w}
  {Q : Result w → Result w → Prop} {I : Contract w g β}

def policy : Supply w → Policy
  | .fresh => .fresh
  | _ => .tape

noncomputable section

/-- Finite randomness is supplied at entry. Fresh randomness is drawn inside
the command. A replay request fixes the initial tape on both sides. -/
def inputs (s : Store w g) : Supply w → Weight (State w g)
  | .replay xs => Weight.pure { store := s, tape := xs }
  | .finite k => pushforward (fun xs => { store := s, tape := xs }) (iid (uniform (2 ^ w)) k)
  | .fresh => Weight.pure { store := s }

/-- A pRelOL derivation for a single call, before hiding any exit fields. -/
def Claim (s : Store w g) (u : Supply w) (a b : Stmt w g) (Q : Result w → Result w → Prop) :=
  Derives (exactly (inputs s u) (inputs s u)) (interpret (policy u) a) (interpret (policy u) b)
    (couple fun x y => Q x.result y.result)

/-- A derivation for every call that the interface admits. -/
def Proves (I : Contract w g β) (a b : Stmt w g) : Prop :=
  ∀ s u, I.allowed s u → Claim s u a b (fun x y => I.observe x = I.observe y)

/-- Choose a joint input law, align the programs, then discharge the exit relation. -/
theorem Claim.of_align {R S : State w g → State w g → Prop}
    (init : Coupled R (inputs s u) (inputs s u)) (steps : Align (policy u) R a b S)
    (exit : ∀ x y, S x y → Q x.result y.result) : Claim s u a b Q :=
  Derives.consequence (Generic.exactly_entail_iff.mpr init) steps (Generic.couple_mono exit)

/-- Work backward through deterministic blocks to an input coupling. -/
theorem Claim.of_updates {f k : State w g → State w g}
    (left : Update (policy u) a f) (right : Update (policy u) b k)
    (init : Coupled (fun x y => Q (f x).result (k y).result) (inputs s u) (inputs s u)) :
    Claim s u a b Q :=
  Claim.of_align init (Align.update (S := fun x y => Q x.result y.result) left right
    (fun _ _ h => h)) (fun _ _ h => h)

/-- A fresh pair of calls starts at two copies of the given state. -/
theorem Claim.of_fresh (steps : Align .fresh
    (fun x y => x = { store := s } ∧ y = { store := s }) a b
    (fun x y => Q x.result y.result)) : Claim s .fresh a b Q :=
  Claim.of_align (Coupled.pure ⟨rfl, rfl⟩) steps (fun _ _ h => h)

theorem Claim.post {T : Result w → Result w → Prop} (proof : Claim s u a b Q)
    (imp : ∀ x y, Q x y → T x y) : Claim s u a b T :=
  Derives.post proof (Generic.couple_mono fun x y => imp x.result y.result)

/-- Factoring out the initial distribution gives exactly the existing call semantics. -/
theorem law_eq (a : Stmt w g) (s : Store w g) (u : Supply w) :
    u.law a s = pushforward State.result (semLift (interpret (policy u) a) (inputs s u)) := by
  cases u with
  | replay => rw [Supply.law, inputs, semLift_pure]; rfl
  | fresh => rw [Supply.law, freshLaw, inputs, semLift_pure]; rfl
  | finite => rw [Supply.law, inputs, semLift, bind_pushforward, pushforward_bind]; rfl

theorem Claim.sound (proof : Claim s u a b Q) : Coupled Q (u.law a s) (u.law b s) := by
  rw [law_eq, law_eq]
  have h := Derives.sound proof _ _ (Generic.exactly_self _ _)
  exact Coupled.pushforward h State.result State.result (fun _ _ rel => rel)

theorem Proves.sound (proof : Proves I a b) : I.Equivalent a b := fun s u ok =>
  coupled_eq_iff.mp ((proof s u ok).sound.pushforward I.observe I.observe fun _ _ e => e)

theorem Proves.transcript (proof : Proves I a b) (client : I.Client) (n : ℕ) :
    I.transcript a client n [] = I.transcript b client n [] :=
  (I.equivalent_iff_transcript _ _).mp proof.sound client n

/-- A lower bound on words saved per call. Finite, normalized source costs
exclude claims based on missing mass or infinite expected consumption. -/
structure Improves (I : Contract w g β) (a b : Stmt w g) (saving : ℝ≥0∞) : Prop where
  same : I.Equivalent a b
  total : ∀ s u, I.allowed s u → Weight.IsProbability (u.law a s)
  finite : ∀ s u, I.allowed s u → exitWords (u.law a s) ≠ ∞
  bound : ∀ s u, I.allowed s u → exitWords (u.law b s) + saving ≤ exitWords (u.law a s)

/-- A pathwise cursor bound in a coupling suffices for expected savings.
The paired runs need not receive identical random words. -/
theorem Improves.of_claim {saving : ℝ≥0∞}
    (proof : ∀ s u, I.allowed s u → Claim s u a b (fun x y =>
      I.observe x = I.observe y ∧ (y.cursor : ℝ≥0∞) + saving ≤ x.cursor))
    (total : ∀ s u, I.allowed s u → Weight.IsProbability (u.law a s))
    (finite : ∀ s u, I.allowed s u → exitWords (u.law a s) ≠ ∞) :
    Improves I a b saving := by
  refine ⟨Proves.sound (fun s u ok => (proof s u ok).post fun _ _ h => h.1), total, finite, ?_⟩
  intro s u ok
  have pair := (proof s u ok).sound
  have one : Weight.mass (u.law b s) = 1 := pair.mass_eq.symm.trans (total s u ok)
  have cost := pair.swap.expectation_le (fun y => (y.cursor : ℝ≥0∞) + saving)
    (fun x => x.cursor) (fun _ _ h => h.2)
  rw [Weight.expectation_add_cost, Weight.expectation_const, one, one_mul] at cost
  exact cost

variable {m n : ℝ≥0∞}

/-- The target inherits normalization and finite expected cost. -/
theorem Improves.target (h : Improves I a b m) (ok : I.allowed s u) :
    Weight.IsProbability (u.law b s) ∧ exitWords (u.law b s) ≠ ∞ := by
  have mass := congrArg Weight.mass (h.same s u ok)
  rw [mass_pushforward, mass_pushforward] at mass
  exact ⟨mass.symm.trans (h.total s u ok),
    ne_top_of_le_ne_top (h.finite s u ok) (le_self_add.trans (h.bound s u ok))⟩

/-- Consecutive optimizations under the same interface add their savings. -/
theorem Improves.trans (first : Improves I a b m) (second : Improves I b c n) :
    Improves I a c (m + n) := by
  refine ⟨fun s u ok => (first.same s u ok).trans (second.same s u ok),
    first.total, first.finite, ?_⟩
  intro s u ok
  rw [add_comm m n, ← add_assoc]
  exact (add_le_add (second.bound s u ok) le_rfl).trans (first.bound s u ok)

end
end Kuno.Logic
