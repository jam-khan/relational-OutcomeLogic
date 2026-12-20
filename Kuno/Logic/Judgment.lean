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
  {a b : Stmt w g} {s : Store w g} {u : Supply w}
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

theorem Proves.sound (proof : Proves I a b) : I.Equivalent a b :=
  Contract.Equivalent.ofCoupling fun s u ok => (proof s u ok).sound

theorem Proves.transcript (proof : Proves I a b) (client : I.Client) (n : ℕ) :
    I.transcript a client n [] = I.transcript b client n [] :=
  proof.sound.transcript client n

/-- A pRelOL proof of the pathwise bound supplies a coupling of exits. -/
theorem Improves.of_claim {saving : ℝ≥0∞}
    (proof : ∀ s u, I.allowed s u → Claim s u a b (fun x y =>
      I.observe x = I.observe y ∧ (y.cursor : ℝ≥0∞) + saving ≤ x.cursor))
    (total : ∀ s u, I.allowed s u → Weight.IsProbability (u.law a s))
    (finite : ∀ s u, I.allowed s u → exitWords (u.law a s) ≠ ∞) :
    Improves I a b saving :=
  Improves.ofCoupling (fun s u ok => (proof s u ok).sound) total finite

end
end Kuno.Logic
