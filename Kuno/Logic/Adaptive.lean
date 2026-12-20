import Kuno.Logic.Judgment

/-! Expected consumption for a client that can choose to stop after each
reply. Each issued call incurs its charge, even if the client later diverges. -/

namespace Kuno.Logic
open Lang RelOL RelOL.Prob
open scoped ENNReal
noncomputable section

variable {w : ℕ} {g : Shape} {β : Type} {I : Contract w g β}
  {a b : Stmt w g} {saving : ℝ≥0∞}

/-- Sum a per-call expected charge along the same public histories as
`Contract.transcript`. A client stop has zero cost. -/
def expected (c : Stmt w g) (client : I.Client) (charge : I.Request → ℝ≥0∞) :
    ℕ → I.History → ℝ≥0∞
  | 0, _ => 0
  | n + 1, h => Weight.expectation (client.next h) fun
    | none => 0
    | some q => charge q + Weight.expectation (pushforward I.observe (q.val.2.law c q.val.1))
        (fun y => expected c client charge n ((q, y) :: h))

/-- Charge the expected cursor on each issued call. Use for normalized samplers. -/
def expectedWords (c : Stmt w g) (client : I.Client) :=
  expected c client (fun q => exitWords (q.val.2.law c q.val.1))

/-- The expected number of issued calls can be smaller than the horizon. -/
def expectedCalls (c : Stmt w g) (client : I.Client) :=
  expected c client (fun _ => 1)

/-- Savings accumulate with the expected number of calls, including for
randomized clients whose later arguments depend on earlier responses. -/
theorem Improves.adaptive (proof : Improves I a b saving) (client : I.Client) (n : ℕ)
    (h : I.History) :
    expectedWords b client n h + saving * expectedCalls a client n h ≤
      expectedWords a client n h := by
  unfold expectedWords expectedCalls
  induction n generalizing h with
  | zero => simp [expected]
  | succ n ih =>
    rw [expected, expected, expected, ← expectation_const_mul_cost,
      ← Weight.expectation_add_cost]
    apply Weight.expectation_mono_on_support
    rintro (_ | q) _
    · simp
    · dsimp only
      rw [← proof.same q.val.1 q.val.2 q.property, mul_add, mul_one,
        ← expectation_const_mul_cost, add_add_add_comm, ← Weight.expectation_add_cost]
      exact add_le_add (proof.bound _ _ q.property)
        (Weight.expectation_mono_on_support _ fun y _ => ih ((q, y) :: h))

end
end Kuno.Logic
