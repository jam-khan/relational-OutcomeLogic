import RelationalOutcomeLogic.Generic.Execution
import RelationalOutcomeLogic.Prob.Language

/-!
# Exact execution on finite state spaces

A row records one nonnegative rational weight per state. It may have any
mass. In particular, adding alternatives does not divide their weights by two.
The evaluator and the program interpreted in the logic share the same syntax.
`Program.executes` connects them by derivation, including for mixed guards.
-/

universe u

namespace RelOL.Prob.Finite

open scoped NNRat NNReal ENNReal
open Generic (Executes Derives)

variable {α β : Type u}

/-- Exact, executable weights. The finiteness assumption enters at summation. -/
abbrev Row (α : Type u) := α → ℚ≥0

/-- Embed rational weights via the nonnegative reals. -/
noncomputable def embed : ℚ≥0 →+* ℝ≥0∞ :=
  ENNReal.ofNNRealHom.comp (NNRat.castHom ℝ≥0)

@[simp] theorem embed_lt {x y : ℚ≥0} : embed x < embed y ↔ x < y :=
  ENNReal.coe_lt_coe.trans NNRat.cast_lt

/-- Interpret a rational row as an outcome in the probability model. -/
noncomputable def toWeight (r : Row α) : Weight α := fun a => embed (r a)

/-- Embedding commutes with the mass of any finite event. -/
theorem eventMass_toWeight (r : Row α) (A : Finset α) :
    Weight.eventMass (toWeight r) A = embed (∑ a ∈ A, r a) :=
  (map_sum embed r A).symm

/-- A row of mass one is a probability distribution in the logic. -/
theorem isProbability [Fintype α] {r : Row α} (h : ∑ a, r a = 1) :
    Weight.IsProbability (toWeight r) := by
  rw [Weight.IsProbability, ← Weight.eventMass_univ, eventMass_toWeight, h, map_one]

/-- Rational point mass. -/
def point [DecidableEq α] (a : α) : Row α := fun b => if b = a then 1 else 0

@[simp] theorem toWeight_point [DecidableEq α] (a : α) :
    toWeight (point a) = Weight.pure a := by
  funext b
  by_cases h : b = a <;> simp [toWeight, point, Weight.pure_apply, h]

/-- Apply a transition matrix, summing over the intermediate state. -/
def bind [Fintype α] (r : Row α) (k : α → Row β) : Row β :=
  fun b => ∑ a, r a * k a b

@[simp] theorem toWeight_bind [Fintype α] (r : Row α) (k : α → Row β) :
    toWeight (bind r k) = Weight.bind (toWeight r) (fun a => toWeight (k a)) := by
  funext b
  simp only [Weight.bind_apply, tsum_fintype, toWeight, bind, map_sum, map_mul]

/-- A finite program has computable guards and rational kernels. -/
inductive Program (α : Type u) where
  | skip
  | act (k : α → Row α)
  | seq (c d : Program α)
  | ite (g : α → Bool) (c d : Program α)
  | choice (c d : Program α)

namespace Program

/-- An update with no randomness. -/
def assign [DecidableEq α] (f : α → α) : Program α := .act fun a => point (f a)

/-- Interpret the program using the existing probabilistic commands. -/
noncomputable def toCmd : Program α → Prob.Cmd α
  | .skip => .skip
  | .act k => .act fun a => toWeight (k a)
  | .seq c d => .seq c.toCmd d.toCmd
  | .ite g c d => .ite (fun a => g a) c.toCmd d.toCmd
  | .choice c d => .choice c.toCmd d.toCmd

/-- Run at most `n` guard tests. Unfinished runs contribute no mass. -/
def truncate (g : α → Bool) (c : Program α) : ℕ → Program α
  | 0 => .act fun _ _ => 0
  | n + 1 => .ite g (.seq c (truncate g c n)) .skip

/-- The finite unrolling agrees with the logic's underapproximation. -/
theorem toCmd_truncate (g : α → Bool) (c : Program α) (n : ℕ) :
    (truncate g c n).toCmd = Generic.Cmd.truncate (fun a => g a) c.toCmd n := by
  induction n with
  | zero =>
    have h : toWeight (fun _ : α => 0) = 0 := funext fun _ => map_zero embed
    rw [truncate, toCmd, Generic.Cmd.truncate, h]
    rfl
  | succ n ih => simp only [truncate, toCmd, Generic.Cmd.truncate, ih]

variable [Fintype α] [DecidableEq α]

/-- Compute the output from one initial state using exact rational arithmetic. -/
def run : Program α → α → Row α
  | .skip, a => point a
  | .act k, a => k a
  | .seq c d, a => bind (c.run a) d.run
  | .ite g c d, a => if g a then c.run a else d.run a
  | .choice c d, a => fun b => c.run a b + d.run a b

/-- The command rules certify the evaluator on arbitrary input weights. -/
theorem executes (c : Program α) : Executes c.toCmd (fun a => toWeight (c.run a)) := by
  induction c with
  | skip =>
    simp only [toCmd, run, toWeight_point]
    exact Executes.skip
  | act => exact Executes.act
  | seq c d ih jh =>
    simp only [toCmd, run, toWeight_bind]
    exact ih.seq jh
  | choice c d ih jh =>
    have add (a : α) : toWeight ((c.choice d).run a) = toWeight (c.run a) + toWeight (d.run a) :=
      funext fun _ => map_add embed _ _
    simp only [toCmd, add]
    exact ih.choice jh
  | ite g c d ih jh =>
    simp only [toCmd, run, apply_ite toWeight]
    exact Executes.ite (g := fun a => g a) ih jh

/-- Soundness of rational execution in the existing command semantics. -/
theorem sem_toCmd (c : Program α) (a : α) :
    sem c.toCmd a = toWeight (c.run a) := congrFun c.executes.sem_eq a

/-- A postcondition on the two computed rows suffices for a derivation. -/
theorem derive {β : Type u} [Fintype β] [DecidableEq β] (c : Program α) (d : Program β)
    (a : α) (b : β) {Q : RAssn α β}
    (h : Q (toWeight (c.run a)) (toWeight (d.run b))) :
    Derives (exactly (Weight.pure a) (Weight.pure b)) c.toCmd d.toCmd Q := by
  apply c.executes.from_exact d.executes
  simpa only [Weight.outcome_bind, Weight.pure_bind] using h

end Program

end RelOL.Prob.Finite
