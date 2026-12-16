import RelationalOutcomeLogic.Prob.CertificateSearch
import RelationalOutcomeLogic.Examples.Probability.SpeculativeDecoding.Sampler
import RelationalOutcomeLogic.Tactics

/-!
# Speculative decoding under a grammar mask

A grammar can forbid a proposed token. A fresh draw from the masked target
always respects the grammar, but can double-count tokens already accepted.
This models the failure mode reported in vLLM issue #60451 at one position.

We isolate the case where every allowed draft can be accepted immediately.
In general, allowed proposals may still need the probability-ratio test.
The finite example runs both fallback policies and checks the resulting
coupling or deficit against the full three-token alphabet.
-/

namespace RelOL.Prob.Speculative.Structured

open scoped ENNReal NNRat
open Generic (Derives)
open RelOL.Prob.Finite

variable {α : Type}

/-- Draw a proposal, keep allowed tokens and resample forbidden tokens. -/
def keepOrRedraw (valid : α → Prop) (q f : Weight α) : Cmd α :=
  .seq (.act fun _ => q) (.ite valid .skip (.act fun _ => f))

open Classical in
private theorem redraw_law (p q : Distribution α) (valid : α → Prop)
    (allowed : ∀ a, valid a → q.weight a ≤ p.weight a)
    (masked : ∀ a, ¬ valid a → p.weight a = 0) (f : Weight α) :
    Weight.bind q.weight (fun a => if valid a then Weight.pure a else f) =
      overlap p q + rejectionMass p q • f := by
  have kept : Weight.restrict q.weight valid = overlap p q := by
    funext a
    by_cases h : valid a
    · simp [overlap, h, min_eq_right (allowed a h)]
    · simp [overlap, h, masked a h]
  have removed : Weight.restrict q.weight (fun a => ¬ valid a) = rejectedProposal p q := by
    funext a
    by_cases h : valid a
    · simp [rejectedProposal, overlap, h, min_eq_right (allowed a h)]
    · simp [rejectedProposal, overlap, h, masked a h]
  rw [Weight.bind_ite, kept, removed, Weight.bind_pure, Weight.bind_const, mass_rejectedProposal]

/-- If every allowed draft can be accepted immediately, the forbidden proposals
fund exactly the residual. With zero rejection mass any fallback works. -/
theorem guard_correct (p q : Distribution α) (valid : α → Prop)
    (allowed : ∀ a, valid a → q.weight a ≤ p.weight a)
    (masked : ∀ a, ¬ valid a → p.weight a = 0) (f : Weight α)
    (fallback : rejectionMass p q = 0 ∨ f = correction p q) :
    Derives (couple Eq) (.act fun _ => p.weight) (keepOrRedraw valid q.weight f) (couple Eq) := by
  rol_vcg
  intros
  have eq : rejectionMass p q • f = rejectionMass p q • correction p q := by
    rcases fallback with h | rfl
    · simp [h]
    · rfl
  rw [redraw_law p q valid allowed masked, eq, rejection_smul_correction, overlap_add_residual]

/-- A positive chance of rejection forces the fallback distribution uniquely.
Even a normalized alternative with the same support can fail this judgment. -/
theorem guard_correct_iff (p q : Distribution α) (valid : α → Prop)
    (allowed : ∀ a, valid a → q.weight a ≤ p.weight a)
    (masked : ∀ a, ¬ valid a → p.weight a = 0) (f : Weight α) :
    Derives (couple Eq) (.act fun _ => p.weight) (keepOrRedraw valid q.weight f) (couple Eq) ↔
      rejectionMass p q = 0 ∨ f = correction p q := by
  refine ⟨fun proof => ?_, guard_correct p q valid allowed masked f⟩
  by_cases zero : rejectionMass p q = 0
  · exact .inl zero
  right
  funext a
  have h := coupled_eq_iff.mp (prhl_iff_quad.mpr proof.sound a a rfl)
  classical
  change p.weight = Weight.bind q.weight (fun a => if valid a then Weight.pure a else f) at h
  rw [redraw_law p q valid allowed masked] at h
  have balance : overlap p q + rejectionMass p q • f =
      overlap p q + rejectionMass p q • correction p q := by
    rw [← h, rejection_smul_correction, overlap_add_residual]
  have finite : overlap p q a ≠ ⊤ := ne_top_of_le_ne_top (p.weight_ne_top a) (min_le_left _ _)
  have bound := ne_top_of_le_ne_top ENNReal.one_ne_top (rejectionMass_le_one p q)
  exact (ENNReal.mul_right_inj zero bound).mp
    ((ENNReal.add_right_inj finite).mp (congrFun balance a))

/-! ## A finite regression case

The target splits its mass between tokens 0 and 1. The draft splits its
mass between 0 and the forbidden token 2. Accepting 0 already fills its
entire target mass, so the correction must return 1.
-/

abbrev Token := Fin 3

def target : Row Token := fun x => if x = 2 then 0 else 1/2

def draft : Row Token := fun x => if x = 1 then 0 else 1/2

def direct : Program Token := .act fun _ => target

def verify (fallback : Row Token) : Program Token :=
  .seq (.act fun _ => draft) (.ite (· != 2) .skip (.act fun _ => fallback))

def corrected : Program Token := verify (point 1)

def faulty : Program Token := verify target

/-- All three programs ignore their initial token. Compare the rows at 0. -/
def compareOutputs (c : Program Token) :=
  search Eq (direct.run 0) (c.run 0) [0, 1, 2] [0, 1, 2]

/-- Every input gives a normalized law with exactly the target support. -/
theorem faulty_passes_support_checks :
    ∀ a : Token, (∑ b, faulty.run a b) = 1 ∧
      ∀ b, faulty.run a b ≠ 0 ↔ target b ≠ 0 := by
  decide +kernel

/-- The probability of the second allowed token has been halved. -/
theorem second_token_bias : direct.run 0 1 = 1/2 ∧ faulty.run 0 1 = 1/4 := by
  decide +kernel

/-- The discovered deficit refutes the command judgment by soundness. -/
theorem faulty_refuted :
    ¬ Derives (couple Eq) direct.toCmd faulty.toCmd (couple Eq) :=
  direct.refute faulty 0 0 (Coupled.pure rfl)
    ((compareOutputs faulty).refutes (by decide +kernel))

/-- The computed joint proves equality of the output laws from any related starts. -/
theorem corrected_derivation :
    Derives (couple Eq) direct.toCmd corrected.toCmd (couple Eq) :=
  direct.executes.coupling corrected.executes fun _ _ _ =>
    (compareOutputs corrected).coupled (by decide +kernel)

end RelOL.Prob.Speculative.Structured
