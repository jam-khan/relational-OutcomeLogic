import Kuno.Logic.Judgment
import RelationalOutcomeLogic.Generic.Completeness

/-!
# Relative completeness at the observation boundary

This module uses full pRelOL completeness only for the converse. Concrete
sampler proofs depend on the constructive rules in Rules and Judgment.
-/

namespace Kuno.Logic
open Lang RelOL RelOL.Prob
open scoped ENNReal

variable {w : ℕ} {g : Shape} {β : Type} {a b : Stmt w g} {I : Contract w g β}

/-- Relative to pRelOL's unrestricted assertions, every valid observation
contract has a derivation. No termination or finite-support hypothesis is needed. -/
theorem Proves.complete (same : I.Equivalent a b) : Proves I a b := by
  intro s u ok
  have eq := same s u ok
  have bound := u.subprob b s
  rw [law_eq, law_eq, pushforward_pushforward, pushforward_pushforward] at eq
  rw [Weight.IsSubprob, law_eq, mass_pushforward] at bound
  apply Generic.Derives.complete
  rintro _ _ ⟨rfl, rfl⟩
  exact (coupled_observe_iff (fun x : State w g => I.observe x.result)
    (fun y : State w g => I.observe y.result)
    (ne_top_of_le_ne_top ENNReal.one_ne_top bound)).mpr eq

/-- Derivability characterizes indistinguishability by all permitted
bounded clients, even when they randomize and adapt later inputs. -/
theorem proves_iff_transcript :
    Proves I a b ↔ ∀ (client : I.Client) (n : ℕ),
      I.transcript a client n [] = I.transcript b client n [] :=
  (show Proves I a b ↔ I.Equivalent a b from ⟨Proves.sound, Proves.complete⟩).trans
    (I.equivalent_iff_transcript a b)

end Kuno.Logic
