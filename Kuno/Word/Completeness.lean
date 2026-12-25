import Kuno.Word.Logic

/-! # Relative completeness -/

/-!
## Exact semantic assertions

Relative completeness for unrestricted semantic assertions. Derive the exact
exit layers of each loop, then apply consequence to obtain the requested relation.
-/

section
universe u v

namespace RelOL.Generic

open OutcomeModel

variable {M : Type u → Type v} [OutcomeModel M] [∀ α, CompleteLattice (M α)]
variable [IterationModel M] {α β : Type u}

namespace Derives

/-- All outcomes reaching the guard test in round `n`, before splitting. -/
private noncomputable def rounds (g : α → Prop) (k : α → M α) (x : M α) : ℕ → M α
  | 0 => x
  | n + 1 => bind (filter g (rounds g k x n)) k

private theorem exact_while (g : α → Prop) (c : Cmd M α) (x : M α)
    (ih : ∀ z, Derives (exactly z z) c c (exactly (bind z (sem c)) (bind z (sem c)))) :
    Derives (exactly x x) (.while g c) (.while g c)
      (exactly (bind x (sem (.while g c))) (bind x (sem (.while g c)))) := by
  let r := rounds g (sem c) x
  let m := fun n => filter g (r n)
  let e := fun n => filter (fun a => ¬ g a) (r n)
  have active : ∀ n, SupportedIn g (m n) := fun _ => supportedIn_filter _ _
  have exits : ∀ n, SupportedIn (fun a => ¬ g a) (e n) := fun _ => supportedIn_filter _ _
  have init : add (m 0) (e 0) = x := filter_partition g (r 0)
  have step : ∀ n, bind (m n) (sem c) = add (m (n + 1)) (e (n + 1)) :=
    fun n => (filter_partition g (r (n + 1))).symm
  have total := bind_loopSem_eq_osum g (sem c) m e active exits step
  rw [sem_while, ← init, total]
  refine while_exact m e m e (fun n => ⟨active n, active n⟩)
    (fun n => ⟨exits n, exits n⟩) ?_
  intro n
  rw [← step n]
  exact ih (m n)

/-- Structural induction derives the exact result on an arbitrary input outcome. -/
theorem exact_run (c : Cmd M α) (x : M α) :
    Derives (exactly x x) c c (exactly (bind x (sem c)) (bind x (sem c))) := by
  classical
  induction c generalizing x with
  | skip => exact Executes.skip x
  | act k => exact Executes.act x
  | seq c d ih jh => exact Executes.seq (k := sem c) (l := sem d) ih jh x
  | choice c d ih jh => exact Executes.choice (k := sem c) (l := sem d) ih jh x
  | ite g c d ih jh => exact Executes.ite (g := g) (k := sem c) (l := sem d) ih jh x
  | «while» g c ih => exact exact_while g c x ih

/-- Relative completeness for arbitrary predicates on outcomes. The final
entailment may use the full mathematical content of the semantic specification. -/
theorem complete {P Q : RAssn M α β} {c : Cmd M α} {d : Cmd M β}
    (valid : quad P (sem c) (sem d) Q) : Derives P c d Q :=
  Executes.derive (k := sem c) (j := sem d) (exact_run c) (exact_run d) valid

/-- Every paired sequence admits an intermediate assertion. The preimage of
the postcondition through the suffix is one such assertion. -/
theorem seq_iff {P Q : RAssn M α β} {c c' : Cmd M α} {d d' : Cmd M β} :
    Derives P (.seq c c') (.seq d d') Q ↔
      ∃ I, Derives P c d I ∧ Derives I c' d' Q := by
  refine ⟨fun proof => ?_, fun ⟨_, first, second⟩ => first.seq second⟩
  let I : RAssn M α β := fun x y => Q (bind x (sem c')) (bind y (sem d'))
  refine ⟨I, complete ?_, complete (fun _ _ h => h)⟩
  intro x y hp
  unfold I
  rw [OutcomeModel.bind_assoc, OutcomeModel.bind_assoc]
  exact proof.sound x y hp

end Derives

/-- Derivability and validity coincide for the full semantic assertion language. -/
theorem derives_iff_quad {P Q : RAssn M α β} {c : Cmd M α} {d : Cmd M β} :
    Derives P c d Q ↔ quad P (sem c) (sem d) Q :=
  ⟨Derives.sound, Derives.complete⟩

end RelOL.Generic
end

/-!
## Observable sampler contracts

The converse uses pRelOL completeness. The direct and relational proofs
of individual sampler replacements are checked independently of this module.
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
