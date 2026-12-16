import RelationalOutcomeLogic.Generic.ProofSystem
import RelationalOutcomeLogic.Generic.Refutation

/-!
# Relative completeness for semantic assertions

First derive the exact result of one command run on both sides. A conditional
partitions its input by the guard. At a loop, partition the input to each guard
test and use the exact exit layers as the family in the while rule. Pairing
handles unrelated command shapes. Only the last consequence step needs the
given semantic specification.

This module is separate from the rules and tactics that construct client proofs.
-/

universe u v

namespace RelOL.Generic

open OutcomeModel

variable {M : Type u → Type v} [OutcomeModel M] [∀ α, CompleteLattice (M α)]
variable [IterationModel M] {α β : Type u}

namespace Derives

omit [IterationModel M] in
private theorem exact_ite (g : α → Prop) (c d : Cmd M α) (x : M α)
    (yes : ∀ z, Derives (exactly z z) c c (exactly (bind z (sem c)) (bind z (sem c))))
    (no : ∀ z, Derives (exactly z z) d d (exactly (bind z (sem d)) (bind z (sem d)))) :
    Derives (exactly x x) (.ite g c d) (.ite g c d)
      (exactly (bind x (sem (.ite g c d))) (bind x (sem (.ite g c d)))) := by
  let t := filter g x
  let f := filter (fun a => ¬ g a) x
  have ht : SupportedIn g t := supportedIn_filter _ _
  have hf : SupportedIn (fun a => ¬ g a) f := supportedIn_filter _ _
  have partition : add t f = x := filter_partition g x
  have pos : entail (exactly t t) (onSupport g g) := exactly_entail_iff.mpr ⟨ht, ht⟩
  have neg : entail (exactly f f) (onSupport (fun a => ¬ g a) (fun a => ¬ g a)) :=
    exactly_entail_iff.mpr ⟨hf, hf⟩
  have proof := Derives.ite (g := g) (h := g) pos neg (yes t) (no f)
  rw [oplus_exactly, oplus_exactly, partition, ← bind_sem_ite_pos ht c d,
    ← bind_sem_ite_neg hf c d, ← add_bind, partition] at proof
  exact proof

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
  induction c generalizing x with
  | skip =>
    rw [sem_skip, OutcomeModel.bind_pure]
    exact skip _
  | act k => exact act_exact x x k k
  | seq c d ih jh =>
    have proof := seq (ih x) (jh (bind x (sem c)))
    rw [OutcomeModel.bind_assoc] at proof
    exact proof
  | choice c d ih jh =>
    have proof := choice (ih x) (jh x)
    rw [oplus_exactly, ← bind_add] at proof
    exact proof
  | ite g c d ih jh => exact exact_ite g c d x ih jh
  | «while» g c ih => exact exact_while g c x ih

/-- Relative completeness for arbitrary predicates on outcomes. The final
entailment may use the full mathematical content of the semantic specification. -/
theorem complete {P Q : RAssn M α β} {c : Cmd M α} {d : Cmd M β}
    (valid : quad P (sem c) (sem d) Q) : Derives P c d Q :=
  of_exact fun x y hp => (pair (exact_run c x) (exact_run d y)).post
    (exactly_entail_iff.mpr (valid x y hp))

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

/-- A judgment is underivable exactly when the two commands can derive the
negated postcondition from an exact pair satisfying the precondition. -/
theorem not_derives_iff {P Q : RAssn M α β} {c : Cmd M α} {d : Cmd M β} :
    ¬ Derives P c d Q ↔
      ∃ x y, P x y ∧ Derives (exactly x y) c d (fun x' y' => ¬ Q x' y') := by
  simp only [derives_iff_quad, quad]
  exact falsification

end RelOL.Generic
