import RelationalOutcomeLogic.Generic.ProofSystem

/-!
# Exact execution by the command rules

An execution certificate gives the kernel of a command by deriving its action
on every input. Sequencing composes certificates, and a conditional partitions
the input even when both branches have positive mass. These rules let the
verification condition generator handle programs of different shapes.
-/

universe u v

namespace RelOL.Generic

open OutcomeModel

variable {M : Type u → Type v} [OutcomeModel M] [∀ α, CompleteLattice (M α)]
  {α β : Type u} {c d : Cmd M α} {k l : α → M α}

/-- Every exact input is taken to its image under the supplied kernel. -/
def Executes (c : Cmd M α) (k : α → M α) : Prop :=
  ∀ x, Derives (exactly x x) c c (exactly (bind x k) (bind x k))

namespace Executes

/-- Derivations at individual states determine a certificate on every input.
Indexed splitting combines the rows by binding the original input to them. -/
theorem of_pure (rows : ∀ a, Derives (exactly (OutcomeModel.pure a) (OutcomeModel.pure a)) c c
    (exactly (k a) (k a))) : Executes c k := by
  intro x
  refine Derives.consequence (exactly_entail_iff.mpr ?_)
    (Derives.splitFam (L := bind x) (R := bind x)
      (fun l f => OutcomeModel.bind_assoc x f l) (fun l f => OutcomeModel.bind_assoc x f l) rows) ?_
  · have id := (OutcomeModel.bind_pure x).symm
    exact ⟨OutcomeModel.pure, OutcomeModel.pure, id, id, fun _ => exactly_self _ _⟩
  · rintro _ _ ⟨f, g, rfl, rfl, h⟩
    exact ⟨congrArg (bind x) (funext fun a => (h a).1),
      congrArg (bind x) (funext fun a => (h a).2)⟩

/-- Skipping returns the input unchanged. -/
theorem skip : Executes (.skip : Cmd M α) OutcomeModel.pure := by
  intro x
  rw [OutcomeModel.bind_pure]
  exact .skip _

/-- A primitive command supplies its own kernel. -/
theorem act : Executes (.act k) k := fun x => .act_exact x x k k

/-- Compose kernels in program order. -/
theorem seq (first : Executes c k) (second : Executes d l) :
    Executes (.seq c d) (fun a => bind (k a) l) := by
  intro x
  rw [← OutcomeModel.bind_assoc]
  exact .seq (first x) (second _)

/-- Choice adds both outcomes, with no normalization. -/
theorem choice (left : Executes c k) (right : Executes d l) :
    Executes (.choice c d) (fun a => add (k a) (l a)) := by
  intro x
  rw [bind_add, ← oplus_exactly]
  exact .choice (left x) (right x)

/-- Branch on each input state separately and recombine the two outputs. -/
theorem ite {g : α → Prop} [DecidablePred g] (yes : Executes c k) (no : Executes d l) :
    Executes (.ite g c d) (fun a => if g a then k a else l a) := by
  apply of_pure
  intro a
  by_cases ha : g a
  · rw [ite_eq_left ha]
    refine .ite_pos ?_ (by simpa only [OutcomeModel.pure_bind] using yes (OutcomeModel.pure a))
    rintro _ _ ⟨rfl, rfl⟩
    simp [SupportedIn, filter, ha]
  · rw [ite_eq_right ha]
    refine .ite_neg ?_ (by simpa only [OutcomeModel.pure_bind] using no (OutcomeModel.pure a))
    rintro _ _ ⟨rfl, rfl⟩
    simp [SupportedIn, filter, ha]

/-- Reduce a paired judgment to one implication on the computed outcomes. -/
theorem derive {P Q : RAssn M α β} {e : Cmd M β} {j : β → M β}
    (left : Executes c k) (right : Executes e j)
    (check : ∀ x y, P x y → Q (bind x k) (bind y j)) : Derives P c e Q :=
  .of_exact fun x y hp => (Derives.pair (left x) (right y)).post
    (exactly_entail_iff.mpr (check x y hp))

/-- Exact inputs leave just the postcondition on the computed outputs. -/
theorem from_exact {x : M α} {y : M β} {Q : RAssn M α β} {e : Cmd M β} {j : β → M β}
    (left : Executes c k) (right : Executes e j)
    (check : Q (bind x k) (bind y j)) : Derives (exactly x y) c e Q :=
  (Derives.pair (left x) (right y)).post (exactly_entail_iff.mpr check)

open Algebra in
/-- For coupling assertions it suffices to check related pairs of states. -/
theorem coupling {K : Type v} [Semiring K] [SummationSemiring.{u} K] [CompleteLattice K]
    {a : Cmd (Weighted.Weight K) α} {b : Cmd (Weighted.Weight K) β}
    {f : α → Weighted.Weight K α} {h : β → Weighted.Weight K β}
    {R S : α → β → Prop} (left : Executes a f) (right : Executes b h)
    (check : ∀ x y, R x y → Weighted.Coupled S (f x) (h y)) :
    Derives (couple R) a b (couple S) :=
  derive left right (quad_couple check)

/-- Soundness identifies the certified kernel with the command semantics. -/
theorem sem_eq [IterationModel M] (run : Executes c k) : sem c = k := by
  funext a
  have h := (run (OutcomeModel.pure a)).sound_at (a := a) (b := a) (exactly_self _ _)
  simpa only [OutcomeModel.pure_bind] using h.1

end Executes

end RelOL.Generic
