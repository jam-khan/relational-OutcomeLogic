import RelationalOutcomeLogic.Expressivity
import RelationalOutcomeLogic.Examples.Set.Noninterference
import RelationalOutcomeLogic.Examples.Probability.Basics

/-!
# Examples for expressivity and refutation

A leak, coins with different biases, one-sided divergence and a relation with
infinitely many neighbors exercise the hypotheses of the characterization theorems.
-/

namespace RelOL.Expressivity.Examples

open Generic (Derives)

/-- The semantic GNI counterexample yields an exact pair of inputs and a
derivation that some left output has no low-equivalent right output. -/
theorem leak_counterexample :
    ∃ X Y, coupleL (fun _ _ => True) X Y ∧
      Derives (Generic.exactly X Y) gniProg gniProg (fun U V => ¬ coupleL L U V) := by
  apply Generic.not_derives_iff.mp
  exact fun proof => not_GNI ((gni_iff_derives (fun s : State => s "low")).mpr proof)

/-- Each Boolean is individually reachable by skip, but equal inputs cannot
witness the mismatched pair. The shared logical variable rules it out. -/
theorem skip_cannot_mix_inputs :
    ¬ Derives (Generic.exactly {p : Bool × Bool | p.1 = p.2} {p : Bool × Bool | p.1 = p.2})
      (withGhost Bool .skip) (withGhost Bool .skip)
      (fun X Y => ∀ u v, u ≠ v → ∃ x, (x, u) ∈ X ∧ (x, v) ∈ Y) := by
  intro proof
  have reach := (relational_incorrectness_iff_derives (R := Eq) (S := Ne)
    (c := .skip) (d := .skip)).mpr proof
  obtain ⟨x, _, rfl, hx, hy⟩ := reach false true Bool.false_ne_true
  exact Bool.false_ne_true ((show false = x from hx).trans (show true = x from hy).symm)

end RelOL.Expressivity.Examples

namespace RelOL.Prob.ExpressivityExamples

open scoped ENNReal
open Examples LoopExamples PRHLExamples Expressivity

/-- A program certificate follows from failure of derivability alone. -/
theorem coin_bug_exists :
    ∃ C : BugCert (semLift coin) (semLift biasedCoin) Eq, C.s₀ = C.s₀' :=
  (not_derives_couple_iff_bugCert (R := Eq) (S := Eq) (c := coin) (d := biasedCoin)
    (fun _ _ _ => ⟨fair_isProbability, biased_isProbability⟩)).mp fair_biased_not_derivable

/-- The fair and biased coins give the same support to every set predicate. -/
theorem no_support_test_for_probability_equality :
    ¬ ∃ H : Set Bool → Set Bool → Prop, ∀ μ ν : Weight Bool,
      Weight.IsProbability μ → Weight.IsProbability ν →
      (Coupled Eq μ ν ↔ H (Weight.support μ) (Weight.support ν)) :=
  equality_not_support_only fair_isProbability biased_isProbability same_support fair_ne_biased

/-- Even for probability outputs, reserving half the mass at false on both
sides cannot be expressed by one coupling postrelation. -/
theorem half_split_not_prhl :
    ¬ ∃ T : Bool → Bool → Prop, ∀ μ ν : Weight Bool,
      Weight.IsProbability μ → Weight.IsProbability ν →
      (commonMassAt false (1 / 2) μ ν ↔ Coupled T μ ν) := by
  apply split_not_single_coupling Bool.false_ne_true (q := 1 / 2) (by norm_num) (by norm_num)
  simpa only [Weight.IsProbability, fair, half, Weight.mass_add, Weight.mass_smul,
    Weight.mass_pure, mul_one] using fair_isProbability

/-- A diverging left run has no mass to put in a forward deficit.
The reverse certificate detects the unmatched terminating right run. -/
theorem spin_needs_reverse :
    let μ := sem spin ()
    let ν := sem (.skip : Cmd Unit) ()
    let S := supportRel (fun _ _ => True) μ ν
    ¬ Nonempty (MassDeficitCert S μ ν) ∧ Nonempty (MassDeficitCert (flip S) ν μ) := by
  intro μ ν S
  have noForward : ¬ Nonempty (MassDeficitCert S μ ν) := by
    rintro ⟨⟨A, B, _, gap⟩⟩
    rw [show μ = 0 from spin_result, Weight.eventMass_zero] at gap
    exact (not_lt_of_ge bot_le) gap
  have bad : ¬ Coupled (fun _ _ => True) μ ν :=
    fun h => spin_skip_true_refuted (fun () () _ => h)
  have either := (not_coupled_iff_deficit (Set.toFinite _) (Set.toFinite _)).mp bad
  exact ⟨noForward, either.resolve_left noForward⟩

/-- Equal infinite total masses can hide a missing unit on the left. The
finite-total hypothesis for the one-directional theorem is essential. -/
theorem infinite_mass_needs_reverse :
    let μ : Weight Bool := (⊤ : ℝ≥0∞) • Weight.pure false
    let ν := μ + Weight.pure true
    Weight.mass μ = Weight.mass ν ∧ Hall Eq μ ν ∧ ¬ Coupled Eq μ ν := by
  intro μ ν
  refine ⟨?_, ?_, ?_⟩
  · simp [ν, μ, Weight.mass_add, Weight.mass_smul]
  · intro A B cover
    have h := (Coupled.refl μ).eventMass_le A B cover
    rw [show ν = μ + Weight.pure true from rfl, Weight.eventMass_add]
    exact le_add_right h
  · intro h
    have eq := congrFun (coupled_eq_iff.mp h) true
    simp [ν, μ, Weight.pure_apply] at eq

/-- The allowed neighbors are all positive naturals, but the only right
outcome is zero. No finite event covers the unrestricted neighborhood. -/
theorem infinite_neighbors :
    let R := fun (_ : Unit) (j : ℕ) => j ≠ 0
    let μ : Weight Unit := Weight.pure ()
    let ν : Weight ℕ := Weight.pure 0
    ¬ Nonempty (MassDeficitCert R μ ν) ∧
      Nonempty (MassDeficitCert (supportRel R μ ν) μ ν) := by
  intro R μ ν
  constructor
  · rintro ⟨C⟩
    have empty : C.left = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have mem := C.cover i hi (C.right.sup id + 1) (Nat.succ_ne_zero _)
      exact Nat.not_succ_le_self _ (Finset.le_sup (f := id) mem)
    have gap := C.deficit
    rw [empty, Weight.eventMass_empty] at gap
    exact (not_lt_of_ge bot_le) gap
  · apply (not_coupled_iff_probability_deficit (Set.toFinite _) (by simp)
      (Weight.isProbability_pure ()) (Weight.isProbability_pure 0)).mp
    intro h
    obtain ⟨j, hj, hj0⟩ := h.support_couple.1 () (by simp)
    exact hj0 (Algebra.Weighted.eq_of_mem_support_pure hj)

end RelOL.Prob.ExpressivityExamples
