import RelationalOutcomeLogic.Prob.Conditioning
import RelationalOutcomeLogic.Prob.Reconstruction

/-!
# Adaptive rejection with a fixed accepted law

The control state may change on every rejection. Each trial must supply the
same relative weights on accepted outputs. A local lower bound on the scale
gives a common potential. Constant trials additionally give exact work.
-/

namespace RelOL.Prob.Retry

open scoped ENNReal
noncomputable section
universe u
variable {σ α : Type u}

/-- Pending control states are on the left, returned values on the right. -/
def pending : σ ⊕ α → Prop
  | .inl _ => True
  | .inr _ => False

/-- Run the actual unbounded loop, discarding the control tag on exit. -/
def run (K : σ ⊕ α → Weight (σ ⊕ α)) (i : σ) : Weight α :=
  Weight.bind (loopSem pending K (.inl i)) (Sum.elim (fun _ => 0) Weight.pure)

/-- Expected number of attempted trials, including the final one. -/
def work (K : σ ⊕ α → Weight (σ ⊕ α)) (i : σ) : ℝ≥0∞ :=
  costSem pending K (fun _ => 1) (fun _ => 0) (.inl i)

/-- Split one trial into unconditional retry and success weights. The scale
can depend on the current state, but must be common to all accepted values. -/
def Trial (w : Weight α) (K : σ ⊕ α → Weight (σ ⊕ α)) (i : σ) : Prop :=
  ∃ (r : Weight σ) (c : ℝ≥0∞), 1 ≤ c ∧
    K (.inl i) = pushforward Sum.inl r + pushforward Sum.inr (c • w)

/-- A loop is equivalent to one normalized sample. The reciprocal mass of
the accepted subweight bounds work, even when rejection changes the next pool. -/
theorem adaptive {w : Weight α} {K : σ ⊕ α → Weight (σ ⊕ α)}
    (pos : 0 < Weight.mass w) (fin : Weight.mass w ≠ ∞)
    (prob : ∀ s, Weight.IsProbability (K s)) (step : ∀ i, Trial w K i) (i : σ) :
    run K i = normalize w ∧ Weight.IsProbability (loopSem pending K (.inl i)) ∧
      work K i ≤ (Weight.mass w)⁻¹ := by
  let V : σ ⊕ α → ℝ≥0∞ := Sum.elim (fun _ => (Weight.mass w)⁻¹) (fun _ => 0)
  let C : σ ⊕ α → Weight α := Sum.elim (fun _ => normalize w) Weight.pure
  have balance (j : σ) (r : Weight σ) (c : ℝ≥0∞)
      (eq : K (.inl j) = pushforward Sum.inl r + pushforward Sum.inr (c • w)) :
      Weight.mass r + c * Weight.mass w = 1 := by
    simpa only [Weight.IsProbability, eq, Weight.mass_add, mass_pushforward,
      Weight.mass_smul] using prob (.inl j)
  have bound : ∀ s, pending s → 1 + Weight.expectation (K s) V ≤ V s := by
    rintro (j|x) h
    · obtain ⟨r, c, gain, eq⟩ := step j
      simp only [eq, Weight.expectation_add, Weight.expectation_pushforward, V,
        Sum.elim_inl, Sum.elim_inr, Weight.expectation_const, mul_zero, add_zero]
      calc
        _ ≤ c + Weight.mass r * (Weight.mass w)⁻¹ := add_le_add gain le_rfl
        _ = (Weight.mass r + c * Weight.mass w) * (Weight.mass w)⁻¹ := by
          rw [add_mul, ENNReal.mul_inv_cancel_right pos.ne' fin, add_comm]
        _ = _ := by rw [balance j r c eq, one_mul]
    · exact h.elim
  have term (s) : Weight.IsProbability (loopSem pending K s) := by
    apply loopSem_probability_of_potential pending K prob V bound
    cases s <;> simp [V, pos.ne']
  have harm : ∀ s, True → pending s → Weight.bind (K s) C = C s := by
    rintro (j|x) _ h
    · obtain ⟨r, c, _, eq⟩ := step j
      simp only [eq, Weight.add_bind, bind_pushforward, C, Sum.elim_inl, Sum.elim_inr,
        Weight.bind_const, Weight.bind_pure]
      calc
        _ = (Weight.mass r + c * Weight.mass w) • normalize w := by
          rw [add_smul, mul_smul, mass_smul_normalize fin]
        _ = _ := by rw [balance j r c eq, one_smul]
    · exact h.elim
  have obs : ∀ s, True → Weight.IsProbability (C s) := by
    rintro (j|x) _
    · exact normalize_probability pos fin
    · exact Weight.isProbability_pure _
  refine ⟨?_, term _, costSem_le_of_potential pending K _ _ V bound
    (fun _ _ => zero_le) (.inl i)⟩
  refine Eq.trans ?_ (bind_silent_loopSem_eq C (fun _ => True) pending K
    (by intros; trivial) harm obs (fun s _ => term s) (.inl i) trivial)
  apply Weight.bind_congr_on_support
  rintro (j|x) hs
  · exact (hs (loopSem_apply_eq_zero_of_guard pending K _ (t := .inl j) trivial)).elim
  · rfl

variable {β : Type}

/-- A fixed refill policy starts another independent trial on omitted mass. -/
def refill (w : Weight β) : Unit ⊕ β → Weight (Unit ⊕ β)
  | .inl _ => (1 - Weight.mass w) • Weight.pure (Sum.inl () : Unit ⊕ β) + pushforward Sum.inr w
  | .inr x => Weight.pure (.inr x)

/-- Repeated sampling from a positive subprobability returns its normalized
law and spends exactly the reciprocal acceptance probability in expectation. -/
theorem refill_exact {w : Weight β} (pos : 0 < Weight.mass w) (sub : Weight.IsSubprob w) :
    run (refill w) () = normalize w ∧ Weight.IsProbability (run (refill w) ()) ∧
      work (refill w) () = (Weight.mass w)⁻¹ := by
  have fin := ne_top_of_le_ne_top ENNReal.one_ne_top sub
  have prob : ∀ s, Weight.IsProbability (refill w s) := by
    rintro (_|x)
    · simpa only [Weight.IsProbability, refill, Weight.mass_add, Weight.mass_smul,
        Weight.mass_pure, mul_one, mass_pushforward] using tsub_add_cancel_of_le sub
    · exact Weight.isProbability_pure _
  have trial : ∀ i, Trial w (refill w) i := by
    intro i
    refine ⟨(1 - Weight.mass w) • Weight.pure (), 1, le_rfl, ?_⟩
    rw [pushforward_smul, pushforward_pure, one_smul, refill]
  obtain ⟨law, _, bound⟩ := adaptive pos fin prob trial ()
  refine ⟨law, by rw [law]; exact normalize_probability pos fin, ?_⟩
  let t := work (refill w) ()
  have tf : t ≠ ∞ := ne_top_of_le_ne_top (ENNReal.inv_ne_top.mpr pos.ne') bound
  have eq : t = 1 + (1 - Weight.mass w) * t := by
    change costSem pending (refill w) (fun _ => 1) (fun _ => 0) (.inl ()) = _
    rw [costSem_pos (show pending (Sum.inl () : Unit ⊕ β) from trivial)]
    have stop (x : β) :
        costSem pending (refill w) (fun _ => 1) (fun _ => 0) (.inr x) = 0 :=
      costSem_neg (show ¬ pending (Sum.inr x : Unit ⊕ β) from id) _ _ _
    simp only [refill, Weight.expectation_add, Weight.expectation_smul,
      Weight.expectation_pure, Weight.expectation_pushforward, stop,
      Weight.expectation_const_zero, add_zero]
    rfl
  have paid : Weight.mass w * t = 1 := by
    have small : (1 - Weight.mass w) * t ≠ ∞ :=
      ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self) tf
    apply (ENNReal.add_left_inj small).mp
    rw [← add_mul, add_tsub_cancel_of_le sub, one_mul]
    exact eq
  change t = _
  calc
    t = (Weight.mass w)⁻¹ * (Weight.mass w * t) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel pos.ne' fin, one_mul]
    _ = _ := by rw [paid, mul_one]

/-- Missing mass at finite fuel, derived from the same loop as the unbounded law. -/
theorem refill_exhaustion {w : Weight β} (sub : Weight.IsSubprob w) (n : ℕ) :
    1 - Weight.mass (loopIter pending (refill w) (n + 1) (.inl ())) = (1 - Weight.mass w) ^ n := by
  let q := 1 - Weight.mass w
  let L := loopIter pending (refill w)
  have total : Weight.mass (L (n + 1) (.inl ())) + q ^ n = 1 := by
    induction n with
    | zero =>
      have zero : L 0 = fun _ => 0 := funext fun _ => loopIter_zero _ _ _
      rw [show L 1 (.inl ()) = Weight.bind (refill w (.inl ())) (L 0) from
          loopIter_succ_pos (show pending (Sum.inl () : Unit ⊕ β) from trivial) _ _,
        zero, Weight.bind_zero, Weight.mass_zero, pow_zero, zero_add]
    | succ n ih =>
      have stop : (fun x : β => L (n + 1) (.inr x)) =
          (fun x => Weight.pure (.inr x)) :=
        funext fun x => loopIter_succ_neg
          (show ¬ pending (Sum.inr x : Unit ⊕ β) from id) (refill w) n
      rw [show L (n + 1 + 1) (.inl ()) =
          Weight.bind (refill w (.inl ())) (L (n + 1)) from
          loopIter_succ_pos (show pending (Sum.inl () : Unit ⊕ β) from trivial) _ _,
        refill, Weight.add_bind, Weight.smul_bind, Weight.pure_bind,
        bind_pushforward, stop, Weight.mass_add, Weight.mass_smul, Weight.mass_bind_of_isProbability
          _ _ (fun a _ => Weight.isProbability_pure _), pow_succ', add_right_comm]
      change q * _ + q * _ + Weight.mass w = _
      rw [← mul_add, ih, mul_one]
      exact tsub_add_cancel_of_le sub
  exact ENNReal.sub_eq_of_eq_add
    (ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans_eq total))
    (by rw [add_comm]; exact total.symm)

end
end RelOL.Prob.Retry
