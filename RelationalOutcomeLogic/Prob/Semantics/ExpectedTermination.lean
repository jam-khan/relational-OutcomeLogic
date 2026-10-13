import RelationalOutcomeLogic.Prob.Semantics.ExpectedCost

/-!
# Almost-sure termination from finite expected execution cost

Unit cost is charged at every continuing iteration, including prefixes which
have not terminated. With normalized body transitions, finite expected unit
cost therefore implies that the terminating-outcome semantics has mass one.

The normalization premise is essential: a body which loses mass could stop
charging cost by discarding executions, without reaching an exit state.
-/

namespace RelOL.Prob

open scoped ENNReal

variable {α : Type*}

noncomputable section

attribute [local instance] Classical.propDecidable

private theorem expectation_const_mul_cost (μ : Weight α) (c : ℝ≥0∞)
    (f : α → ℝ≥0∞) :
    Weight.expectation μ (fun s => c * f s) = c * Weight.expectation μ f := by
  simp only [Weight.expectation, ← ENNReal.tsum_mul_left]
  congr 1
  funext s
  ac_rfl

/-- A finite horizon is covered either by charged iterations or by its exited
mass. This estimate counts continuing prefixes; it does not inspect final-state
cost counters. -/
theorem loopIter_unitCost_bound (g : α → Prop) (k : α → Weight α)
    (hk : ∀ s, Weight.IsProbability (k s)) (n : ℕ) (s : α) :
    (n : ℝ≥0∞) ≤ costIter g k (fun _ => 1) (fun _ => 0) n s +
      (n : ℝ≥0∞) * Weight.mass (loopIter g k n s) := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    by_cases hg : g s
    · calc
        ((n + 1 : ℕ) : ℝ≥0∞) =
            1 + Weight.expectation (k s) (fun _ => (n : ℝ≥0∞)) := by
          rw [Weight.expectation_const, hk s, one_mul]
          simp [Nat.cast_add, add_comm]
        _ ≤ 1 + Weight.expectation (k s) (fun t =>
            costIter g k (fun _ => 1) (fun _ => 0) n t +
              (n : ℝ≥0∞) * Weight.mass (loopIter g k n t)) := by
          exact add_le_add le_rfl
            (Weight.expectation_mono_on_support (k s) (fun t _ => ih t))
        _ = costIter g k (fun _ => 1) (fun _ => 0) (n + 1) s +
            (n : ℝ≥0∞) * Weight.mass (loopIter g k (n + 1) s) := by
          rw [costIter_succ_pos hg, loopIter_succ_pos hg,
            Weight.expectation_add_cost, expectation_const_mul_cost, Weight.mass_bind]
          simp only [Weight.expectation, add_assoc]
        _ ≤ costIter g k (fun _ => 1) (fun _ => 0) (n + 1) s +
            ((n + 1 : ℕ) : ℝ≥0∞) * Weight.mass (loopIter g k (n + 1) s) := by
          exact add_le_add le_rfl
            (mul_le_mul_left (Nat.cast_le.mpr (Nat.le_succ n)) _)
    · simp [costIter_succ_neg hg, loopIter_succ_neg hg]

/-- A positive nontermination deficit would force arbitrarily large expected
unit cost, contradicting finiteness. -/
theorem loopSem_probability_of_costSem_ne_top (g : α → Prop) (k : α → Weight α)
    (hk : ∀ s, Weight.IsProbability (k s)) (s : α)
    (hfinite : costSem g k (fun _ => 1) (fun _ => 0) s ≠ ⊤) :
    Weight.IsProbability (loopSem g k s) := by
  have hsub : Weight.mass (loopSem g k s) ≤ 1 :=
    loopSem_isSubprob g k (fun t => (hk t).isSubprob) s
  apply le_antisymm hsub
  apply le_of_not_gt
  intro hlt
  have hdeficit : 1 - Weight.mass (loopSem g k s) ≠ 0 :=
    (tsub_pos_iff_lt.mpr hlt).ne'
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hdeficit hfinite
  have hbudget : (n : ℝ≥0∞) ≤ costSem g k (fun _ => 1) (fun _ => 0) s +
      (n : ℝ≥0∞) * Weight.mass (loopSem g k s) :=
    (loopIter_unitCost_bound g k hk n s).trans
      (add_le_add (costIter_le_costSem g k (fun _ => 1) (fun _ => 0) n s)
        (mul_le_mul_right (Weight.mass_mono (loopIter_le_loopSem g k n s)) _))
  have hbound : (n : ℝ≥0∞) * (1 - Weight.mass (loopSem g k s)) ≤
      costSem g k (fun _ => 1) (fun _ => 0) s := by
    rw [ENNReal.mul_sub (fun _ _ => ENNReal.natCast_ne_top n), mul_one]
    exact tsub_le_iff_right.mpr hbudget
  exact (not_lt_of_ge hbound) hn

/-- A finite potential paying one unit at each continuing step proves
almost-sure termination, without a strictly descending natural-number rank. -/
theorem loopSem_probability_of_potential (g : α → Prop) (k : α → Weight α)
    (hk : ∀ s, Weight.IsProbability (k s)) (V : α → ℝ≥0∞)
    (hstep : ∀ s, g s → 1 + Weight.expectation (k s) V ≤ V s)
    (s : α) (hfinite : V s ≠ ⊤) : Weight.IsProbability (loopSem g k s) := by
  apply loopSem_probability_of_costSem_ne_top g k hk s
  exact ne_top_of_le_ne_top hfinite
    (costSem_le_of_potential g k (fun _ => 1) (fun _ => 0) V
      hstep (fun _ _ => zero_le) s)

end

end RelOL.Prob
