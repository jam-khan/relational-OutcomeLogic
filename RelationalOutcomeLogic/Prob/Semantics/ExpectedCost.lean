import RelationalOutcomeLogic.Algebra.ENNReal.Expectation
import RelationalOutcomeLogic.Prob.Semantics.Loop

/-!
# Expected cost of stopped loop executions

Each finite approximation charges a nonnegative cost when the guard holds, even
when the execution has not terminated by the end of the approximation. Exiting
the loop additionally charges a terminal continuation. Taking the supremum of
these approximations therefore retains costs spent on diverging executions.

The transition is an abstract weighted kernel. No normalization is needed for
the algebraic laws or the potential bound. Interpreting the result as expected
runtime requires costs and transitions that faithfully model the operations.
-/

namespace RelOL.Prob

open scoped ENNReal

variable {α : Type*}

noncomputable section

attribute [local instance] Classical.propDecidable

/-- Cost incurred during a finite stopped execution, plus a continuation on exit.
Zero fuel observes neither an iteration nor an exit. -/
def costIter (g : α → Prop) (k : α → Weight α)
    (cost post : α → ℝ≥0∞) : ℕ → α → ℝ≥0∞
  | 0, _ => 0
  | n + 1, s =>
      if g s then cost s + Weight.expectation (k s) (costIter g k cost post n)
      else post s

@[simp] theorem costIter_zero (g : α → Prop) (k : α → Weight α)
    (cost post : α → ℝ≥0∞) (s : α) : costIter g k cost post 0 s = 0 := rfl

@[simp] theorem costIter_succ_pos {g : α → Prop} {s : α} (hg : g s)
    (k : α → Weight α) (cost post : α → ℝ≥0∞) (n : ℕ) :
    costIter g k cost post (n + 1) s =
      cost s + Weight.expectation (k s) (costIter g k cost post n) := by
  simp only [costIter, if_pos hg]

@[simp] theorem costIter_succ_neg {g : α → Prop} {s : α} (hg : ¬g s)
    (k : α → Weight α) (cost post : α → ℝ≥0∞) (n : ℕ) :
    costIter g k cost post (n + 1) s = post s := by
  simp only [costIter, if_neg hg]

theorem costIter_mono_succ (g : α → Prop) (k : α → Weight α)
    (cost post : α → ℝ≥0∞) (n : ℕ) :
    costIter g k cost post n ≤ costIter g k cost post (n + 1) := by
  induction n with
  | zero => exact bot_le
  | succ n ih =>
    intro s
    by_cases hg : g s
    · rw [costIter_succ_pos hg, costIter_succ_pos hg]
      exact add_le_add le_rfl (Weight.expectation_mono_on_support _ (fun t _ => ih t))
    · rw [costIter_succ_neg hg, costIter_succ_neg hg]

theorem costIter_monotone (g : α → Prop) (k : α → Weight α)
    (cost post : α → ℝ≥0∞) : Monotone (costIter g k cost post) :=
  monotone_nat_of_le_succ (costIter_mono_succ g k cost post)

/-- Expected accumulated cost, including prefixes that never terminate, and a
terminal continuation paid only on exiting executions. -/
def costSem (g : α → Prop) (k : α → Weight α) (cost post : α → ℝ≥0∞)
    (s : α) : ℝ≥0∞ := ⨆ n, costIter g k cost post n s

theorem costIter_le_costSem (g : α → Prop) (k : α → Weight α)
    (cost post : α → ℝ≥0∞) (n : ℕ) (s : α) :
    costIter g k cost post n s ≤ costSem g k cost post s :=
  le_iSup (fun m => costIter g k cost post m s) n

private theorem expectation_iSup_cost (μ : Weight α) (f : ℕ → α → ℝ≥0∞)
    (hf : Monotone f) :
    Weight.expectation μ (fun s => ⨆ n, f n s) =
      ⨆ n, Weight.expectation μ (f n) := by
  simp only [Weight.expectation, ENNReal.mul_iSup]
  exact Weight.tsum_iSup_of_monotone _
    (fun i j hij s => mul_le_mul_right (hf hij s) _)

theorem costSem_unfold (g : α → Prop) (k : α → Weight α)
    (cost post : α → ℝ≥0∞) (s : α) :
    costSem g k cost post s =
      if g s then cost s + Weight.expectation (k s) (costSem g k cost post)
      else post s := by
  have hshift : costSem g k cost post s = ⨆ n, costIter g k cost post (n + 1) s := by
    apply le_antisymm
    · exact iSup_le fun n => le_iSup_of_le n (costIter_mono_succ g k cost post n s)
    · exact iSup_le fun n => costIter_le_costSem g k cost post (n + 1) s
  rw [hshift]
  by_cases hg : g s
  · simp only [costIter_succ_pos hg, if_pos hg]
    rw [← ENNReal.add_iSup]
    congr 1
    exact (expectation_iSup_cost _ _ (costIter_monotone g k cost post)).symm
  · simp only [costIter_succ_neg hg, if_neg hg, iSup_const]

@[simp] theorem costSem_pos {g : α → Prop} {s : α} (hg : g s)
    (k : α → Weight α) (cost post : α → ℝ≥0∞) :
    costSem g k cost post s =
      cost s + Weight.expectation (k s) (costSem g k cost post) := by
  rw [costSem_unfold, if_pos hg]

@[simp] theorem costSem_neg {g : α → Prop} {s : α} (hg : ¬g s)
    (k : α → Weight α) (cost post : α → ℝ≥0∞) :
    costSem g k cost post s = post s := by
  rw [costSem_unfold, if_neg hg]

/-- A one-step potential budget bounds every finite stopped execution. -/
theorem costIter_le_of_potential (g : α → Prop) (k : α → Weight α)
    (cost post V : α → ℝ≥0∞)
    (hstep : ∀ s, g s → cost s + Weight.expectation (k s) V ≤ V s)
    (hexit : ∀ s, ¬g s → post s ≤ V s) (n : ℕ) (s : α) :
    costIter g k cost post n s ≤ V s := by
  induction n generalizing s with
  | zero => exact bot_le
  | succ n ih =>
    by_cases hg : g s
    · rw [costIter_succ_pos hg]
      exact (add_le_add le_rfl
        (Weight.expectation_mono_on_support _ (fun t _ => ih t))).trans (hstep s hg)
    · rw [costIter_succ_neg hg]
      exact hexit s hg

/-- Local expected-cost preservation and an exit budget bound the entire loop,
including work spent on executions that do not terminate. -/
theorem costSem_le_of_potential (g : α → Prop) (k : α → Weight α)
    (cost post V : α → ℝ≥0∞)
    (hstep : ∀ s, g s → cost s + Weight.expectation (k s) V ≤ V s)
    (hexit : ∀ s, ¬g s → post s ≤ V s) (s : α) :
    costSem g k cost post s ≤ V s :=
  iSup_le (fun n => costIter_le_of_potential g k cost post V hstep hexit n s)

/-- Increasing either the iteration cost or the terminal continuation increases
each finite stopped cost. -/
theorem costIter_mono (g : α → Prop) (k : α → Weight α)
    {cost cost' post post' : α → ℝ≥0∞} (hc : cost ≤ cost') (hp : post ≤ post')
    (n : ℕ) : costIter g k cost post n ≤ costIter g k cost' post' n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    intro s
    by_cases hg : g s
    · rw [costIter_succ_pos hg, costIter_succ_pos hg]
      exact add_le_add (hc s) (Weight.expectation_mono_on_support _ (fun t _ => ih t))
    · rw [costIter_succ_neg hg, costIter_succ_neg hg]
      exact hp s

theorem costSem_mono (g : α → Prop) (k : α → Weight α)
    {cost cost' post post' : α → ℝ≥0∞} (hc : cost ≤ cost') (hp : post ≤ post') :
    costSem g k cost post ≤ costSem g k cost' post' := by
  intro s
  exact iSup_mono (fun n => costIter_mono g k hc hp n s)

/-- At finite fuel, accumulated work and the terminating continuation decompose
without discarding work on still-running executions. -/
theorem costIter_eq_running_add_terminal (g : α → Prop) (k : α → Weight α)
    (cost post : α → ℝ≥0∞) (n : ℕ) (s : α) :
    costIter g k cost post n s = costIter g k cost (fun _ => 0) n s +
      Weight.expectation (loopIter g k n s) post := by
  induction n generalizing s with
  | zero => simp only [costIter_zero, loopIter_zero, Weight.expectation_zero, add_zero]
  | succ n ih =>
    by_cases hg : g s
    · rw [costIter_succ_pos hg, costIter_succ_pos hg, loopIter_succ_pos hg,
        Weight.expectation_bind]
      rw [show costIter g k cost post n = fun t =>
        costIter g k cost (fun _ => 0) n t + Weight.expectation (loopIter g k n t) post
        from funext ih]
      rw [Weight.expectation_add_cost, add_assoc]
    · rw [costIter_succ_neg hg, costIter_succ_neg hg, loopIter_succ_neg hg,
        Weight.expectation_pure, zero_add]

/-- The terminal continuation is evaluated against the usual loop outcome law;
the separate running-cost term also retains costs of diverging executions. -/
theorem costSem_eq_running_add_terminal (g : α → Prop) (k : α → Weight α)
    (cost post : α → ℝ≥0∞) (s : α) :
    costSem g k cost post s = costSem g k cost (fun _ => 0) s +
      Weight.expectation (loopSem g k s) post := by
  rw [costSem, loopSem, Weight.expectation_iSup _
    (fun _ _ hij => loopIter_monotone g k hij s)]
  conv_lhs => arg 1; ext n; rw [costIter_eq_running_add_terminal]
  exact (ENNReal.iSup_add_iSup_of_monotone
    (fun _ _ hij => costIter_monotone g k cost (fun _ => 0) hij s)
    (fun _ _ hij => Weight.expectation_mono_weight (loopIter_monotone g k hij s) post)).symm

@[simp] theorem costIter_zero_zero (g : α → Prop) (k : α → Weight α) (n : ℕ) :
    costIter g k (fun _ => 0) (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext s
    by_cases hg : g s
    · rw [costIter_succ_pos hg, ih]
      simp only [Weight.expectation, Pi.zero_apply, mul_zero, tsum_zero, add_zero]
    · rw [costIter_succ_neg hg]
      rfl

@[simp] theorem costSem_zero_zero (g : α → Prop) (k : α → Weight α) :
    costSem g k (fun _ => 0) (fun _ => 0) = 0 := by
  funext s
  simp only [costSem, costIter_zero_zero, Pi.zero_apply, iSup_const]

/-- With no iteration cost the transformer is ordinary weakest expectation. -/
theorem costSem_zero_cost (g : α → Prop) (k : α → Weight α)
    (post : α → ℝ≥0∞) (s : α) :
    costSem g k (fun _ => 0) post s = Weight.expectation (loopSem g k s) post := by
  rw [costSem_eq_running_add_terminal, costSem_zero_zero, Pi.zero_apply, zero_add]

/-- A deterministic nonterminating unit-cost loop spends exactly its finite fuel. -/
@[simp] theorem costIter_true_pure_one (post : α → ℝ≥0∞) (n : ℕ) (s : α) :
    costIter (fun _ => True) Weight.pure (fun _ => 1) post n s = n := by
  induction n with
  | zero => simp only [costIter_zero, Nat.cast_zero]
  | succ n ih =>
    rw [costIter_succ_pos trivial, Weight.expectation_pure, ih, Nat.cast_add, Nat.cast_one]
    exact add_comm _ _

/-- The infinite unit-cost self-loop has infinite accumulated cost, even though
its terminating outcome distribution is zero. -/
@[simp] theorem costSem_true_pure_one (post : α → ℝ≥0∞) (s : α) :
    costSem (fun _ => True) Weight.pure (fun _ => 1) post s = ∞ := by
  simp only [costSem, costIter_true_pure_one, ENNReal.iSup_natCast]

end

end RelOL.Prob
