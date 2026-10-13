import RelationalOutcomeLogic.Prob.Semantics.Loop

/-!
# Accumulating the terminating outcomes of a loop

A loop iteration splits the current active weight into the next active weight
and a newly terminated weight. Finite approximants collect exactly the finite
sum of terminated pieces. Their increasing limit is therefore the countable sum
of those pieces, even when individual exit weights are not monotone.

The result does not assume normalization or almost-sure termination: mass that
continues forever contributes no terminating outcome.
-/

namespace RelOL.Prob

variable {α : Type*}

noncomputable section

private theorem bind_loopIter_eq_sum_exits_shift (g : α → Prop)
    (k : α → Weight α) (m e : ℕ → Weight α)
    (hactive : ∀ n a, a ∈ Weight.support (m n) → g a)
    (hexit : ∀ n a, a ∈ Weight.support (e n) → ¬g a)
    (hstep : ∀ n, Weight.bind (m n) k = m (n + 1) + e (n + 1))
    (t n : ℕ) :
    Weight.bind (m n + e n) (loopIter g k t) =
      ∑ i ∈ Finset.range t, e (n + i) := by
  induction t generalizing n with
  | zero => simp only [loopIter, Weight.bind_zero, Finset.range_zero, Finset.sum_empty]
  | succ t ih =>
    have hm : Weight.bind (m n) (loopIter g k (t + 1)) =
        Weight.bind (m (n + 1) + e (n + 1)) (loopIter g k t) := by
      rw [← hstep n, Weight.bind_assoc]
      exact Weight.bind_congr_on_support _ fun a ha =>
        loopIter_succ_pos (hactive n a ha) k t
    have he : Weight.bind (e n) (loopIter g k (t + 1)) = e n := by
      calc
        _ = Weight.bind (e n) Weight.pure :=
          Weight.bind_congr_on_support _ fun a ha =>
            loopIter_succ_neg (hexit n a ha) k t
        _ = e n := Weight.bind_pure _
    rw [Weight.add_bind, hm, he, ih]
    simpa only [Nat.add_assoc, Nat.add_comm 1, Nat.add_zero] using
      (Finset.sum_range_succ' (fun i => e (n + i)) t).symm

/-- The first `t` finite-loop stages collect exactly the first `t` exit pieces.
In particular, stage zero is empty and stage one contains the initial exits.
-/
theorem bind_loopIter_eq_sum_exits (g : α → Prop) (k : α → Weight α)
    (m e : ℕ → Weight α)
    (hactive : ∀ n a, a ∈ Weight.support (m n) → g a)
    (hexit : ∀ n a, a ∈ Weight.support (e n) → ¬g a)
    (hstep : ∀ n, Weight.bind (m n) k = m (n + 1) + e (n + 1))
    (t : ℕ) :
    Weight.bind (m 0 + e 0) (loopIter g k t) = ∑ i ∈ Finset.range t, e i := by
  simpa only [Nat.zero_add] using
    bind_loopIter_eq_sum_exits_shift g k m e hactive hexit hstep t 0

/-- The full terminating semantics is the countable sum of all newly exited
weights. Only cumulative finite sums, rather than the exit pieces themselves,
are passed to an increasing limit.
-/
theorem bind_loopSem_eq_tsum_exits (g : α → Prop) (k : α → Weight α)
    (m e : ℕ → Weight α)
    (hactive : ∀ n a, a ∈ Weight.support (m n) → g a)
    (hexit : ∀ n a, a ∈ Weight.support (e n) → ¬g a)
    (hstep : ∀ n, Weight.bind (m n) k = m (n + 1) + e (n + 1)) :
    Weight.bind (m 0 + e 0) (loopSem g k) = fun a => ∑' n, e n a := by
  rw [loopSem_eq_iSup, Weight.bind_iSup_right _ _ (loopIter_monotone g k)]
  simp_rw [bind_loopIter_eq_sum_exits g k m e hactive hexit hstep]
  funext a
  simp only [iSup_apply, Finset.sum_apply]
  exact ENNReal.tsum_eq_iSup_nat.symm

end

end RelOL.Prob
