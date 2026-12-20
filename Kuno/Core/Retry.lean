import Kuno.Core.Probability

/-! # Cost and termination of retry loops -/

/-!
## Expected work

Expected work of a loop, including the cost of unfinished runs. Finite
expected unit cost gives a termination criterion.
-/

section
universe u

namespace RelOL.Prob

open scoped ENNReal

variable {α σ : Type u}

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

@[simp] theorem costIter_succ_pos {g : α → Prop} {s : α} (hg : g s)
    (k : α → Weight α) (cost post : α → ℝ≥0∞) (n : ℕ) :
    costIter g k cost post (n + 1) s =
      cost s + Weight.expectation (k s) (costIter g k cost post n) := by
  simp only [costIter, ite_eq_left hg]

@[simp] theorem costIter_succ_neg {g : α → Prop} {s : α} (hg : ¬g s)
    (k : α → Weight α) (cost post : α → ℝ≥0∞) (n : ℕ) :
    costIter g k cost post (n + 1) s = post s := by
  simp only [costIter, ite_eq_right hg]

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
  · simp only [costIter_succ_pos hg, ite_eq_left hg]
    rw [← ENNReal.add_iSup]
    congr 1
    exact (expectation_iSup_cost _ _ (costIter_monotone g k cost post)).symm
  · simp only [costIter_succ_neg hg, ite_eq_right hg, iSup_const]

@[simp] theorem costSem_pos {g : α → Prop} {s : α} (hg : g s)
    (k : α → Weight α) (cost post : α → ℝ≥0∞) :
    costSem g k cost post s =
      cost s + Weight.expectation (k s) (costSem g k cost post) := by
  rw [costSem_unfold, ite_eq_left hg]

@[simp] theorem costSem_neg {g : α → Prop} {s : α} (hg : ¬g s)
    (k : α → Weight α) (cost post : α → ℝ≥0∞) :
    costSem g k cost post s = post s := by
  rw [costSem_unfold, ite_eq_right hg]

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

/-- Scaling a nonnegative charge scales its expectation, including infinite charges. -/
theorem expectation_const_mul_cost (μ : Weight α) (c : ℝ≥0∞)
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
          simp only [Weight.expectation, Algebra.ennreal_sum_eq_tsum, add_assoc]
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

/-- An abstract computation with its terminating outcomes and expected work.
The cost includes work on executions that fail to return. -/
structure CostedKernel (α β : Type u) where
  run : α → Weight β
  cost : α → ℝ≥0∞

variable {β γ : Type u}

/-- Invoke the second computation only on outputs of the first. -/
def CostedKernel.seq (F : CostedKernel α β) (G : CostedKernel β γ) : CostedKernel α γ :=
  ⟨fun a => Weight.bind (F.run a) G.run,
    fun a => F.cost a + Weight.expectation (F.run a) G.cost⟩

end

end RelOL.Prob
end

/-! ## Silent steps -/

section
universe u

namespace RelOL.Prob

open scoped ENNReal

variable {σ α β : Type u}

noncomputable section

/-- A superharmonic weighted observation bounds the observation at every exit.
No normalization or termination premise is needed for this inequality. -/
theorem bind_loopSem_le_of_invariant (C : σ → Weight α) (P : σ → Prop)
    (g : σ → Prop) (k : σ → Weight σ)
    (hinv : ∀ s, P s → g s → ∀ t ∈ Weight.support (k s), P t)
    (hstep : ∀ s, P s → g s → Weight.bind (k s) C ≤ C s)
    (s : σ) (hs : P s) : Weight.bind (loopSem g k s) C ≤ C s := by
  have hfinite : ∀ n s, P s → Weight.bind (loopIter g k n s) C ≤ C s := by
    intro n
    induction n with
    | zero => intro s _; simp only [loopIter_zero, Weight.zero_bind]; exact bot_le
    | succ n ih =>
      intro s hs
      by_cases hg : g s
      · rw [loopIter_succ_pos hg, Weight.bind_assoc]
        exact (Weight.bind_le_bind_on_support (k s)
          (fun t ht => ih t (hinv s hs hg t ht))).trans (hstep s hs hg)
      · rw [loopIter_succ_neg hg, Weight.pure_bind]
  rw [loopSem, Weight.bind_iSup_left _ (fun _ _ hij => loopIter_monotone g k hij s)]
  exact iSup_le (fun n => hfinite n s hs)

private theorem probability_eq_of_le {μ ν : Weight α}
    (hμ : Weight.IsProbability μ) (hν : Weight.IsProbability ν) (hle : μ ≤ ν) : μ = ν := by
  apply le_antisymm hle
  intro a
  apply le_of_not_gt
  intro hlt
  have hfinite : (∑' a, μ a) ≠ ∞ := by
    change Weight.mass μ ≠ ∞
    rw [hμ]
    exact ENNReal.one_ne_top
  have hstrict := ENNReal.tsum_lt_tsum hfinite hle hlt
  change Weight.mass μ < Weight.mass ν at hstrict
  rw [hμ, hν] at hstrict
  exact (lt_irrefl _) hstrict

/-- A normalized harmonic observer is preserved by an almost-surely terminating
phase. Normalization supplies the finite-mass argument needed for equality. -/
theorem bind_silent_loopSem_eq (C : σ → Weight α) (P : σ → Prop)
    (τ : σ → Prop) (K : σ → Weight σ)
    (hinv : ∀ s, P s → τ s → ∀ t ∈ Weight.support (K s), P t)
    (hstep : ∀ s, P s → τ s → Weight.bind (K s) C = C s)
    (hCprob : ∀ s, P s → Weight.IsProbability (C s))
    (hphase : ∀ s, P s → Weight.IsProbability (loopSem τ K s))
    (s : σ) (hs : P s) : Weight.bind (loopSem τ K s) C = C s := by
  apply probability_eq_of_le
  · change Weight.mass (Weight.bind (loopSem τ K s) C) = 1
    rw [Weight.mass_bind_of_isProbability]
    · exact hphase s hs
    · intro t ht
      exact hCprob t (loopSem_support_invariant τ K P hinv s hs t ht).1
  · exact hCprob s hs
  · exact bind_loopSem_le_of_invariant C P τ K hinv
      (fun t ht hτ => (hstep t ht hτ).le) s hs

end

end RelOL.Prob
end

/-! ## Refill and exhaustion -/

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
