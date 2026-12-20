import RelationalOutcomeLogic.Prob.Language

/-!
# Expected cost and termination

Loop costs are least fixed points. Potentials bound these costs and can prove
almost-sure termination. For exact costs, `expectation_loopSem_add_potential`
shows when a counter plus its remaining budget preserves its expected value.
`CostQuad` composes cost guarantees with relational specifications.
-/

universe u

/-!
## Expected cost and almost-sure termination

`costIter` charges `cost` at each running step of a finite stopped run and
`post` on exit; `costSem` is the limit, so work on diverging runs is kept. A
potential that pays the step cost bounds `costSem`. With normalized steps,
finite expected unit cost, a finite potential, or a decreasing rank gives
termination with mass one. Normalization is needed: a lossy step could stop
paying by dropping runs.
-/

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

@[simp] theorem costIter_zero (g : α → Prop) (k : α → Weight α)
    (cost post : α → ℝ≥0∞) (s : α) : costIter g k cost post 0 s = 0 := rfl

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

/-- A nondecreasing counter and a nonincreasing remaining budget preserve their
expected sum through an almost-surely terminating loop if each step does.
Only the initial budget needs to be finite. The counter can grow without bound. -/
theorem expectation_loopSem_add_potential (g : α → Prop) (k : α → Weight α)
    (count V : α → ℝ≥0∞)
    (hterm : ∀ s, Weight.IsProbability (loopSem g k s))
    (hmono : ∀ s, g s → ∀ t ∈ Weight.support (k s), count s ≤ count t ∧ V t ≤ V s)
    (hstep : ∀ s, g s → Weight.expectation (k s) (fun t => count t + V t) = count s + V s)
    (s : α) (hfinite : V s ≠ ∞) :
    Weight.expectation (loopSem g k s) (fun t => count t + V t) = count s + V s := by
  let total := fun t => count t + V t
  apply le_antisymm
  · rw [← costSem_zero_cost]
    exact costSem_le_of_potential g k _ total total
      (fun t ht => by rw [zero_add]; exact (hstep t ht).le) (fun _ _ => le_rfl) s
  -- The initial budget covers the gap on every unfinished prefix. On exit,
  -- charge it on both sides so that it cancels when the exit mass reaches one.
  let paid := fun t => total t + V s
  have bound (n : ℕ) (t : α) (ht : V t ≤ V s) :
      total t + Weight.expectation (loopIter g k n t) (fun _ => V s) ≤
        Weight.expectation (loopSem g k t) paid := by
    induction n generalizing t with
    | zero =>
      rw [loopIter_zero, Weight.expectation_zero, add_zero]
      have hcount := loopSem_support_invariant g k (fun u => count t ≤ count u)
        (fun u hu hg v hv => hu.trans (hmono u hg v hv).1) t le_rfl
      calc
        total t = Weight.expectation (loopSem g k t) (fun _ => total t) := by
          rw [Weight.expectation_const, hterm t, one_mul]
        _ ≤ _ := Weight.expectation_mono_on_support _ fun u hu =>
          add_le_add ((hcount u hu).1.trans le_self_add) ht
    | succ n ih =>
      by_cases hg : g t
      · rw [loopIter_succ_pos hg, loopSem_pos hg, Weight.expectation_bind,
          Weight.expectation_bind, show total t = Weight.expectation (k t) total from
            (hstep t hg).symm, ← Weight.expectation_add_cost]
        exact Weight.expectation_mono_on_support _ fun u hu =>
          ih u ((hmono t hg u hu).2.trans ht)
      · rw [loopIter_succ_neg hg, loopSem_neg hg, Weight.expectation_pure,
          Weight.expectation_pure]
  apply ENNReal.le_of_add_le_add_right hfinite
  calc
    total s + V s = total s + Weight.expectation (loopSem g k s) (fun _ => V s) := by
      rw [Weight.expectation_const, hterm s, one_mul]
    _ ≤ Weight.expectation (loopSem g k s) paid := by
      conv_lhs => rw [loopSem, Weight.expectation_iSup _ (fun _ _ h => loopIter_monotone g k h s),
        ENNReal.add_iSup]
      exact iSup_le fun n => bound n s le_rfl
    _ = _ := by
      dsimp only [paid, total]
      rw [Weight.expectation_add_cost, Weight.expectation_const, hterm s, one_mul]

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

/-! ### Termination -/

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

/-- A normalized phase whose every supported step strictly decreases a natural
rank terminates with mass one. The rank may be unbounded across initial states;
normalization is required only at active states satisfying the invariant. -/
theorem loopSem_probability_of_rank (P G : σ → Prop) (K : σ → Weight σ)
    (rank : σ → Nat)
    (hinv : ∀ s, P s → G s → ∀ t ∈ Weight.support (K s), P t)
    (hnormal : ∀ s, P s → G s → Weight.IsProbability (K s))
    (hdecr : ∀ s, P s → G s → ∀ t ∈ Weight.support (K s), rank t < rank s)
    (s : σ) (hs : P s) : Weight.IsProbability (loopSem G K s) := by
  have h := bind_loopSem_ranked (fun _ : σ => Weight.pure PUnit.unit) P G K
    (fun _ : PUnit => False) Weight.pure rank hinv
    (fun _ _ _ _ _ => id)
    (fun t ht hG => Or.inr ⟨Weight.bind_const_of_isProbability
      (K t) (hnormal t ht hG) (Weight.pure PUnit.unit), hdecr t ht hG⟩) s hs
  simp only [Weight.pure_bind, loopSem_neg (g := fun _ : PUnit => False) not_false] at h
  have hm := congrArg Weight.mass h
  rw [Weight.mass_bind_of_isProbability _ _ (fun _ _ => Weight.isProbability_pure PUnit.unit),
    Weight.mass_pure] at hm
  exact hm

end

end RelOL.Prob

/-!
## Outcome and expected-cost contracts

A `CostedKernel` pairs terminating outcomes with expected work. Sequencing
charges the second computation only where the first returns; loops charge
finite stopped prefixes before the limit, so work on diverging runs is kept.
`CostQuad` carries a relational outcome assertion and two potential budgets
through one derivation. Costs come from the model; nothing here certifies an
implementation's real runtime.
-/

namespace RelOL.Prob

open scoped ENNReal

variable {α β γ δ ε ζ : Type u}

/-- An abstract computation with its terminating outcomes and expected work.
The cost includes work on executions that fail to return. -/
structure CostedKernel (α β : Type u) where
  run : α → Weight β
  cost : α → ℝ≥0∞

noncomputable section

namespace CostedKernel

/-- Returning unchanged incurs no modeled work. -/
def skip : CostedKernel α α := ⟨Weight.pure, fun _ => 0⟩

/-- Invoke the second computation only on outputs of the first. -/
def seq (F : CostedKernel α β) (G : CostedKernel β γ) : CostedKernel α γ :=
  ⟨fun a => Weight.bind (F.run a) G.run,
    fun a => F.cost a + Weight.expectation (F.run a) G.cost⟩

/-- Expected work plus a potential charged on terminating outputs. -/
def wp (F : CostedKernel α β) (post : β → ℝ≥0∞) (a : α) : ℝ≥0∞ :=
  F.cost a + Weight.expectation (F.run a) post

/-- With zero terminal charge the potential is exactly the running cost,
including on paths that never return. -/
@[simp] theorem wp_zero (F : CostedKernel α β) : F.wp (fun _ => 0) = F.cost := by
  funext a
  simp only [wp, Weight.expectation_const_zero, add_zero]

@[simp] theorem wp_skip (post : α → ℝ≥0∞) : skip.wp post = post := by
  funext a
  simp [wp, skip]

/-- Expected potentials compose without normalization or finiteness assumptions. -/
theorem wp_seq (F : CostedKernel α β) (G : CostedKernel β γ)
    (post : γ → ℝ≥0∞) : (F.seq G).wp post = F.wp (G.wp post) := by
  funext a
  change (F.cost a + Weight.expectation (F.run a) G.cost) +
    Weight.expectation (Weight.bind (F.run a) G.run) post =
    F.cost a + Weight.expectation (F.run a)
      (fun b => G.cost b + Weight.expectation (G.run b) post)
  rw [Weight.expectation_bind, Weight.expectation_add_cost, add_assoc]

theorem expectation_wp (F : CostedKernel α β) (μ : Weight α)
    (post : β → ℝ≥0∞) :
    Weight.expectation μ (F.wp post) = Weight.expectation μ F.cost +
      Weight.expectation (Weight.bind μ F.run) post := by
  rw [Weight.expectation_bind]
  exact Weight.expectation_add_cost μ _ _

/-- Repeated invocation, charging all finite running prefixes. -/
def loop (g : α → Prop) (body : CostedKernel α α) : CostedKernel α α :=
  ⟨loopSem g body.run, costSem g body.run body.cost (fun _ => 0)⟩

/-- The cost transformer of a costed loop is `costSem`. -/
theorem loop_wp_eq_costSem (g : α → Prop) (body : CostedKernel α α)
    (post : α → ℝ≥0∞) :
    (body.loop g).wp post = costSem g body.run body.cost post := by
  funext a
  exact (costSem_eq_running_add_terminal g body.run body.cost post a).symm

end CostedKernel

/-- Semantic extension of the outcome judgment with expected potential budgets on
both sides. Inputs may have arbitrary mass, so budgets scale with input weight. -/
structure CostQuad (P : RAssn α β) (F : CostedKernel α γ) (G : CostedKernel β δ)
    (Q : RAssn γ δ) (preL : α → ℝ≥0∞) (preR : β → ℝ≥0∞)
    (postL : γ → ℝ≥0∞) (postR : δ → ℝ≥0∞) : Prop where
  outcome : quad P F.run G.run Q
  left : ∀ μ ν, P μ ν → Weight.expectation μ (F.wp postL) ≤ Weight.expectation μ preL
  right : ∀ μ ν, P μ ν → Weight.expectation ν (G.wp postR) ≤ Weight.expectation ν preR

namespace CostQuad

/-- Weaken the outcome assertion while keeping all four potential budgets. -/
theorem post {P : RAssn α β} {Q R : RAssn γ δ}
    {F : CostedKernel α γ} {G : CostedKernel β δ}
    {preL : α → ℝ≥0∞} {preR : β → ℝ≥0∞} {postL : γ → ℝ≥0∞} {postR : δ → ℝ≥0∞}
    (proof : CostQuad P F G Q preL preR postL postR) (imp : entail Q R) :
    CostQuad P F G R preL preR postL postR :=
  ⟨quad_consequence (entail_refl _) proof.outcome imp, proof.left, proof.right⟩

/-- Attach pointwise local cost obligations to an outcome-rule application. -/
theorem of_pointwise {P : RAssn α β} {F : CostedKernel α γ} {G : CostedKernel β δ}
    {Q : RAssn γ δ} {preL : α → ℝ≥0∞} {preR : β → ℝ≥0∞}
    {postL : γ → ℝ≥0∞} {postR : δ → ℝ≥0∞}
    (hout : quad P F.run G.run Q)
    (hL : ∀ a, F.wp postL a ≤ preL a) (hR : ∀ b, G.wp postR b ≤ preR b) :
    CostQuad P F G Q preL preR postL postR :=
  ⟨hout, fun μ _ _ => Weight.expectation_mono_on_support μ (fun a _ => hL a),
    fun _ ν _ => Weight.expectation_mono_on_support ν (fun b _ => hR b)⟩

/-- Extend a command derivation with expected costs justified by local potential bounds. -/
theorem of_derivation {P Q : RAssn α β} {c : Cmd α} {d : Cmd β}
    {costL preL postL : α → ℝ≥0∞} {costR preR postR : β → ℝ≥0∞}
    (proof : Generic.Derives P c d Q)
    (hL : ∀ a, costL a + Weight.expectation (sem c a) postL ≤ preL a)
    (hR : ∀ b, costR b + Weight.expectation (sem d b) postR ≤ preR b) :
    CostQuad P ⟨sem c, costL⟩ ⟨sem d, costR⟩ Q preL preR postL postR :=
  of_pointwise proof.sound hL hR

theorem skip (P : RAssn α β) (V : α → ℝ≥0∞) (W : β → ℝ≥0∞) :
    CostQuad P .skip .skip P V W V W := by
  apply of_pointwise
  · exact Generic.quad_skip P
  · intro a; exact le_of_eq (congrFun (CostedKernel.wp_skip V) a)
  · intro b; exact le_of_eq (congrFun (CostedKernel.wp_skip W) b)

/-- Specialize an outcome and potential proof to two starting states. -/
theorem at_pure {P : RAssn α β} {F : CostedKernel α γ} {G : CostedKernel β δ}
    {Q : RAssn γ δ} {preL : α → ℝ≥0∞} {preR : β → ℝ≥0∞}
    {postL : γ → ℝ≥0∞} {postR : δ → ℝ≥0∞}
    (proof : CostQuad P F G Q preL preR postL postR) {a : α} {b : β}
    (start : P (Weight.pure a) (Weight.pure b)) :
    Q (F.run a) (G.run b) ∧ F.wp postL a ≤ preL a ∧ G.wp postR b ≤ preR b := by
  simpa only [Weight.outcome_bind, Weight.pure_bind, Weight.expectation_pure] using
    And.intro (proof.outcome _ _ start) (And.intro (proof.left _ _ start) (proof.right _ _ start))

private theorem reserve_bound {F : CostedKernel α γ} {pre : α → ℝ≥0∞}
    {post : γ → ℝ≥0∞} {μ : Weight α} (fee : ℝ≥0∞)
    (sub : ∀ a, Weight.IsSubprob (F.run a))
    (bound : Weight.expectation μ (F.wp post) ≤ Weight.expectation μ pre) :
    Weight.expectation μ (F.wp (fun x => post x + fee)) ≤
      Weight.expectation μ (fun x => pre x + fee) := by
  rw [CostedKernel.expectation_wp] at bound ⊢
  rw [Weight.expectation_add_cost, Weight.expectation_add_cost, ← add_assoc,
    Weight.expectation_const, Weight.expectation_const]
  exact add_le_add bound
    (mul_le_mul_left (Weight.mass_bind_le_mass μ _ (fun a _ => sub a)) _)

/-- Reserve a fixed fee for each returning execution. A subprobability
kernel can lose mass, so the input reserve covers every returned unit. -/
theorem reserve {P : RAssn α β} {F : CostedKernel α γ} {G : CostedKernel β δ}
    {Q : RAssn γ δ} {preL : α → ℝ≥0∞} {preR : β → ℝ≥0∞}
    {postL : γ → ℝ≥0∞} {postR : δ → ℝ≥0∞}
    (proof : CostQuad P F G Q preL preR postL postR) (feeL feeR : ℝ≥0∞)
    (left : ∀ a, Weight.IsSubprob (F.run a)) (right : ∀ b, Weight.IsSubprob (G.run b)) :
    CostQuad P F G Q (fun a => preL a + feeL) (fun b => preR b + feeR)
      (fun x => postL x + feeL) (fun y => postR y + feeR) :=
  ⟨proof.outcome, fun μ ν h => reserve_bound feeL left (proof.left μ ν h),
    fun μ ν h => reserve_bound feeR right (proof.right μ ν h)⟩

/-- Thread an intermediate assertion and its remaining potential through two
proofs. Neither proof needs to inspect the other computation's implementation. -/
theorem seq {P : RAssn α β} {Q : RAssn γ δ} {R : RAssn ε ζ}
    {F : CostedKernel α γ} {G : CostedKernel β δ}
    {F' : CostedKernel γ ε} {G' : CostedKernel δ ζ}
    {preL : α → ℝ≥0∞} {preR : β → ℝ≥0∞}
    {midL : γ → ℝ≥0∞} {midR : δ → ℝ≥0∞}
    {postL : ε → ℝ≥0∞} {postR : ζ → ℝ≥0∞}
    (h₁ : CostQuad P F G Q preL preR midL midR)
    (h₂ : CostQuad Q F' G' R midL midR postL postR) :
    CostQuad P (F.seq F') (G.seq G') R preL preR postL postR := by
  constructor
  · exact Generic.quad_seq h₁.outcome h₂.outcome
  · intro μ ν h
    rw [CostedKernel.wp_seq, CostedKernel.expectation_wp]
    calc
      _ ≤ Weight.expectation μ F.cost + Weight.expectation (Weight.bind μ F.run) midL :=
        add_le_add le_rfl (h₂.left _ _ (h₁.outcome μ ν h))
      _ = Weight.expectation μ (F.wp midL) := (F.expectation_wp μ midL).symm
      _ ≤ Weight.expectation μ preL := h₁.left μ ν h
  · intro μ ν h
    rw [CostedKernel.wp_seq, CostedKernel.expectation_wp]
    calc
      _ ≤ Weight.expectation ν G.cost + Weight.expectation (Weight.bind ν G.run) midR :=
        add_le_add le_rfl (h₂.right _ _ (h₁.outcome μ ν h))
      _ = Weight.expectation ν (G.wp midR) := (G.expectation_wp ν midR).symm
      _ ≤ Weight.expectation ν preR := h₁.right μ ν h

/-- Semantic extension rule for loops. Reuse an outcome proof with different
potential budgets by checking the step and exit inequalities for each budget. -/
theorem while_of_quad (g : α → Prop) (h : β → Prop)
    (F : CostedKernel α α) (G : CostedKernel β β) {P Q : RAssn α β}
    (V : α → ℝ≥0∞) (W : β → ℝ≥0∞)
    (postL : α → ℝ≥0∞) (postR : β → ℝ≥0∞)
    (hout : quad P (loopSem g F.run) (loopSem h G.run) Q)
    (hstepL : ∀ a, g a → F.wp V a ≤ V a)
    (hstepR : ∀ b, h b → G.wp W b ≤ W b)
    (hexitL : ∀ a, ¬g a → postL a ≤ V a)
    (hexitR : ∀ b, ¬h b → postR b ≤ W b) :
    CostQuad P (F.loop g) (G.loop h) Q V W postL postR := by
  refine of_pointwise (F := F.loop g) (G := G.loop h) hout ?_ ?_
  · intro a
    rw [CostedKernel.loop_wp_eq_costSem]
    exact costSem_le_of_potential g F.run F.cost postL V hstepL hexitL a
  · intro b
    rw [CostedKernel.loop_wp_eq_costSem]
    exact costSem_le_of_potential h G.run G.cost postR W hstepR hexitR b

/-- Outcome-family loop reasoning and expected potentials in a single rule.
The premises concern one body step, exits and additive convergence of the exit assertions. -/
theorem while_fam (g : α → Prop) (h : β → Prop)
    (F : CostedKernel α α) (G : CostedKernel β β)
    {φ ψ : ℕ → RAssn α β} {Q : RAssn α β}
    (V : α → ℝ≥0∞) (W : β → ℝ≥0∞)
    (postL : α → ℝ≥0∞) (postR : β → ℝ≥0∞)
    (hφ : ∀ n μ ν, φ n μ ν → SupportedIn g μ ∧ SupportedIn h ν)
    (hψ : ∀ n μ ν, ψ n μ ν →
      SupportedIn (fun a => ¬ g a) μ ∧ SupportedIn (fun b => ¬ h b) ν)
    (hbody : ∀ n, quad (φ n) F.run G.run (oplus (φ (n + 1)) (ψ (n + 1))))
    (hconv : SumConverges ψ Q)
    (hstepL : ∀ a, g a → F.wp V a ≤ V a)
    (hstepR : ∀ b, h b → G.wp W b ≤ W b)
    (hexitL : ∀ a, ¬g a → postL a ≤ V a)
    (hexitR : ∀ b, ¬h b → postR b ≤ W b) :
    CostQuad (oplus (φ 0) (ψ 0)) (F.loop g) (G.loop h) Q V W postL postR :=
  while_of_quad g h F G V W postL postR (quad_while_fam g h F.run G.run hφ hψ hbody hconv)
    hstepL hstepR hexitL hexitR

end CostQuad

end

end RelOL.Prob
