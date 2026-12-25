import Kuno.Sampling.Logic.Context

/-!
# Internal retries and changes of loop structure

A phase is a distribution over states at a live loop header. One visit
exits with a visible outcome or reconstructs another phase. Finite
unfoldings determine the exit law even if some runs never finish.
-/

namespace Kuno.Sampling
open Lang RelOL
open RelOL.Prob hiding Cmd
open scoped ENNReal

noncomputable section

namespace Resolve

variable {A X S : Type}

/-- Probability of remaining pending after n rounds, starting at phase a.
The kernel T contains only the mass that continues. -/
def pending (T : A → Weight A) : Nat → A → ℝ≥0∞
  | 0, _ => 1
  | n + 1, a => Weight.expectation (T a) (pending T n)

/-- Arbitrarily little mass remains in private rounds. -/
def Progress (T : A → Weight A) : Prop := ∀ a, (⨅ n, pending T n a) = 0

/-- B includes all exits, including faults. This recurrence keeps the
unconditional probability of each exit after at most n rounds. -/
def exits (B : A → Weight X) (T : A → Weight A) : Nat → A → Weight X
  | 0, _ => 0
  | n + 1, a => B a + Weight.bind (T a) (exits B T n)

variable {T : A → Weight A} {B F : A → Weight X}

/-- A finite rank only needs to decrease on pending transitions. -/
theorem Progress.ranked (rank : A → Nat)
    (decr : ∀ a, ∀ b ∈ Weight.support (T a), rank b < rank a) : Progress T := by
  have zero : ∀ n a, rank a < n → pending T n a = 0 := by
    intro n
    induction n with
    | zero => intro a ha; omega
    | succ n ih =>
      intro a ha
      rw [pending]
      refine le_antisymm ?_ bot_le
      exact (Weight.expectation_mono_on_support (T a)
        (g := fun _ => 0) fun b hb => (ih b (by have := decr a b hb; omega)).le).trans_eq
          (Weight.expectation_const_zero _)
  intro a
  exact le_antisymm ((iInf_le _ (rank a + 1)).trans_eq (zero _ a (Nat.lt_succ_self _))) bot_le

private theorem powers {q : ℝ≥0∞} (hq : q < 1) : (⨅ n : Nat, q ^ n) = 0 := by
  let m := ⨅ n : Nat, q ^ n
  have fin : m ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top
    ((iInf_le _ 0).trans_eq (pow_zero q))
  by_contra nz
  have le : m ≤ q * m := by
    unfold m
    rw [ENNReal.mul_iInf (fun h => (ne_top_of_lt (hq.trans ENNReal.one_lt_top) h).elim)]
    exact le_iInf fun n => (iInf_le _ (n + 1)).trans_eq (pow_succ' q n)
  exact (not_lt_of_ge le) ((ENNReal.mul_lt_mul_left nz fin hq).trans_eq (one_mul m))

/-- A bound on a block of rounds allows mandatory internal steps before
any chance of exiting. It need not bound each individual retry probability. -/
theorem Progress.blocks (d : Nat) {q : ℝ≥0∞} (hq : q < 1)
    (bound : ∀ a, pending T d a ≤ q) : Progress T := by
  have scale (n : Nat) (c : ℝ≥0∞) (le : ∀ a, pending T n a ≤ c) :
      ∀ m a, pending T (m + n) a ≤ pending T m a * c := by
    intro m
    induction m with
    | zero => simpa [pending] using le
    | succ m ih =>
      intro a
      rw [Nat.succ_add, pending, pending]
      refine (Weight.expectation_mono_on_support _ (fun b _ => ih b)).trans_eq ?_
      unfold Weight.expectation
      rw [← ENNReal.tsum_mul_right]
      exact tsum_congr fun _ => (mul_assoc ..).symm
  have decay (n : Nat) (a : A) : pending T (d * n) a ≤ q ^ n := by
    induction n generalizing a with
    | zero => simp [pending]
    | succ n ih =>
      rw [Nat.mul_succ, Nat.add_comm, pow_succ']
      exact (scale _ _ (ih ·) d a).trans (mul_le_mul_left (bound a) _)
  intro a
  refine le_antisymm ?_ (zero_le)
  rw [← powers hq]
  exact le_iInf fun n => (iInf_le _ (d * n)).trans (decay n a)

/-- A positive uniform chance of leaving each round suffices for progress. -/
theorem Progress.geometric {q : ℝ≥0∞} (hq : q < 1) (bound : ∀ a, Weight.mass (T a) ≤ q) :
    Progress T := by
  apply blocks 1 hq
  simpa only [pending, Weight.expectation_const, mul_one] using bound


/-- If each round accounts for all its mass, the uncompleted fraction
after n rounds is exactly the pending mass. This is a finite identity
and does not require eventual progress. -/
theorem mass_exits (split : ∀ a, Weight.mass (B a) + Weight.mass (T a) = 1)
    (n : Nat) (a : A) : Weight.mass (exits B T n a) + pending T n a = 1 := by
  induction n generalizing a with
  | zero => simp [exits, pending]
  | succ n ih =>
    rw [exits, pending, Weight.mass_add, add_assoc, Weight.mass_bind]
    change Weight.mass (B a) + (Weight.expectation (T a) (fun b => Weight.mass (exits B T n b)) +
      Weight.expectation (T a) (pending T n)) = 1
    rw [← Weight.expectation_add_cost]
    simpa only [ih, Weight.expectation_const, mul_one] using split a

/-- Unfolding a candidate solution leaves at most the pending mass
unaccounted for at each outcome. -/
theorem sandwich (prob : ∀ a, Weight.IsSubprob (F a))
    (eq : ∀ a, F a = B a + Weight.bind (T a) F) (n : Nat) (a : A) (x : X) :
    exits B T n a x ≤ F a x ∧ F a x ≤ exits B T n a x + pending T n a := by
  induction n generalizing a with
  | zero =>
    simp only [exits, pending, Pi.zero_apply, zero_add]
    exact ⟨zero_le, (le_tsum (F a) x).trans (prob a)⟩
  | succ n ih =>
    rw [exits, eq a, pending, Pi.add_apply, Pi.add_apply, add_assoc,
      Weight.bind_apply, Weight.bind_apply]
    constructor
    · exact add_le_add le_rfl (tsum_le_tsum fun i => mul_le_mul_right (ih i).1 _)
    · apply add_le_add le_rfl
      unfold Weight.expectation
      rw [← tsum_add]
      exact tsum_le_tsum fun i => by
        rw [← mul_add]
        exact mul_le_mul_right (ih i).2 _

/-- With progress the finite exit laws exhaust any subprobability
solution. The recurrence by itself allows spurious solutions. -/
theorem Progress.unique (progress : Progress T) (prob : ∀ a, Weight.IsSubprob (F a))
    (eq : ∀ a, F a = B a + Weight.bind (T a) F) (a : A) :
    (⨆ n, exits B T n a) = F a := by
  funext x
  rw [iSup_apply]
  refine le_antisymm (iSup_le (fun n => (sandwich prob eq n a x).1)) ?_
  have le : F a x ≤ (⨆ n, exits B T n a x) + (⨅ n, pending T n a) := by
    rw [ENNReal.add_iInf]
    exact le_iInf fun n => (sandwich prob eq n a x).2.trans
      (add_le_add (le_iSup (fun n => exits B T n a x) n) le_rfl)
  simpa only [progress a, add_zero] using le

variable {g : S → Prop} [DecidablePred g] {body : S → Weight S}
  {ρ : A → Weight S} {out : S → Weight X}

/-- One round from a live phase. The continuation f is arbitrary, so
reconstructing the phase preserves everything the next round can read.
Inactive states use out immediately. No assumption of termination enters here. -/
structure Round (ρ : A → Weight S) (g : S → Prop) [DecidablePred g]
    (body : S → Weight S) (out : S → Weight X) (B : A → Weight X) (T : A → Weight A) :
    Prop where
  rows : ∀ a, Weight.IsProbability (ρ a)
  live : ∀ a, ∀ s ∈ Weight.support (ρ a), g s
  step : ∀ a (f : S → Weight X),
    Weight.bind (ρ a) (fun s => Weight.bind (body s) (fun t => if g t then f t else out t)) =
      B a + Weight.bind (T a) (fun b => Weight.bind (ρ b) f)

/-- One extra guard check is needed to recognize the last exit. -/
theorem Round.finite (r : Round ρ g body out B T) (n : Nat) (a : A) :
    Weight.bind (Weight.bind (ρ a) (loopIter g body (n + 1))) out = exits B T n a := by
  induction n generalizing a with
  | zero =>
    have empty : Weight.bind (ρ a) (loopIter g body 1) = 0 := by
      refine Eq.trans ?_ (Weight.bind_zero (ρ a))
      apply Weight.bind_congr_on_support
      intro s hs
      rw [loopIter_succ_pos (r.live a s hs)]
      exact Weight.bind_zero _
    rw [empty, Weight.zero_bind, exits]
  | succ n ih =>
    let f := fun t => Weight.bind (loopIter g body (n + 1) t) out
    have split : f = fun t => if g t then f t else out t := by
      funext t
      split
      · rfl
      next h => simp only [f, loopIter_succ_neg h, Weight.pure_bind]
    rw [Weight.bind_assoc, exits]
    calc
      _ = Weight.bind (ρ a) (fun s => Weight.bind (body s) f) := by
        apply Weight.bind_congr_on_support
        intro s hs
        rw [loopIter_succ_pos (r.live a s hs), Weight.bind_assoc]
      _ = _ := by
        conv_lhs => rw [split, r.step]
        apply congrArg (B a + ·)
        apply congrArg (Weight.bind (T a))
        funext b
        exact (Weight.bind_assoc ..).symm.trans (ih b)

/-- Even without progress the actual program has precisely the increasing
limit of its finite exit laws. Infinite retries contribute no exit mass. -/
theorem Round.limit (r : Round ρ g body out B T) (a : A) :
    Weight.bind (Weight.bind (ρ a) (loopSem g body)) out = ⨆ n, exits B T n a := by
  have limit : loopSem g body = ⨆ n, loopIter g body (n + 1) := by
    funext s
    rw [iSup_apply, loopSem_eq_iSup_succ]
  have mono : Monotone (fun n => loopIter g body (n + 1)) :=
    fun _ _ h => loopIter_monotone g body (Nat.succ_le_succ h)
  rw [limit, Weight.bind_iSup_right _ _ mono,
    Weight.bind_iSup_left _ (fun _ _ h => Weight.bind_mono le_rfl (mono h))]
  simp only [r.finite]

/-- Resolve all private iterations into one abstract step. A solution of
the recurrence alone is insufficient if the implementation can spin. -/
theorem Round.resolve (r : Round ρ g body out B T) (progress : Progress T)
    (prob : ∀ a, Weight.IsSubprob (F a)) (eq : ∀ a, F a = B a + Weight.bind (T a) F)
    (a : A) : Weight.bind (Weight.bind (ρ a) (loopSem g body)) out = F a :=
  (r.limit a).trans (progress.unique prob eq a)

end Resolve


/-- Replace a reference step by a loop with private rounds. The visible
exits must reconstruct the same output rows as the reference. The two
sides need not agree on the number of visits or any internal guard. -/
theorem Refines.resolveRight {A B α β γ δ : Type}
    {I : Boundary A α β} {O : Boundary B γ δ} {p : α → Weight γ}
    {g : β → Prop} [DecidablePred g] {body : β → Weight β} {out : β → Weight δ}
    {done k : A → Weight B} {retry : A → Weight A}
    (valid : ∀ a, Weight.IsSubprob (k a))
    (left : ∀ a, Weight.bind (I.left a) p = Weight.bind (k a) O.left)
    (round : Resolve.Round I.right g body out (fun a => Weight.bind (done a) O.right) retry)
    (progress : Resolve.Progress retry)
    (balance : ∀ a, k a = done a + Weight.bind (retry a) k) :
    Refines I p (fun s => Weight.bind (loopSem g body s) out) O k := by
  refine ⟨valid, left, fun a => ?_⟩
  rw [← Weight.bind_assoc]
  apply round.resolve progress (F := fun a => Weight.bind (k a) O.right)
  · exact fun b => (valid b).bind (fun x => (O.right_prob x).isSubprob)
  · intro b
    rw [balance b, Weight.add_bind, Weight.bind_assoc]

/-! ## Group adjacent iterations

The second guard is tested on the state produced by the first body.
Consequently grouping applies to early returns, mutable state and faults.
-/

namespace Group

variable {S : Type} (g : S → Prop) [DecidablePred g] (body : S → Weight S)

/-- Run at most one more iteration from the updated state. -/
def again (s : S) : Weight S := if g s then body s else Weight.pure s

/-- A grouped body consumes one or two original iterations. -/
def pair (s : S) : Weight S := Weight.bind (body s) (again g body)

/-- One grouped iteration covers at least one original iteration, and
any finite grouped execution is bounded by the original unbounded loop. -/
theorem finite (n : Nat) :
    loopIter g body n ≤ loopIter g (pair g body) n ∧
    loopIter g (pair g body) n ≤ loopSem g body := by
  induction n with
  | zero => exact ⟨le_rfl, fun _ _ => zero_le⟩
  | succ n ih =>
    constructor
    · intro s
      by_cases run : g s
      · rw [loopIter_succ_pos run, loopIter_succ_pos run, pair, Weight.bind_assoc]
        apply Weight.bind_mono le_rfl
        intro t
        dsimp only
        by_cases more : g t
        · rw [again, ite_eq_left more]
          exact (loopIter_mono_succ g body n t).trans
            ((loopIter_succ_pos more body n).le.trans (Weight.bind_mono le_rfl ih.1))
        · rw [again, ite_eq_right more, Weight.pure_bind]
          exact ih.1 t
      · rw [loopIter_succ_neg run, loopIter_succ_neg run]
    · intro s
      by_cases run : g s
      · rw [loopIter_succ_pos run, loopSem_pos run, pair, Weight.bind_assoc]
        apply Weight.bind_mono le_rfl
        intro t
        dsimp only
        by_cases more : g t
        · rw [again, ite_eq_left more, loopSem_pos more]
          exact Weight.bind_mono le_rfl ih.2
        · rw [again, ite_eq_right more, Weight.pure_bind]
          exact ih.2 t
      · rw [loopIter_succ_neg run, loopSem_neg run]

/-- Grouping preserves the entire exit subdistribution, including lost
mass. There is no termination or fixed trip count assumption. -/
theorem loop : loopSem g body = loopSem g (pair g body) := by
  apply le_antisymm
  · rw [loopSem_eq_iSup]
    exact iSup_le fun n => (finite g body n).1.trans (loopIter_le_loopSem _ _ n)
  · rw [loopSem_eq_iSup]
    exact iSup_le fun n => (finite g body n).2

end Group

variable {w : Nat} {g h : Shape}

/-- Unroll once, preserving the guard before the second body. -/
def Cmd.group (p : Test w g) (a : Cmd w g) : Cmd w g :=
  a.append (.branch p a (.op .skip))

/-- The guarded source transformation is valid even with an observable
cursor, a partially written buffer or a nonterminating body. -/
theorem Cmd.run_group (p : Test w g) (a : Cmd w g) :
    (Cmd.loop p a).run = (Cmd.loop p (a.group p)).run := by
  let : DecidablePred p.guard := fun s => inferInstanceAs (Decidable (p.holds s = true))
  have step : (a.group p).run = Group.pair p.guard a.run := by
    funext s
    rw [group, run_append]
    apply congrArg (Weight.bind (a.run s))
    funext t
    rw [run, interpret, Group.again]
    split
    next yes => exact sem_ite_pos yes _ _
    next no =>
      rw [sem_ite_neg no]
      simp only [interpret, sem_assign, State.perform, Op.eval, ite_self]
  change loopSem p.guard a.run = loopSem p.guard (a.group p).run
  rw [step, Group.loop]

/-- Relate a single-step loop to a loop whose body implements two
guarded iterations. Only the grouped headers need to synchronize. -/
theorem Relates.groupLeft {R S : State w g → State w h → Prop}
    {p : Test w g} {a : Cmd w g} {b : Cmd w h}
    (edit : Relates R (.loop p (a.group p)) b S) : Relates R (.loop p a) b S := by
  intro s t h
  rw [Cmd.run_group]
  exact edit s t h

end
end Kuno.Sampling
