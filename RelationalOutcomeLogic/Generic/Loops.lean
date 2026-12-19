import RelationalOutcomeLogic.Algebra.Weighted
import RelationalOutcomeLogic.Generic.Rules

/-!
# Loops

A guarded loop denotes the least fixed point of its unrolling. The outcome-family
rule derives loop judgments from per-iteration premises, bounded recursion handles
fuel-indexed kernels, and support invariants specialize loops to weights.
-/

universe u v

/-!
## One least-fixed-point construction for outcome models

All results below are proved once for an ordered outcome model. The concrete Set
and semiring-weighted instances reuse the same approximants, unfolding law, and
least-fixed-point proof.
-/

namespace RelOL.Generic

variable {M : Type u → Type v} [OutcomeModel M]
variable {α : Type u}

noncomputable section

attribute [local instance] Classical.propDecidable

/-- Truncate after a bounded number of loop unfoldings. -/
def loopIter (g : α → Prop) (k : α → M α) : ℕ → α → M α
  | 0, _ => OutcomeModel.empty
  | n + 1, s => if g s then OutcomeModel.bind (k s) (loopIter g k n)
      else OutcomeModel.pure s

@[simp] theorem loopIter_zero (g : α → Prop) (k : α → M α) (s : α) :
    loopIter g k 0 s = OutcomeModel.empty := rfl

theorem loopIter_zero_fun (g : α → Prop) (k : α → M α) :
    loopIter g k 0 = fun _ => OutcomeModel.empty := rfl

@[simp] theorem loopIter_succ_pos {g : α → Prop} {s : α} (hg : g s)
    (k : α → M α) (n : ℕ) :
    loopIter g k (n + 1) s = OutcomeModel.bind (k s) (loopIter g k n) := by
  simp only [loopIter, ite_eq_left hg]

@[simp] theorem loopIter_succ_neg {g : α → Prop} {s : α} (hg : ¬ g s)
    (k : α → M α) (n : ℕ) : loopIter g k (n + 1) s = OutcomeModel.pure s := by
  simp only [loopIter, ite_eq_right hg]

variable [∀ α, CompleteLattice (M α)] [IterationModel M]

theorem loopIter_mono_succ (g : α → Prop) (k : α → M α) (n : ℕ) :
    loopIter g k n ≤ loopIter g k (n + 1) := by
  induction n with
  | zero =>
      intro s
      rw [loopIter_zero, IterationModel.empty_eq_bot]
      exact bot_le
  | succ n ih =>
      intro s
      by_cases hg : g s
      · rw [loopIter_succ_pos hg, loopIter_succ_pos hg]
        exact IterationModel.bind_mono le_rfl ih
      · rw [loopIter_succ_neg hg, loopIter_succ_neg hg]

theorem loopIter_monotone (g : α → Prop) (k : α → M α) :
    Monotone (loopIter g k) := monotone_nat_of_le_succ (loopIter_mono_succ g k)

/-- All terminating outcomes are the increasing limit of finite approximations. -/
def loopSem (g : α → Prop) (k : α → M α) (s : α) : M α :=
  ⨆ n, loopIter g k n s

omit [IterationModel M] in
theorem loopIter_le_loopSem (g : α → Prop) (k : α → M α) (n : ℕ) (s : α) :
    loopIter g k n s ≤ loopSem g k s := le_iSup (fun m => loopIter g k m s) n

omit [IterationModel M] in
theorem loopSem_eq_iSup (g : α → Prop) (k : α → M α) :
    loopSem g k = ⨆ n, loopIter g k n := by
  funext s
  simp only [loopSem, iSup_apply]

theorem loopSem_eq_iSup_succ (g : α → Prop) (k : α → M α) (s : α) :
    loopSem g k s = ⨆ n, loopIter g k (n + 1) s := by
  apply le_antisymm
  · exact iSup_le fun n => le_iSup_of_le n (loopIter_mono_succ g k n s)
  · exact iSup_le fun n => loopIter_le_loopSem g k (n + 1) s

theorem loopSem_unfold (g : α → Prop) (k : α → M α) (s : α) :
    loopSem g k s = if g s then OutcomeModel.bind (k s) (loopSem g k)
      else OutcomeModel.pure s := by
  rw [loopSem_eq_iSup_succ]
  by_cases hg : g s
  · simp only [loopIter_succ_pos hg, ite_eq_left hg]
    rw [loopSem_eq_iSup, IterationModel.bind_iSup_right _ _ (loopIter_monotone g k)]
  · simp only [loopIter_succ_neg hg, ite_eq_right hg, iSup_const]

@[simp] theorem loopSem_pos {g : α → Prop} {s : α} (hg : g s) (k : α → M α) :
    loopSem g k s = OutcomeModel.bind (k s) (loopSem g k) := by
  rw [loopSem_unfold, ite_eq_left hg]

@[simp] theorem loopSem_neg {g : α → Prop} {s : α} (hg : ¬ g s) (k : α → M α) :
    loopSem g k s = OutcomeModel.pure s := by
  rw [loopSem_unfold, ite_eq_right hg]

/-- A finite unfolding contributes an additive piece of the whole loop.
The remainder comes from runs still active when fuel runs out. -/
theorem loopIter_suboutcome (g : α → Prop) (k : α → M α) (n : ℕ) (s : α) :
    OutcomeModel.Suboutcome (loopIter g k n s) (loopSem g k s) := by
  induction n generalizing s with
  | zero => exact ⟨loopSem g k s, (OutcomeModel.empty_add _).symm⟩
  | succ n ih =>
    by_cases h : g s
    · rw [loopIter_succ_pos h, loopSem_pos h]
      exact OutcomeModel.Suboutcome.bind_right (k s) ih
    · rw [loopIter_succ_neg h, loopSem_neg h]
      exact OutcomeModel.Suboutcome.refl _

/-- The loop functional `W ↦ fun s => if g s then bind (k s) W else pure s`, as a monotone map. -/
def loopHom (g : α → Prop) (k : α → M α) : (α → M α) →o (α → M α) where
  toFun f s := if g s then OutcomeModel.bind (k s) f else OutcomeModel.pure s
  monotone' f f' h s := by
    by_cases hg : g s
    · simpa only [ite_eq_left hg] using IterationModel.bind_mono (x := k s) le_rfl h
    · simp only [ite_eq_right hg, le_refl]

theorem loopHom_apply (g : α → Prop) (k : α → M α) (f : α → M α) (s : α) :
    loopHom g k f s = if g s then OutcomeModel.bind (k s) f else OutcomeModel.pure s := rfl

theorem loopSem_le (g : α → Prop) (k : α → M α) (f : α → M α)
    (hf : loopHom g k f ≤ f) : loopSem g k ≤ f := by
  intro s
  apply iSup_le
  intro n
  induction n generalizing s with
  | zero =>
      rw [loopIter_zero, IterationModel.empty_eq_bot]
      exact bot_le
  | succ n ih =>
      change loopHom g k (loopIter g k n) s ≤ f s
      exact ((loopHom g k).monotone ih s).trans (hf s)

/-- The generic increasing-limit semantics is exactly the least fixed point. -/
theorem loopSem_eq_lfp (g : α → Prop) (k : α → M α) :
    loopSem g k = OrderHom.lfp (loopHom g k) := by
  apply le_antisymm
  · exact loopSem_le g k _ (le_of_eq (OrderHom.map_lfp _))
  · apply OrderHom.lfp_le
    intro s
    rw [loopHom_apply, ← loopSem_unfold g k s]

omit [∀ α, CompleteLattice (M α)] [IterationModel M] in
@[simp] theorem loopIter_true (k : α → M α) (n : ℕ) :
    loopIter (fun _ => True) k n = fun _ => OutcomeModel.empty := by
  induction n with
  | zero => rfl
  | succ n ih =>
      funext s
      rw [loopIter_succ_pos trivial, ih]
      exact OutcomeModel.bind_empty _

omit [IterationModel M] in
/-- Divergence is the empty outcome in every instance. -/
@[simp] theorem loopSem_true (k : α → M α) :
    loopSem (fun _ => True) k = fun _ => OutcomeModel.empty := by
  funext s
  simp only [loopSem, loopIter_true, iSup_const]

/-! ### Guarded unrolling -/

omit [∀ α, CompleteLattice (M α)] [IterationModel M] in
/-- Run the body once, then again only if the guard still holds. -/
def guardedDouble (g : α → Prop) (k : α → M α) (s : α) : M α :=
  OutcomeModel.bind (k s) (fun t => if g t then k t else OutcomeModel.pure t)

omit [∀ α, CompleteLattice (M α)] [IterationModel M] in
theorem guardedDouble_bind_loopIter_succ (g : α → Prop) (k : α → M α) (n : ℕ) (s : α) :
    OutcomeModel.bind (guardedDouble g k s) (loopIter g k (n + 1)) =
      OutcomeModel.bind (k s) (loopIter g k (n + 2)) := by
  rw [guardedDouble, OutcomeModel.bind_assoc]
  congr 1
  funext t
  by_cases ht : g t
  · rw [ite_eq_left ht, loopIter_succ_pos ht]
  · rw [ite_eq_right ht, OutcomeModel.pure_bind, loopIter_succ_neg ht, loopIter_succ_neg ht]

omit [∀ α, CompleteLattice (M α)] [IterationModel M] in
/-- Each unrolled approximant is an odd-indexed original approximant. -/
theorem loopIter_guardedDouble_succ (g : α → Prop) (k : α → M α) (n : ℕ) :
    loopIter g (guardedDouble g k) (n + 1) = loopIter g k (2 * n + 1) := by
  induction n with
  | zero =>
    funext s
    by_cases hs : g s
    · simp only [Nat.mul_zero, Nat.zero_add, loopIter_succ_pos hs, loopIter_zero_fun,
        OutcomeModel.bind_empty]
    · simp only [Nat.mul_zero, Nat.zero_add, loopIter_succ_neg hs]
  | succ n ih =>
    funext s
    rw [show 2 * (n + 1) + 1 = (2 * n + 2) + 1 by omega]
    by_cases hs : g s
    · rw [loopIter_succ_pos hs, ih, guardedDouble_bind_loopIter_succ, loopIter_succ_pos hs]
    · rw [loopIter_succ_neg hs, loopIter_succ_neg hs]

/-- Guarded unrolling preserves the full loop semantics, divergence included. -/
theorem loopSem_guardedDouble (g : α → Prop) (k : α → M α) :
    loopSem g (guardedDouble g k) = loopSem g k := by
  funext s
  apply le_antisymm
  · refine iSup_le fun n => ?_
    cases n with
    | zero => rw [loopIter_zero, IterationModel.empty_eq_bot]; exact bot_le
    | succ n =>
      rw [loopIter_guardedDouble_succ]
      exact loopIter_le_loopSem g k (2 * n + 1) s
  · refine iSup_le fun n => ?_
    calc
      loopIter g k n s ≤ loopIter g k (2 * n + 1) s := loopIter_monotone g k (by omega) s
      _ = loopIter g (guardedDouble g k) (n + 1) s :=
        congrFun (loopIter_guardedDouble_succ g k n).symm s
      _ ≤ loopSem g (guardedDouble g k) s := loopIter_le_loopSem _ _ (n + 1) s

end

end RelOL.Generic

/-!
## Loops with families of outcome assertions

`φ n` describes the outcomes still running after `n` body steps and `ψ n` the
outcomes that exit at step `n`. The body splits each running pair into the next
running pair and a fresh exit pair. The loop result is the countable outcome sum
of the exit pieces, so the postcondition follows from `SumConverges`.

The rule assumes neither termination nor that assertions are closed under
limits. Exit pieces may overlap: the model's addition combines them.
-/

namespace RelOL.Generic

variable {M : Type u → Type v} [OutcomeModel M]
variable {α β : Type u}
open OutcomeModel

/-- Sequencing agrees for continuations that agree where the outcome lives. -/
theorem bind_congr_of_supportedIn {g : α → Prop} {x : M α} (hx : SupportedIn g x)
    {k l : α → M β} (h : ∀ a, g a → k a = l a) : bind x k = bind x l := by
  rw [← hx]
  simp only [filter, OutcomeModel.bind_assoc]
  congr 1
  funext a
  by_cases ha : g a <;> simp [ha, h a]

omit [OutcomeModel M] in
/-- Prepend the first term of a partial sum. -/
theorem psum_succ' [OutcomeModel M] (f : ℕ → M α) (n : ℕ) :
    psum f (n + 1) = add (f 0) (psum (fun i => f (i + 1)) n) := by
  induction n with
  | zero => simp [psum_succ, OutcomeModel.add_comm]
  | succ n ih => rw [psum_succ, ih, psum_succ, OutcomeModel.add_assoc]

variable [∀ α, CompleteLattice (M α)]

/-- Every sequence of fresh exit pieces satisfying `ψ` sums to a pair satisfying `Q`. -/
def SumConverges (ψ : ℕ → RAssn M α β) (Q : RAssn M α β) : Prop :=
  ∀ (e : ℕ → M α) (e' : ℕ → M β), (∀ n, ψ n (e n) (e' n)) → Q (osum e) (osum e')

namespace SumConverges

theorem consequence {ψ ψ' : ℕ → RAssn M α β} {Q Q' : RAssn M α β}
    (h : SumConverges ψ Q) (hψ : ∀ n, entail (ψ' n) (ψ n)) (hQ : entail Q Q') :
    SumConverges ψ' Q' :=
  fun e e' he => hQ _ _ (h e e' fun n => hψ n _ _ (he n))

/-- Both conclusions refer to the same accumulated outcomes. -/
theorem and {ψ χ : ℕ → RAssn M α β} {Q R : RAssn M α β}
    (hQ : SumConverges ψ Q) (hR : SumConverges χ R) :
    SumConverges (fun n x y => ψ n x y ∧ χ n x y) (fun x y => Q x y ∧ R x y) :=
  fun e e' he => ⟨hQ e e' fun n => (he n).1, hR e e' fun n => (he n).2⟩

/-- Exact pieces give an exact specification of the two sums. -/
theorem exactly (x : ℕ → M α) (y : ℕ → M β) :
    SumConverges (fun n => Generic.exactly (x n) (y n)) (Generic.exactly (osum x) (osum y)) := by
  intro e e' he
  have hx : e = x := funext fun n => (he n).1
  have hy : e' = y := funext fun n => (he n).2
  subst hx hy
  exact ⟨rfl, rfl⟩

/-- Calculate the two exit sums separately when the desired results have names. -/
theorem exactly_of_sums {x : ℕ → M α} {y : ℕ → M β} {u : M α} {v : M β}
    (left : osum x = u) (right : osum y = v) :
    SumConverges (fun n => Generic.exactly (x n) (y n)) (Generic.exactly u v) :=
  left ▸ right ▸ exactly x y

/-- For exact exits, check any desired postcondition directly on their sums. -/
theorem of_exact {x : ℕ → M α} {y : ℕ → M β} {Q : RAssn M α β}
    (post : Q (osum x) (osum y)) :
    SumConverges (fun n => Generic.exactly (x n) (y n)) Q :=
  (exactly x y).consequence (fun _ => entail_refl _) (exactly_entail_iff.mpr post)

end SumConverges

/-! ### Limit and sum closure

An increasing sequence of approximants and a sequence of fresh exits have
different closure requirements. In particular, a fixed finite budget can be
preserved by limits even though the budgets of fresh exits must be added.
-/

/-- A predicate preserved by limits of increasing pairs of outcomes. -/
class Admissible (P : RAssn M α β) : Prop where
  /-- Pass from finite stages to the supremum. -/
  limit : ∀ (x : ℕ → M α) (y : ℕ → M β), Monotone x → Monotone y →
    (∀ n, P (x n) (y n)) → P (⨆ n, x n) (⨆ n, y n)

/-- A single exit assertion that survives addition of all the exit layers. -/
class SumClosed (P : RAssn M α β) : Prop where
  /-- Use a constant exit family in the loop rule. -/
  converges : SumConverges (fun _ => P) P

variable {P Q : RAssn M α β}

instance Admissible.exactly (x : M α) (y : M β) : Admissible (exactly x y) where
  limit e f _ _ h := by
    have le : e = fun _ => x := funext fun n => (h n).1
    have re : f = fun _ => y := funext fun n => (h n).2
    rw [le, re, iSup_const, iSup_const]
    exact exactly_self _ _

instance Admissible.both [Admissible P] [Admissible Q] : Admissible (both P Q) where
  limit e f he hf h :=
    ⟨Admissible.limit e f he hf (fun n => (h n).1),
      Admissible.limit e f he hf (fun n => (h n).2)⟩

instance SumClosed.both [SumClosed P] [SumClosed Q] : SumClosed (both P Q) :=
  ⟨SumConverges.and (SumClosed.converges (P := P)) (SumClosed.converges (P := Q))⟩

instance SumClosed.rtop : SumClosed (rtop : RAssn M α β) :=
  ⟨fun _ _ _ => trivial⟩

section Closure

variable [IterationModel M]

/-- Closure under the empty pair, binary addition and increasing limits
suffices for closure under countable sums. -/
theorem SumClosed.of_admissible [Admissible P] (zero : P empty empty)
    (plus : ∀ {x y x' y'}, P x y → P x' y' → P (add x x') (add y y')) : SumClosed P := by
  constructor
  intro e f h
  apply Admissible.limit (psum e) (psum f) (psum_monotone e) (psum_monotone f)
  intro n
  induction n with
  | zero => exact zero
  | succ n ih => exact plus ih (h n)

private theorem supported_limit {g : α → Prop} (x : ℕ → M α)
    (h : ∀ n, SupportedIn g (x n)) : SupportedIn g (⨆ n, x n) := by
  apply le_antisymm
  · have lo : (empty : M α) ≤ filter (fun a => ¬ g a) (⨆ n, x n) := by
      rw [IterationModel.empty_eq_bot]
      exact bot_le
    exact (add_empty _).symm.le.trans
      ((IterationModel.add_mono le_rfl lo).trans (filter_partition g _).le)
  · exact iSup_le fun n => (h n).symm.le.trans
      (IterationModel.bind_mono (le_iSup x n) le_rfl)

instance Admissible.onSupport (g : α → Prop) (h : β → Prop) :
    Admissible (onSupport (M := M) g h) where
  limit e f _ _ he :=
    ⟨supported_limit e (fun n => (he n).1), supported_limit f (fun n => (he n).2)⟩

instance SumClosed.onSupport (g : α → Prop) (h : β → Prop) :
    SumClosed (onSupport (M := M) g h) :=
  SumClosed.of_admissible ⟨empty_bind _, empty_bind _⟩
    (fun p q => ⟨p.1.add q.1, p.2.add q.2⟩)

instance SumClosed.emp : SumClosed (emp : RAssn M α β) := by
  change SumClosed (exactly empty empty : RAssn M α β)
  apply SumClosed.of_admissible (exactly_self _ _)
  rintro _ _ _ _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  exact ⟨empty_add _, empty_add _⟩

end Closure

variable [IterationModel M]

attribute [local instance] Classical.propDecidable

omit [∀ α, CompleteLattice (M α)] [IterationModel M] in
/-- Finite loop stages started at `m n + e n` collect the next `t` exit pieces. -/
theorem bind_loopIter_eq_psum (g : α → Prop) (k : α → M α) (m e : ℕ → M α)
    (hactive : ∀ n, SupportedIn g (m n))
    (hexit : ∀ n, SupportedIn (fun a => ¬ g a) (e n))
    (hstep : ∀ n, bind (m n) k = add (m (n + 1)) (e (n + 1))) (t n : ℕ) :
    bind (add (m n) (e n)) (loopIter g k t) = psum (fun i => e (n + i)) t := by
  induction t generalizing n with
  | zero => exact bind_empty _
  | succ t ih =>
    have hm : bind (m n) (loopIter g k (t + 1)) =
        bind (add (m (n + 1)) (e (n + 1))) (loopIter g k t) := by
      rw [← hstep n, OutcomeModel.bind_assoc]
      exact bind_congr_of_supportedIn (hactive n) fun a ha => loopIter_succ_pos ha k t
    have he : bind (e n) (loopIter g k (t + 1)) = e n := by
      rw [bind_congr_of_supportedIn (hexit n) (l := pure)
        (fun a ha => loopIter_succ_neg ha k t), OutcomeModel.bind_pure]
    rw [add_bind, hm, he, ih, psum_succ', OutcomeModel.add_comm]
    simp only [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]

/-- The full loop result is the countable sum of the exit pieces. -/
theorem bind_loopSem_eq_osum (g : α → Prop) (k : α → M α) (m e : ℕ → M α)
    (hactive : ∀ n, SupportedIn g (m n))
    (hexit : ∀ n, SupportedIn (fun a => ¬ g a) (e n))
    (hstep : ∀ n, bind (m n) k = add (m (n + 1)) (e (n + 1))) :
    bind (add (m 0) (e 0)) (loopSem g k) = osum e := by
  rw [loopSem_eq_iSup, IterationModel.bind_iSup_right _ _ (loopIter_monotone g k)]
  simp only [bind_loopIter_eq_psum g k m e hactive hexit hstep _ 0, Nat.zero_add]
  rfl

/-- While-family rule: no termination premise and no closure of assertions
under limits; `SumConverges` supplies the limit step. -/
theorem quad_while_fam (g : α → Prop) (h : β → Prop) (k : α → M α) (l : β → M β)
    {φ ψ : ℕ → RAssn M α β} {Q : RAssn M α β}
    (hφ : ∀ n x y, φ n x y → SupportedIn g x ∧ SupportedIn h y)
    (hψ : ∀ n x y, ψ n x y →
      SupportedIn (fun a => ¬ g a) x ∧ SupportedIn (fun b => ¬ h b) y)
    (hbody : ∀ n, quad (φ n) k l (oplus (φ (n + 1)) (ψ (n + 1))))
    (hconv : SumConverges ψ Q) :
    quad (oplus (φ 0) (ψ 0)) (loopSem g k) (loopSem h l) Q := by
  rintro _ _ ⟨x₀, e₀, y₀, e₀', rfl, rfl, h0, he0⟩
  have hstep : ∀ n (p : {p : M α × M β // φ n p.1 p.2}),
      ∃ q : {q : M α × M β // φ (n + 1) q.1 q.2} × (M α × M β),
        ψ (n + 1) q.2.1 q.2.2 ∧ bind p.val.1 k = add q.1.val.1 q.2.1 ∧
          bind p.val.2 l = add q.1.val.2 q.2.2 := by
    intro n ⟨⟨xn, yn⟩, hp⟩
    obtain ⟨x₁, e, y₁, e', hx, hy, hφ', hψ'⟩ := hbody n xn yn hp
    exact ⟨(⟨(x₁, y₁), hφ'⟩, (e, e')), hψ', hx, hy⟩
  choose nxt hnxt using hstep
  let chain : (n : ℕ) → {p : M α × M β // φ n p.1 p.2} :=
    fun n => Nat.rec ⟨(x₀, y₀), h0⟩ (fun j acc => (nxt j acc).1) n
  let e : ℕ → M α := fun n => Nat.casesOn n e₀ fun j => (nxt j (chain j)).2.1
  let e' : ℕ → M β := fun n => Nat.casesOn n e₀' fun j => (nxt j (chain j)).2.2
  have hψe : ∀ n, ψ n (e n) (e' n) := fun n => by
    cases n with
    | zero => exact he0
    | succ j => exact (hnxt j (chain j)).1
  have hL : bind (add x₀ e₀) (loopSem g k) = osum e :=
    bind_loopSem_eq_osum g k (fun n => (chain n).val.1) e
      (fun n => (hφ n _ _ (chain n).property).1) (fun n => (hψ n _ _ (hψe n)).1)
      (fun n => (hnxt n (chain n)).2.1)
  have hR : bind (add y₀ e₀') (loopSem h l) = osum e' :=
    bind_loopSem_eq_osum h l (fun n => (chain n).val.2) e'
      (fun n => (hφ n _ _ (chain n).property).2) (fun n => (hψ n _ _ (hψe n)).2)
      (fun n => (hnxt n (chain n)).2.2)
  change Q (bind (add x₀ e₀) (loopSem g k)) (bind (add y₀ e₀') (loopSem h l))
  rw [hL, hR]
  exact hconv e e' hψe

end RelOL.Generic

/-!
## Relational rules for bounded iteration and continuation recursion

These rules operate on arbitrary relational outcome assertions, including
distributional invariants. `quad_boundedRec` separates the base case from a
single recursive layer: a client proves that layer preserves a specification
for any continuations satisfying the previous index's specification. It does
not assume a property of an already completed recursive program.
-/

namespace RelOL.Generic

variable {M : Type u → Type v} [OutcomeModel M]
variable {α β γ δ : Type u}
open OutcomeModel

/-- Execute descending indexed transitions, ending in the identity kernel. -/
def boundedSteps (step : Nat → α → M α) : Nat → α → M α
  | 0 => pure
  | n + 1 => fun a => bind (step n a) (boundedSteps step n)

/-- Local preservation of an indexed assertion proves the whole bounded run. -/
theorem quad_boundedSteps (P : Nat → RAssn M α β)
    (k : Nat → α → M α) (l : Nat → β → M β)
    (hstep : ∀ n, quad (P (n + 1)) (k n) (l n) (P n)) (n : Nat) :
    quad (P n) (boundedSteps k n) (boundedSteps l n) (P 0) := by
  induction n with
  | zero => exact quad_skip (P 0)
  | succ n ih => exact quad_seq (hstep n) ih

/-- Invariant form of bounded iteration, derived through sequencing. -/
theorem quad_boundedSteps_invariant (P : RAssn M α β)
    (k : Nat → α → M α) (l : Nat → β → M β)
    (hstep : ∀ n, quad P (k n) (l n) P) (n : Nat) :
    quad P (boundedSteps k n) (boundedSteps l n) P :=
  quad_boundedSteps (fun _ => P) k l hstep n

/-- Unfold a continuation-based program for a finite number of layers. Each
layer may sequence, split, or branch before invoking its supplied continuation. -/
def boundedRec (base : α → M γ)
    (layer : Nat → (α → M γ) → α → M γ) : Nat → α → M γ
  | 0 => base
  | n + 1 => layer n (boundedRec base layer n)

/-- A relational bounded-recursion rule. The layer premise is parametric in
the recursive continuations and consumes their relational specification. -/
theorem quad_boundedRec (P : Nat → RAssn M α β) (Q : RAssn M γ δ)
    (baseF : α → M γ) (baseG : β → M δ)
    (layerF : Nat → (α → M γ) → α → M γ)
    (layerG : Nat → (β → M δ) → β → M δ)
    (hbase : quad (P 0) baseF baseG Q)
    (hlayer : ∀ n k l, quad (P n) k l Q →
      quad (P (n + 1)) (layerF n k) (layerG n l) Q) (n : Nat) :
    quad (P n) (boundedRec baseF layerF n) (boundedRec baseG layerG n) Q := by
  induction n with
  | zero => exact hbase
  | succ n ih => exact hlayer n _ _ ih

/-- The same rule consumes existing recursive definitions through their local
unfolding equations, avoiding a second implementation solely for verification. -/
theorem quad_recursion (P : Nat → RAssn M α β) (Q : RAssn M γ δ)
    (F : Nat → α → M γ) (G : Nat → β → M δ)
    (layerF : Nat → (α → M γ) → α → M γ)
    (layerG : Nat → (β → M δ) → β → M δ)
    (hF : ∀ n, F (n + 1) = layerF n (F n))
    (hG : ∀ n, G (n + 1) = layerG n (G n))
    (hbase : quad (P 0) (F 0) (G 0) Q)
    (hlayer : ∀ n k l, quad (P n) k l Q →
      quad (P (n + 1)) (layerF n k) (layerG n l) Q) (n : Nat) :
    quad (P n) (F n) (G n) Q := by
  induction n with
  | zero => exact hbase
  | succ n ih =>
    rw [hF n, hG n]
    exact hlayer n _ _ ih

/-- Indexed families retain the specification of each possible continuation
input. This permits one recursive layer to consume a variable amount of work,
while consulting earlier contracts at several different budgets or histories.
Both preconditions and postconditions may depend on the recursion index. The
layer premise remains parametric in arbitrary recursive continuations. -/
theorem quad_recursion_family {ι : Sort*}
    (P : Nat → ι → RAssn M α β) (Q : Nat → ι → RAssn M γ δ)
    (F : Nat → α → M γ) (G : Nat → β → M δ)
    (layerF : Nat → (α → M γ) → α → M γ)
    (layerG : Nat → (β → M δ) → β → M δ)
    (hF : ∀ n, F (n + 1) = layerF n (F n))
    (hG : ∀ n, G (n + 1) = layerG n (G n))
    (hbase : ∀ i, quad (P 0 i) (F 0) (G 0) (Q 0 i))
    (hlayer : ∀ n k l, (∀ i, quad (P n i) k l (Q n i)) →
      ∀ i, quad (P (n + 1) i) (layerF n k) (layerG n l) (Q (n + 1) i))
    (n : Nat) (i : ι) : quad (P n i) (F n) (G n) (Q n i) := by
  induction n generalizing i with
  | zero => exact hbase i
  | succ n ih =>
    rw [hF n, hG n]
    exact hlayer n _ _ ih i

/-- Indexed recursion from a shared starting state. Each recursive call supplies
its own evidence for the input condition. The recursive hypothesis gives the
postcondition directly at that state, even when the result types differ. -/
theorem quad_recursion_guarded (ok : Nat → α → Prop) (Q : Nat → α → RAssn M γ δ)
    (F : Nat → α → M γ) (G : Nat → α → M δ)
    (layerF : Nat → (α → M γ) → α → M γ)
    (layerG : Nat → (α → M δ) → α → M δ)
    (hF : ∀ n, F (n + 1) = layerF n (F n))
    (hG : ∀ n, G (n + 1) = layerG n (G n))
    (base : ∀ s, ok 0 s → Q 0 s (F 0 s) (G 0 s))
    (step : ∀ n k l, (∀ t, ok n t → Q n t (k t) (l t)) →
      ∀ s, ok (n + 1) s → Q (n + 1) s (layerF n k s) (layerG n l s))
    (n : Nat) (s : α) : quad (guardedInput (ok n s) s) (F n) (G n) (Q n s) :=
  quad_recursion_family (fun i t => guardedInput (ok i t) t) Q F G layerF layerG hF hG
    (fun t => quad_guardedInput_iff.mpr (base t))
    (fun i k l ih t => quad_guardedInput_iff.mpr
      (step i k l (fun u => quad_guardedInput_iff.mp (ih u)) t)) n s

end RelOL.Generic

/-!
## Weighted loop unfolding and support invariants

The shared loop construction specializes to scalar weights. Every supported
terminal outcome satisfies a preserved state invariant and the negated guard;
the argument needs neither positive summation nor a nontrivial scalar.
-/

namespace RelOL.Algebra.Weighted

variable {κ : Type v} [Semiring κ] [CompleteLattice κ]
variable [SummationSemiring.{u} κ] [OmegaSummationSemiring.{u} κ]
variable {α β σ τ : Type u}

open Generic (loopIter loopSem)

omit [CompleteLattice κ] [OmegaSummationSemiring κ] in
@[simp] theorem loopIter_zero (g : α → Prop) (k : α → Weight κ α) (s : α) :
    loopIter g k 0 s = 0 := rfl

omit [CompleteLattice κ] [OmegaSummationSemiring κ] in
theorem loopIter_succ_pos {g : α → Prop} {s : α} (hg : g s)
    (k : α → Weight κ α) (n : ℕ) :
    loopIter g k (n + 1) s = Weighted.bind (k s) (loopIter g k n) :=
  Generic.loopIter_succ_pos hg k n

omit [CompleteLattice κ] [OmegaSummationSemiring κ] in
theorem loopIter_succ_neg {g : α → Prop} {s : α} (hg : ¬ g s)
    (k : α → Weight κ α) (n : ℕ) : loopIter g k (n + 1) s = Weighted.pure s :=
  Generic.loopIter_succ_neg hg k n

theorem loopSem_pos {g : α → Prop} {s : α} (hg : g s) (k : α → Weight κ α) :
    loopSem g k s = Weighted.bind (k s) (loopSem g k) := Generic.loopSem_pos hg k

theorem loopSem_neg {g : α → Prop} {s : α} (hg : ¬ g s) (k : α → Weight κ α) :
    loopSem g k s = Weighted.pure s := Generic.loopSem_neg hg k

/-- A decreasing rank certifies a safe finite unrolling for a weighted loop.
Fuel counts guard tests, including the test that reports an exit. -/
theorem loopIter_eq_of_rank (g : α → Prop) (k : α → Weight κ α) (rank : α → ℕ)
    (decr : ∀ s, g s → ∀ t ∈ support (k s), rank t < rank s)
    (fuel : ℕ) (s : α) (enough : rank s < fuel) :
    loopIter g k fuel s = loopSem g k s := by
  induction fuel generalizing s with
  | zero => exact (Nat.not_lt_zero _ enough).elim
  | succ n ih =>
    by_cases hg : g s
    · rw [loopIter_succ_pos hg, loopSem_pos hg]
      exact bind_congr_on_support _ fun t ht =>
        ih t ((decr s hg t ht).trans_le (Nat.le_of_lt_succ enough))
    · rw [loopIter_succ_neg hg, loopSem_neg hg]

omit [CompleteLattice κ] [OmegaSummationSemiring κ] in
/-- One-way support preservation requires neither positivity nor a nontrivial scalar. -/
theorem loopIter_support_invariant (g : α → Prop) (k : α → Weight κ α) (P : α → Prop)
    (hbody : ∀ s, P s → g s → ∀ t ∈ support (k s), P t)
    (n : ℕ) (s : α) (hs : P s) (t : α)
    (ht : t ∈ support (loopIter g k n s)) : P t ∧ ¬ g t := by
  classical
  induction n generalizing s with
  | zero => exact (ht rfl).elim
  | succ n ih =>
      by_cases hg : g s
      · rw [loopIter_succ_pos hg] at ht
        obtain ⟨a, ha, hta⟩ := exists_support_of_bind_ne_zero (k s)
          (loopIter g k n) t ht
        exact ih a (hbody s hs hg a ha) hta
      · rw [loopIter_succ_neg hg] at ht
        have hts : t = s := by
          by_contra hne
          exact ht (by simp [Weighted.pure, hne])
        exact hts ▸ ⟨hs, hg⟩

omit [OmegaSummationSemiring κ] in
/-- A limit cannot add a supported outcome when every finite approximant is zero there. -/
theorem loopSem_support_invariant (g : α → Prop) (k : α → Weight κ α) (P : α → Prop)
    (hbody : ∀ s, P s → g s → ∀ t ∈ support (k s), P t)
    (s : α) (hs : P s) (t : α) (ht : t ∈ support (loopSem g k s)) :
    P t ∧ ¬ g t := by
  by_contra hout
  have hz : ∀ n, loopIter g k n s t = 0 := by
    intro n
    by_contra hn
    exact hout (loopIter_support_invariant g k P hbody n s hs t hn)
  exact ht (by simp only [Generic.loopSem, iSup_apply, hz, iSup_const])

omit [OmegaSummationSemiring κ] in
/-- A loop leaves no weight where its guard still holds. -/
theorem loopSem_apply_eq_zero_of_guard (g : α → Prop) (k : α → Weight κ α) (s : α)
    {t : α} (ht : g t) : loopSem g k s t = 0 := by
  by_contra h
  exact (loopSem_support_invariant g k (fun _ => True) (fun _ _ _ _ _ => trivial)
    s trivial t h).2 ht

end RelOL.Algebra.Weighted
