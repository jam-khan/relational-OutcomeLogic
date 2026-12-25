import Kuno.Sampling.Logic.Cost
import Kuno.Sampling.Rules.Draws

/-!
# Fusing bounded draws in a live frame

The first bound and the factor are parameters. The second bound is any
expression on the current live state, including the first answer. All code
below is in the sampling language. The proof uses the actual word operations.
-/

namespace Kuno.Sampling.Fusion
open Lang RelOL
open RelOL.Prob hiding Cmd
open scoped ENNReal

variable {w : Nat} {g : Shape} {L : Slots g} {n k : Nat}
  {x y r z : Slot g} {s t : State w g} {e : Expr w g}

/-- Two independent or dependent draws. -/
def separate (x y : Slot g) (n : Nat) (e : Expr w g) : Cmd w g :=
  .seq (.uniform x (.lit (.ofNat w n))) (.uniform y e)

/-- Independent case. Decode the two coordinates in place. -/
def pack (x y : Slot g) (n k : Nat) : Cmd w g :=
  .seq (.uniform x (.lit (.ofNat w (n * k))))
    (.op (.divRem x y (.slot x) (.lit (.ofNat w k))))

/-- The first division computes the cutoff remainder. The second division
executes only on complete blocks. The tail gets an independent draw. -/
def spend (y r z : Slot g) (k : Nat) (e : Expr w g) : Cmd w g :=
  let factor := Expr.lit (g := g) (.ofNat w k)
  .seq (.op (.divRem z y factor e))
    (.branch (.lt (.slot r) (.sub factor (.slot y)))
      (.op (.divRem z y (.slot r) e)) (.uniform y e))

/-- The residual rank in r is conditionally uniform given x. -/
def fuse (x y r z : Slot g) (n k : Nat) (e : Expr w g) : Cmd w g :=
  .seq (pack x r n k) (spend y r z k e)

/-- Update a private coordinate without consuming a further draw. -/
def write (s : State w g) (x : Slot g) (u : Word w) : State w g :=
  { s with store := s.store.put x u }

private theorem written (s : State w g) (x : Slot g) (v : Word w) :
    (Expr.slot x).eval (write s x v).store = v := by
  simp [Expr.eval, write, Store.put]

private theorem other (s : State w g) {x y : Slot g} (ne : x ≠ y) (v : Word w) :
    (Expr.slot y).eval (write s x v).store = (Expr.slot y).eval s.store := by
  simp [Expr.eval, write, Store.put, show x.val ≠ y.val from
    fun eq => ne (Fin.ext eq)]

private theorem divide {a b : Expr w g} (on : s.active = true)
    (pos : 0 < (b.eval s.store).toNat) :
    s.perform (.divRem x y a b) =
      write (write s x (a.eval s.store / b.eval s.store)) y (a.eval s.store % b.eval s.store) := by
  have ne : b.eval s.store ≠ 0 := fun eq => pos.ne' (congrArg BitVec.toNat eq)
  simp only [State.perform, on, ↓reduceIte, Op.eval, beq_eq_false_iff_ne.mpr ne, write]
  rfl

private theorem lit {i : Nat} (fit : i < 2 ^ w) :
    (BitVec.ofNat w i).toNat = i := Nat.mod_eq_of_lt fit

private theorem residue (u v : Word w) : u % v = BitVec.ofNat w (u.toNat % v.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [← BitVec.toNat_umod, lit (u % v).isLt]

/-- Word-level decoding of the rank bijection. -/
private theorem unpack (t : State w g) (x y : Slot g) (on : t.active = true)
    (hk : 0 < k) (fit : n * k < 2 ^ w) (i : Fin n) (j : Fin k) :
    (accept t x (finProdFinEquiv (i,j)).val).perform
        (.divRem x y (.slot x) (.lit (.ofNat w k))) =
      write (accept t x i.val) y (.ofNat w j.val) := by
  have fk := (Nat.le_mul_of_pos_left k (Fin.pos i)).trans_lt fit
  let a := finProdFinEquiv (i,j)
  let u := BitVec.ofNat w a.val
  have hu : u.toNat = a.val := lit (a.isLt.trans fit)
  have read : (Expr.slot x).eval (accept t x a.val).store = u := written t x u
  have idx := finProdFinEquiv.symm_apply_apply (i,j)
  have q : u / BitVec.ofNat w k = BitVec.ofNat w i.val := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_udiv, hu, lit fk, lit (i.isLt.trans
      ((Nat.le_mul_of_pos_right n hk).trans_lt fit))]
    exact congrArg (fun ab => ab.1.val) idx
  have rem : u % BitVec.ofNat w k = BitVec.ofNat w j.val := by
    rw [residue, hu, lit fk]
    exact congrArg (fun ab => BitVec.ofNat w ab.2.val) idx
  rw [divide (by exact on) (by change 0 < (BitVec.ofNat w k).toNat; rwa [lit fk]),
    read, Expr.eval, q, rem]
  simp [write, accept, Store.put]

/-- A direct calculation for a whole packed block, under any continuation. -/
theorem after_pack {X : Type} (f : State w g → Weight X) (on : t.active = true)
    (hn : 0 < n) (hk : 0 < k) (fit : n * k < 2 ^ w) :
    (pack x y n k).after t f =
      Weight.bind (Kuno.uniform n) fun i =>
        Weight.bind (Kuno.uniform k) fun j =>
          f (write (accept t x i.val) y (.ofNat w j.val)) := by
  rw [pack, Cmd.after_seq, Cmd.after_uniform _ on (by exact lit fit) (Nat.mul_pos hn hk),
    Draw.fuse (n := n) (m := k)]
  simp only [Cmd.after_op, unpack t x y on hk fit]

private noncomputable def see (L : Slots g) (s : State w g) :=
  (Weight.pure (LiveEq.view L s) :
    Weight ((Control w × Array (Array (Word w))) × ({i // i ∈ L} → Word w)))

/-- The pack edit preserves arbitrary surrounding memory and any additional
live slots. Hiding only the source cursor suffices. -/
theorem packed (x y : Slot g) (hn : 0 < n) (hk : 0 < k) (fit : n * k < 2 ^ w) :
    Relates (LiveEq L) (separate x y n (.lit (.ofNat w k))) (pack x y n k) (LiveEq L) := by
  apply Relates.ofView
  intro s t h
  cases on : s.active with
  | false =>
    rw [Cmd.run_stopped _ on, Cmd.run_stopped _ (h.active.symm.trans on), pushforward_pure,
      pushforward_pure, h.view_eq]
  | true =>
    have fn := (Nat.le_mul_of_pos_right n hk).trans_lt fit
    have fk := (Nat.le_mul_of_pos_left k hn).trans_lt fit
    change (separate x y n _).after s (see L) = (pack x y n k).after t (see L)
    rw [after_pack _ (h.active.symm.trans on) hn hk fit, separate, Cmd.after_seq,
      Cmd.after_uniform _ on (by exact lit fn) hn]
    apply congrArg (Weight.bind (Kuno.uniform n))
    funext i
    rw [Cmd.after_uniform _ (by exact on) (by exact lit fk) hk]
    apply congrArg (Weight.bind (Kuno.uniform k))
    funext j
    have xeq := (h.mono (Finset.erase_subset x L)).accept i.val
    have yeq := (xeq.mono (Finset.erase_subset y L)).accept j.val
    exact congrArg Weight.pure (LiveEq.view_eq (yeq.transport rfl rfl))

/-- The suffix may read the entire live frame. The old value of y and the
two scratch slots must not influence the second bound. -/
structure Safe (L : Slots g) (y r z : Slot g) (e : Expr w g) : Prop where
  rank : r ∉ L
  temp : z ∉ L
  keep : r ≠ y
  distinct : r ≠ z
  reads : (inputs e).toFinset ⊆ L.erase y

private theorem cutoff (safe : Safe L y r z e) (h : LiveEq (L.erase y) s t)
    (on : s.active = true) (hk : k < 2 ^ w) (j : Fin k)
    (pos : 0 < (e.eval s.store).toNat) :
    ∃ d, (write t r (.ofNat w j.val)).perform (.divRem z y (.lit (.ofNat w k)) e) = d ∧
      LiveEq (L.erase y) s d ∧ (Expr.slot r).eval d.store = .ofNat w j.val ∧
      ((Test.lt (.slot r) (.sub (.lit (.ofNat w k)) (.slot y))).holds d = true ↔
        j.val < k - k % (e.eval s.store).toNat) := by
  let v := e.eval s.store
  let a := BitVec.ofNat w k
  let b := BitVec.ofNat w j.val
  let u := write t r b
  let d := write (write u z (a / v)) y (a % v)
  have hidden (i : Slot g) (dead : i ∉ L) : i ∉ L.erase y :=
    fun hi => dead (Finset.erase_subset _ _ hi)
  have hu : LiveEq (L.erase y) s u := h.hide (hidden _ safe.rank) b
  have hd : LiveEq (L.erase y) s d :=
    (hu.hide (hidden _ safe.temp) (a / v)).hide (Finset.notMem_erase _ _) (a % v)
  have read : (Expr.slot r).eval d.store = b := by
    unfold d u
    rw [other _ safe.keep.symm, other _ safe.distinct.symm, written]
  have first : u.perform (.divRem z y (.lit a) e) = d := by
    have same := (hu.mono safe.reads).eval on
    rw [divide (hu.active.symm.trans on) (by rwa [← same]), ← same]
    rfl
  have value : (Expr.slot y).eval d.store = a % v := written _ _ _
  have guard : (Test.lt (.slot r) (.sub (.lit a) (.slot y))).holds d = true ↔
      j.val < k - k % v.toNat := by
    have le : a % v ≤ a := by
      rw [BitVec.le_def, BitVec.toNat_umod]
      exact Nat.mod_le _ _
    simp only [Test.holds, hd.active.symm.trans on, Bool.true_and, Test.eval, Expr.eval,
      show d.store.slot[r.val] = b from read, show d.store.slot[y.val] = a % v from value,
      BitVec.ult_iff_lt, BitVec.lt_def, BitVec.toNat_sub_of_le le, BitVec.toNat_umod,
      show a.toNat = k from lit hk, show b.toNat = j.val from lit (j.isLt.trans hk)]
  exact ⟨d, first, hd, read, guard⟩

private theorem after_spend (safe : Safe L y r z e) (h : LiveEq (L.erase y) s t)
    (on : s.active = true) (hk : k < 2 ^ w) (j : Fin k)
    (pos : 0 < (e.eval s.store).toNat) :
    (spend y r z k e).after (write t r (.ofNat w j.val)) (see L) =
      if j.val < k - k % (e.eval s.store).toNat then
        see L (accept s y (j.val % (e.eval s.store).toNat))
      else Weight.bind (Kuno.uniform (e.eval s.store).toNat)
        (fun i => see L (accept s y i.val)) := by
  obtain ⟨d, first, hd, read, guard⟩ := cutoff safe h on hk j pos
  let v := e.eval s.store
  let b := BitVec.ofNat w j.val
  have same := (hd.mono safe.reads).eval on
  rw [spend, Cmd.after_seq, Cmd.after_op, first]
  split
  next ok =>
    rw [Cmd.after_branch_yes _ (guard.mpr ok), Cmd.after_op,
      divide (hd.active.symm.trans on) (by rwa [← same]), ← same, read, residue,
      show b.toNat = j.val from lit (j.isLt.trans hk)]
    have step := (hd.hide (fun hz => safe.temp (Finset.erase_subset _ _ hz)) (b / v)).put
      (BitVec.ofNat w (j.val % v.toNat))
    exact congrArg Weight.pure (LiveEq.view_eq (step.transport rfl rfl)).symm
  next no =>
    rw [Cmd.after_branch_no _ (Bool.eq_false_iff.mpr (mt guard.mp no)),
      Cmd.after_uniform _ (hd.active.symm.trans on) (congrArg BitVec.toNat same.symm) pos]
    apply congrArg (Weight.bind _)
    funext i
    exact congrArg Weight.pure (hd.accept i.val).view_eq.symm

/-- A residual in a complete block returns its remainder. An incomplete
block carries no usable answer and starts an independent draw. -/
noncomputable def redeem (s : State w g) (y : Slot g) (m : Nat) (j : Fin k) :
    Weight (State w g) :=
  if j.val < k - k % m then Weight.pure (accept s y (j.val % m))
  else pushforward (fun i : Fin m => accept s y i.val) (Kuno.uniform m)

/-- The saved rank may have travelled through an arbitrary computation.
Only its value and the live inputs of the new request matter here. -/
theorem spend_saved (safe : Safe L y r z e) (h : LiveEq (L.erase y) s t)
    (on : s.active = true) (hk : k < 2 ^ w) (j : Fin k)
    (saved : t.store.slot[r.val] = .ofNat w j.val) (pos : 0 < (e.eval s.store).toNat) :
    Coupled (LiveEq L) (redeem s y (e.eval s.store).toNat j) ((spend y r z k e).run t) := by
  have fin := ne_top_of_le_ne_top ENNReal.one_ne_top ((spend y r z k e).subprob t)
  have read := after_spend safe h on hk j pos
  have old : write t r (.ofNat w j.val) = t := by
    rw [← saved]
    simp [write, Store.put, Vector.set_getElem_self]
  rw [old] at read
  have eq : pushforward (LiveEq.view L) (redeem s y (e.eval s.store).toNat j) =
      pushforward (LiveEq.view L) ((spend y r z k e).run t) := by
    change _ = (spend y r z k e).after t (see L)
    rw [read, redeem]
    split
    · exact pushforward_pure _ _
    · rw [pushforward_pushforward]
      rfl
  exact ((coupled_observe_iff _ _ fin).mpr eq).mono fun _ _ z => LiveEq.of_view z

private theorem tail_mean (m : Nat) (u : ℝ≥0∞) :
    Weight.expectation (Kuno.uniform k) (fun j => if j.val < k - k % m then 0 else u) =
      (k % m : Nat) / (k : ℝ≥0∞) * u := by
  let f (i : Nat) := (k : ℝ≥0∞)⁻¹ * (if i < k - k % m then 0 else u)
  rw [Weight.expectation, tsum_fintype]
  change ∑ j : Fin k, f j.val = _
  rw [Fin.sum_univ_eq_sum_range f]
  conv_lhs => arg 1; arg 1; rw [← Nat.sub_add_cancel (Nat.mod_le k m)]
  rw [Finset.sum_range_add]
  have zero : ∑ i ∈ Finset.range (k - k % m), f i = 0 :=
    Finset.sum_eq_zero fun i hi => by simp [f, Finset.mem_range.mp hi]
  rw [zero, zero_add]
  simp [f, nsmul_eq_mul, div_eq_mul_inv, mul_assoc]

/-- For each first answer, the second draw is charged exactly on the
incomplete block. This formula includes both rejection loops. -/
theorem fuse_words (x : Slot g) (on : s.active = true)
    (hn : 0 < n) (hk : 0 < k) (fit : n * k < 2 ^ w)
    (safe : Safe L y r z e)
    (pos : ∀ i : Fin n, 0 < (e.eval (accept s x i.val).store).toNat) :
    (fuse x y r z n k e).work s = drawWords w (n*k) +
      Weight.expectation (Kuno.uniform n) fun i =>
        let m := (e.eval (accept s x i.val).store).toNat
        (k % m : Nat) / (k : ℝ≥0∞) * drawWords w m := by
  have rank : (pack x r n k).work s = drawWords w (n*k) := by
    simp only [pack, Cmd.work, on, ↓reduceIte, Expr.eval, lit fit, Weight.expectation_const_zero,
      add_zero]
  rw [fuse, Cmd.work, rank]
  congr 1
  change (pack x r n k).after s (fun t (_ : Unit) => (spend y r z k e).work t) () = _
  rw [after_pack _ on hn hk fit, Weight.bind_apply]
  apply tsum_congr
  intro i
  dsimp only
  rw [← tail_mean, Weight.bind_apply, Weight.expectation]
  apply congrArg (Kuno.uniform n i * ·)
  apply tsum_congr
  intro j
  obtain ⟨d, first, hd, _, test⟩ := cutoff safe (LiveEq.refl _ _) (by exact on)
    ((Nat.le_mul_of_pos_left k hn).trans_lt fit) j (pos i)
  have active := hd.active.symm.trans (show (accept s x i.val).active = true from on)
  have same := (hd.mono safe.reads).eval (by exact on)
  simp only [spend, Cmd.work, Cmd.run, Cmd.interpret, sem_assign, Weight.expectation_pure,
    zero_add, first, test, active, ↓reduceIte, ← same]

/-- Cost of the two original draws, including the dependence of the
second bound on the accepted first value. -/
theorem separate_words (x y : Slot g) (e : Expr w g) (on : s.active = true)
    (hn : 0 < n) (fit : n < 2 ^ w) :
    (separate x y n e).work s = drawWords w n + Weight.expectation (Kuno.uniform n)
      (fun i => drawWords w (e.eval (accept s x i.val).store).toNat) := by
  rw [separate, Cmd.work, Cmd.run_uniform on, Expr.eval, lit fit, below, ite_eq_right hn.ne',
    Weight.expectation_pushforward]
  simp only [Cmd.work, on, ↓reduceIte, Expr.eval, lit fit,
    show ∀ i, (accept s x i).active = true from fun _ => on]

/-- Fuse two draws even when the second bound depends on the first answer.
Only reachable first answers need a positive second bound. -/
theorem dependentOn (P : State w g → Prop) (x : Slot g) (hn : 0 < n)
    (hk : 0 < k) (fit : n * k < 2 ^ w)
    (safe : Safe L y r z e)
    (pos : ∀ s : State w g, P s → s.active = true → ∀ i : Fin n,
      0 < (e.eval (accept s x i.val).store).toNat) :
    Relates (fun s t => LiveEq L s t ∧ P s) (separate x y n e) (fuse x y r z n k e)
      (LiveEq L) := by
  apply Relates.ofView
  rintro s t ⟨h, valid⟩
  cases on : s.active with
  | false =>
    rw [Cmd.run_stopped _ on, Cmd.run_stopped _ (h.active.symm.trans on), pushforward_pure,
      pushforward_pure, h.view_eq]
  | true =>
    have fn := (Nat.le_mul_of_pos_right n hk).trans_lt fit
    have fk := (Nat.le_mul_of_pos_left k hn).trans_lt fit
    change (separate x y n e).after s (see L) = (fuse x y r z n k e).after t (see L)
    rw [fuse, Cmd.after_seq, after_pack _ (h.active.symm.trans on) hn hk fit, separate,
      Cmd.after_seq, Cmd.after_uniform _ on (by exact lit fn) hn]
    apply congrArg (Weight.bind (Kuno.uniform n))
    funext i
    let a := accept s x i.val
    have xy := ((h.mono (Finset.erase_subset x L)).accept i.val).mono (Finset.erase_subset y L)
    rw [Cmd.after_uniform _ (by exact on) rfl (pos s valid on i)]
    simp only [after_spend safe xy (by exact on) fk _ (pos s valid on i)]
    exact (Draw.recycle hk (pos s valid on i) (fun u => see L (accept a y u))).symm

/-- An unguarded fusion must work on every active input. -/
theorem dependent (x : Slot g) (hn : 0 < n) (hk : 0 < k) (fit : n * k < 2 ^ w)
    (safe : Safe L y r z e)
    (pos : ∀ s : State w g, s.active = true → ∀ i : Fin n,
      0 < (e.eval (accept s x i.val).store).toNat) :
    separate x y n e ≃[L] fuse x y r z n k e :=
  .consequence (fun _ _ h => ⟨h, trivial⟩)
    (dependentOn (fun _ => True) x hn hk fit safe (fun s _ => pos s)) (fun _ _ h => h)

theorem successor_value (x : Slot g) (s : State w g) (hn : 0 < n)
    (fn : n < 2 ^ w) (i : Fin n) :
    ((Expr.add (.slot x) (.lit 1)).eval (accept s x i.val).store).toNat = i.val + 1 := by
  have inc : i.val + 1 < 2 ^ w := Nat.lt_of_le_of_lt i.isLt fn
  have one : 1 < 2 ^ w := lt_of_le_of_lt hn fn
  rw [Expr.eval, BitVec.toNat_add, Expr.eval, accept_value _ _ (i.isLt.trans fn), Expr.eval,
    show (1 : Word w).toNat = 1 from lit one, Nat.mod_eq_of_lt inc]

/-- A frequent dependent bound is the number of choices up to and including
the first answer. Its addition cannot wrap when the first bound fits. -/
theorem successor (x : Slot g) (hn : 0 < n) (hk : 0 < k) (fit : n * k < 2 ^ w)
    (safe : Safe L y r z (.add (.slot x) (.lit 1) : Expr w g)) :
    separate x y n (.add (.slot x) (.lit 1) : Expr w g) ≃[L]
      fuse x y r z n k (.add (.slot x) (.lit 1) : Expr w g) := by
  apply dependent x hn hk fit safe
  intro s _ i
  rw [successor_value x s hn ((Nat.le_mul_of_pos_right n hk).trans_lt fit)]
  exact Nat.succ_pos _

end Kuno.Sampling.Fusion

namespace Kuno.Sampling

/-- Match the command constructors before reducing any execution semantics.
The successor bound is automatic. Other expressions leave a positivity goal. -/
scoped macro "kuno_fuse" : tactic =>
  `(tactic|
    (first
       | with_reducible apply Fusion.successor
       | with_reducible apply Fusion.dependent
       | with_reducible_and_instances apply Fusion.packed
     all_goals first
       | assumption
       | exact of_decide_eq_true rfl
       | constructor <;> exact of_decide_eq_true rfl
       | skip))

end Kuno.Sampling
