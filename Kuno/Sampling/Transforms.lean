import Kuno.Sampling.Fusion

/-!
# Local transformations of sampling commands

The side conditions refer to the live outputs of the selected fragment.
In particular, a test, a faulting operation or a later loop visit may
prevent a draw from moving even when its destination is never returned.
-/

namespace Kuno.Sampling
open Lang RelOL
open RelOL.Prob hiding Cmd

variable {w : Nat} {g : Shape} {a b : Cmd w g} {L : Slots g}
  {x y : Slot g} {s t : State w g} {n k : Nat}

/-- A rule proved at equal inputs can start with the source's actual input
demand. A matching view supplies the intermediate coupling. -/
theorem Relates.fromSame (edit : ∀ s, Coupled (LiveEq L) (a.run s) (b.run s)) :
    Relates (LiveEq (a.liveIn L)) a b (LiveEq L) := by
  apply ofView
  intro s t h
  have left := frame a L s t h
  exact (coupled_eq_iff.mp (left.pushforward _ _ fun _ _ e => e.view_eq)).trans
    (coupled_eq_iff.mp ((edit t).pushforward _ _ fun _ _ e => e.view_eq))

namespace Transform

private theorem mix {f : Fin n → Weight (State w g)} {μ : Weight (State w g)}
    (hn : 0 < n) (h : ∀ i, Coupled (LiveEq L) (f i) μ) :
    Coupled (LiveEq L) (Weight.bind (Kuno.uniform n) f) μ := by
  refine (congrArg (Coupled (LiveEq L) (Weight.bind (Kuno.uniform n) f))
    (Draw.drop hn μ)) ▸ ?_
  exact (Coupled.refl _).bind _ _ fun i _ _ => h i

private theorem hidden (dead : x ∉ L) (s : State w g) (i : Nat) :
    LiveEq L (accept s x i) s :=
  ((LiveEq.refl L s).hide dead (.ofNat w i)).symm.transport rfl rfl

private theorem same (L : Slots g) (μ : Weight (State w g)) : Coupled (LiveEq L) μ μ :=
  (Coupled.refl μ).mono fun u _ eq => eq ▸ LiveEq.refl L u

/-- Eliminate a dead positive draw. A zero bound would have faulted. -/
theorem drop (x : Slot g) (v : Word w) (pos : 0 < v.toNat) (dead : x ∉ L) :
    Relates (LiveEq ((Cmd.uniform x (.lit v)).liveIn L)) (.uniform x (.lit v))
      (.op .skip) (LiveEq L) := by
  apply Relates.fromSame
  intro s
  cases on : s.active with
  | false =>
    rw [Cmd.run_stopped _ on, Cmd.run_stopped _ on]
    exact same _ _
  | true =>
    rw [Cmd.run_uniform on, Expr.eval, below, ite_eq_right pos.ne']
    have skip : (Cmd.op .skip).run s = Weight.pure s := by
      simp [Cmd.run, Cmd.interpret, State.perform, Op.eval]
    rw [skip, pushforward]
    exact mix pos fun i => Coupled.pure (hidden dead s i.val)

/-- Leave the draw on precisely the paths that can read it. -/
def arm (x : Slot g) (v : Word w) (c : Cmd w g) (L : Slots g) : Cmd w g :=
  if x ∈ c.liveIn L then .seq (.uniform x (.lit v)) c else c

private theorem arm_law (x : Slot g) (v : Word w) (pos : 0 < v.toNat)
    (c : Cmd w g) (L : Slots g) (s : State w g) :
    Coupled (LiveEq L) ((Cmd.uniform x (.lit v)).seq c |>.run s)
      ((arm x v c L).run s) := by
  unfold arm
  split
  · exact same _ _
  · rename_i dead
    have edit := ((drop x v pos dead).suffix c) s s (LiveEq.refl _ _)
    have skip : ((Cmd.op .skip).seq c).run s = c.run s := by
      simp [Cmd.run, Cmd.interpret, State.perform, Op.eval]
    rwa [skip] at edit

/-- Postpone a draw across a guard that cannot see it. An arm may return,
write a buffer, fault, or run a further randomized computation. -/
theorem delay (x : Slot g) (v : Word w) (pos : 0 < v.toNat)
    (p : Test w g) (fresh : x ∉ Demand.test p) (a b : Cmd w g) (L : Slots g) :
    let src := (Cmd.uniform x (.lit v)).seq (.branch p a b)
    Relates (LiveEq (src.liveIn L)) src
      (.branch p (arm x v a L) (arm x v b L)) (LiveEq L) := by
  intro src
  apply Relates.fromSame
  intro s
  cases on : s.active with
  | false =>
    rw [Cmd.run_stopped _ on, Cmd.run_stopped _ on]
    exact same _ _
  | true =>
    have sync (i : Fin v.toNat) : p.guard (accept s x i.val) ↔ p.guard s :=
      (hidden fresh s i.val).guard
    change Coupled _ ((Cmd.uniform x (.lit v)).after s (Cmd.branch p a b).run) _
    rw [Cmd.after_uniform (e := .lit v) (n := v.toNat) _ on rfl pos]
    by_cases test : p.guard s
    · have h := arm_law x v pos a L s
      change Coupled _ ((Cmd.uniform x (.lit v)).after s a.run) _ at h
      rw [Cmd.after_uniform (e := .lit v) (n := v.toNat) _ on rfl pos] at h
      simpa only [Cmd.run, Cmd.interpret, sem_ite_pos test,
        sem_ite_pos ((sync _).mpr test)] using h
    · have h := arm_law x v pos b L s
      change Coupled _ ((Cmd.uniform x (.lit v)).after s b.run) _ at h
      rw [Cmd.after_uniform (e := .lit v) (n := v.toNat) _ on rfl pos] at h
      simpa only [Cmd.run, Cmd.interpret, sem_ite_neg test,
        sem_ite_neg (mt (sync _).mp test)] using h

/-- Swap draws whose bounds are independent of the other destination.
The two input expressions may share any other state. -/
theorem swap (x y : Slot g) (ne : x ≠ y) (e f : Expr w g)
    (left : y ∉ inputs e) (right : x ∉ inputs f)
    (pos : ∀ s : Store w g, 0 < (e.eval s).toNat ∧ 0 < (f.eval s).toNat) (L : Slots g) :
    let src := (Cmd.uniform x e).seq (.uniform y f)
    Relates (LiveEq (src.liveIn L)) src
      (.seq (.uniform y f) (.uniform x e)) (LiveEq L) := by
  intro src
  apply Relates.fromSame
  intro s
  cases on : s.active with
  | false =>
    rw [Cmd.run_stopped _ on, Cmd.run_stopped _ on]
    exact same _ _
  | true =>
    suffices eq : src.run s = ((Cmd.uniform y f).seq (.uniform x e)).run s by
      rw [eq]
      exact same _ _
    change (Cmd.uniform x e).after s (Cmd.uniform y f).run =
      (Cmd.uniform y f).after s (Cmd.uniform x e).run
    rw [Cmd.after_uniform _ on rfl (pos s.store).1, Cmd.after_uniform _ on rfl (pos s.store).2]
    have active (u : Slot g) (i : Nat) : (accept s u i).active = true := on
    have fx (i : Nat) : f.eval (accept s x i).store = f.eval s.store := independent right _
    have ey (i : Nat) : e.eval (accept s y i).store = e.eval s.store := independent left _
    simp only [Cmd.run_uniform (active _ _), fx, ey]
    simp only [below, ite_eq_right (pos s.store).1.ne',
      ite_eq_right (pos s.store).2.ne', pushforward]
    rw [Draw.move]
    have diff : x.val ≠ y.val := fun h => ne (Fin.ext h)
    simp only [accept, Store.put, Vector.set_comm _ _ diff]

/-! ## Compressing weighted ticket trees -/

/-- Each original ticket in a block takes the same path as its compressed
index. Leaves may be arbitrary commands independent of the discarded rank. -/
structure Tree (x : Slot g) (k : Nat) (L : Slots g) (src : Cmd w g) where
  out : Cmd w g
  sound : ∀ (s : State w g) (i j : Nat), j < k → i * k + j < 2 ^ w →
    Coupled (LiveEq L) (src.run (accept s x (i * k + j))) (out.run (accept s x i))

private theorem aligned {i j v : Nat} (hk : 0 < k) (hj : j < k) (dv : k ∣ v) :
    i * k + j < v ↔ i < v / k := by
  have eq := Nat.div_mul_cancel dv
  constructor
  · intro h
    apply (Nat.mul_lt_mul_right hk).mp
    omega
  · intro h
    have le := Nat.mul_le_mul_right k h
    rw [Nat.succ_mul, eq] at le
    omega

private def Tree.branch {v : Word w} (hk : 0 < k) (dv : k ∣ v.toNat)
    (u : Tree x k L a) (z : Tree x k L b) :
    Tree x k L (.branch (.lt (.slot x) (.lit v)) a b) where
  out := .branch (.lt (.slot x) (.lit (.ofNat w (v.toNat / k)))) u.out z.out
  sound s i j hj fit := by
    have small : i < 2^w := lt_of_le_of_lt (Nat.le_mul_of_pos_right i hk) (by omega)
    have bound : v.toNat / k < 2^w := (Nat.div_le_self _ _).trans_lt v.isLt
    have sync : (Test.lt (.slot x) (.lit v)).guard (accept s x (i*k+j)) ↔
        (Test.lt (.slot x) (.lit (.ofNat w (v.toNat / k)))).guard (accept s x i) := by
      simp only [Test.guard, Test.holds, Bool.and_eq_true, Test.eval, Expr.eval,
        BitVec.ult_iff_lt, BitVec.lt_def, accept_value _ _ fit, accept_value _ _ small,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound, aligned hk hj dv]
      rfl
    by_cases h : (Test.lt (.slot x) (.lit v)).guard (accept s x (i*k+j))
    · rw [Cmd.run, Cmd.interpret, sem_ite_pos h, Cmd.run, Cmd.interpret, sem_ite_pos (sync.mp h)]
      exact u.sound s i j hj fit
    · rw [Cmd.run, Cmd.interpret, sem_ite_neg h, Cmd.run, Cmd.interpret,
        sem_ite_neg (mt sync.mpr h)]
      exact z.sound s i j hj fit

/-- Only scale comparisons of the selected ticket by aligned thresholds.
Stop descending as soon as the remaining subtree ignores that ticket. -/
def scale (x : Slot g) (hk : 0 < k) (L : Slots g) (a : Cmd w g) :
    Except String (Tree x k L a) :=
  if dead : x ∉ a.liveIn L then
    .ok ⟨a, fun s i j _ _ => Relates.frame a L _ _
      (((hidden dead s (i*k+j)).hide dead (.ofNat w i)).transport rfl rfl)⟩
  else match a with
    | .branch (.lt (.slot y) (.lit v)) u z => do
      if eq : y = x then
        if dv : k ∣ v.toNat then
          let yes ← scale x hk L u
          let no ← scale x hk L z
          return eq.symm ▸ Tree.branch hk dv yes no
        else throw s!"ticket threshold {v.toNat} is not divisible by {k}"
      else throw "expected a comparison on the selected ticket"
    | _ => .error "a leaf or suffix still observes the original ticket"

/-- The quotient of a uniform ticket selects a block uniformly. Dropping
its private offset preserves every caller observation at the cut. -/
theorem compress (v : Word w) (pos : 0 < v.toNat) (hk : 0 < k)
    (dv : k ∣ v.toNat) (tree : Tree x k L a) :
    let src := (Cmd.uniform x (.lit v)).seq a
    Relates (LiveEq (src.liveIn L)) src
      (.seq (.uniform x (.lit (.ofNat w (v.toNat / k)))) tree.out) (LiveEq L) := by
  intro src
  apply Relates.fromSame
  intro s
  cases on : s.active with
  | false =>
    rw [Cmd.run_stopped _ on, Cmd.run_stopped _ on]
    exact same _ _
  | true =>
    have eq := Nat.div_mul_cancel dv
    have hn : 0 < v.toNat / k := Nat.pos_of_ne_zero (by intro h; rw [h, zero_mul] at eq; omega)
    have fit : v.toNat / k < 2 ^ w := (Nat.div_le_self _ _).trans_lt v.isLt
    change Coupled _ ((Cmd.uniform x (.lit v)).after s a.run)
      ((Cmd.uniform x (.lit (.ofNat w (v.toNat / k)))).after s tree.out.run)
    rw [Cmd.after_uniform (e := .lit v) _ on eq.symm (Nat.mul_pos hn hk),
      Cmd.after_uniform (n := v.toNat / k) _ on (by exact Nat.mod_eq_of_lt fit) hn, Draw.fuse]
    apply (Coupled.refl _).bind
    rintro i _ rfl
    apply mix hk
    intro j
    have small := (finProdFinEquiv (i,j)).isLt.trans (eq.trans_lt v.isLt)
    simp only [finProdFinEquiv_apply_val, Nat.add_comm j.val, Nat.mul_comm k i.val] at small ⊢
    exact tree.sound s i.val j.val j.isLt small

/-! ## Arithmetic specialization -/

/-- Write the remainder before overwriting a possible in-place quotient.
Both operations read the original numerator. -/
def shift (q r : Slot g) (e : Expr w g) (d : Fin w) : Cmd w g :=
  .seq (.op (.set r (.mask e (.lit (.ofNat w (2^d.val - 1))))))
    (.op (.set q (.shr e d)))

/-- Specialize a power-of-two division in place, preserving both outputs. -/
theorem shift_correct (q r : Slot g) (e : Expr w g) (v : Word w) (d : Fin w)
    (power : v.toNat = 2 ^ d.val) (free : r ∉ inputs e) (ne : q ≠ r) (L : Slots g) :
    let src := Cmd.op (.divRem q r e (.lit v))
    Relates (LiveEq (src.liveIn L)) src (shift q r e d) (LiveEq L) := by
  intro src
  apply Relates.fromSame
  intro s
  suffices eq : src.run s = (shift q r e d).run s by rw [eq]; exact same _ _
  have fit : 2 ^ d.val < 2 ^ w := power.symm.trans_lt v.isLt
  have mask : 2 ^ d.val - 1 < 2 ^ w := by omega
  have nz : v ≠ 0 := by
    intro h
    have := power.symm.trans (congrArg BitVec.toNat h)
    exact (by positivity : 0 < (2:Nat)^d.val).ne' this
  have div (a : Word w) : a / v = a >>> d.val := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_udiv, power, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have rem (a : Word w) : a % v = a &&& BitVec.ofNat w (2^d.val - 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_umod, power, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt mask,
      Nat.and_two_pow_sub_one_eq_mod]
  have diff : q.val ≠ r.val := fun h => ne (Fin.ext h)
  cases on : s.active with
  | false => rw [Cmd.run_stopped _ on, Cmd.run_stopped _ on]
  | true =>
    have live (u : Word w) : ({s with store := s.store.put r u} : State w g).active = true := on
    simp only [src, shift, Cmd.run, Cmd.interpret, sem_seq, sem_assign, Weight.pure_bind,
      State.perform, on, ↓reduceIte, Op.eval, Expr.eval, beq_eq_false_iff_ne.mpr nz,
      Bool.false_eq_true, live, independent free, div, rem]
    simp only [Store.put, Vector.set_comm _ _ diff]

end Transform
end Kuno.Sampling
