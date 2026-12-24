import Kuno.Sampling.Notation
import Kuno.Sampling.Schedule
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Exact laws for named sampling programs

Exact laws retain the number of source draws. Optimizations that change it
are stated under a contract that specifies what the caller observes.
-/

namespace Kuno.Sampling.Examples
open Lang RelOL
open RelOL.Prob hiding Cmd
open scoped ENNReal

noncomputable section

/-- A running store with zeroed scalar slots and empty buffers. -/
def initial {w : Nat} {g : Shape} : Store w g :=
  { slot := Vector.replicate g.slots 0, mem := Vector.replicate g.buffers.length #[] }

private theorem two_draws {m n : Nat} {B : Type} (out : Fin m × Fin n → B) :
    pushforward out (Logic.flat _) =
      Weight.bind (Kuno.uniform m) fun i =>
        Weight.bind (Kuno.uniform n) fun j => Weight.pure (out (i,j)) := by
  rw [pushforward, Logic.flat_product, Draw.flat_fin, Draw.flat_fin]

/-! ## One draw and two independent draws -/

kuno sampler die given 4
  returns Face(Word)
where
  var x
  x ← uniform(6)
  return Face(x)

def face (i : Fin 6) : Result 4 := ⟨.done "Face" [.ofNat 4 i.val], #[], 1⟩

theorem die_law : die.law initial = pushforward face (Kuno.uniform 6) := by
  simp only [Program.law, die, Cmd.block, Cmd.done, Cmd.after_seq, Cmd.after_op]
  rw [Cmd.after_uniform _ (n := 6) (by rfl) (by rfl) (by decide)]
  rfl

theorem die_point (i : Fin 6) : die.law initial (face i) = (6 : ℝ≥0∞)⁻¹ := by
  rw [die_law, pushforward_point _ (f := face) (by unfold Function.Injective; decide)]
  norm_num [Kuno.uniform]

kuno sampler draws (a b : Word) given 64
  returns Pair(Word, Word)
  requests First(), Second(Word)
where
  var x y
  x ← uniform(a) or need First()
  y ← uniform(b) or need Second(x)
  return Pair(x, y)

def pairResult {w : Nat} (i j : Nat) : Result w :=
  ⟨.done "Pair" [.ofNat w i, .ofNat w j], #[], 2⟩

private theorem pair_inj {w i j k l : Nat} (hi : i < 2 ^ w) (hj : j < 2 ^ w)
    (hk : k < 2 ^ w) (hl : l < 2 ^ w)
    (h : pairResult (w := w) i j = pairResult k l) : i = k ∧ j = l := by
  simp only [pairResult, Result.mk.injEq, Control.done.injEq, List.cons.injEq,
    true_and, and_true] at h
  have a := congrArg BitVec.toNat h.1
  have b := congrArg BitVec.toNat h.2
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj,
    Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hl] at a b
  exact ⟨a,b⟩

def arguments (a b : Word 64) : Store 64 draws.shape := { slot := #v[a,b,0,0], mem := #v[] }

def pair {m n : Nat} (ij : Fin m × Fin n) : Result 64 := pairResult ij.1.val ij.2.val

/-- Independence holds for any two positive word bounds. No product fit
condition is needed to specify or execute two separate draws. -/
theorem draws_law (a b : Word 64) (ha : 0 < a.toNat) (hb : 0 < b.toNat) :
    draws.law (arguments a b) =
      pushforward pair (Logic.flat (Fin a.toNat × Fin b.toNat)) := by
  simp only [Program.law, draws, Cmd.block, Cmd.done, Cmd.after_seq, Cmd.after_op]
  rw [two_draws, Cmd.after_uniform _ (n := a.toNat) (by rfl) (by rfl) ha]
  apply congrArg (Weight.bind (Kuno.uniform a.toNat))
  funext i
  rw [Cmd.after_uniform _ (n := b.toNat) (by rfl) (by rfl) hb]
  rfl

/-- Each pair of legal answers has mass 1/(a·b), with the product in ℕ. -/
theorem draws_point (a b : Word 64) (ij : Fin a.toNat × Fin b.toNat) :
    draws.law (arguments a b) (pair ij) = ((a.toNat * b.toNat : Nat) : ℝ≥0∞)⁻¹ := by
  have inj : Function.Injective (pair (m := a.toNat) (n := b.toNat)) := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    obtain ⟨hi,hj⟩ := pair_inj (i.isLt.trans a.isLt) (j.isLt.trans b.isLt)
      (k.isLt.trans a.isLt) (l.isLt.trans b.isLt) h
    exact Prod.ext (Fin.ext hi) (Fin.ext hj)
  rw [draws_law a b (Fin.pos ij.1) (Fin.pos ij.2), pushforward_point _ inj]
  simp only [Logic.flat, Fintype.card_prod, Fintype.card_fin]

/-! ## Packing with a private second coordinate

After the first draw the reference has only x. The optimized program
already has both answers in a single rank. The middle boundary retains
the conditional law of that rank until division exposes both values.
-/

kuno sampler packed (a b : Word) given 64
  returns Pair(Word, Word)
  requests First(), Second(Word)
where
  var x y
  (x, y) := mulWide(a, b)
  x ← uniform(y) or need First()
  (x, y) := divRem(x, b)
  return Pair(x, y)

namespace Packing
open scoped Kuno.Lang.Slots

private abbrev S := State 64 draws.shape
private abbrev Code := Cmd 64 draws.shape
private def start (a b : Word 64) : S := { store := arguments a b }
private def product : Op 64 draws.shape := .mulWide i%2 i%3 v%0 v%1
private def decode : Op 64 draws.shape := .divRem i%2 i%3 v%2 v%1
private def reply : Op 64 draws.shape := .ret "Pair" [v%2, v%3]

variable {a b : Word 64}

private def rankState (a b : Word 64) (t : Fin (a.toNat * b.toNat)) : S :=
  accept ((start a b).perform product) i%2 t.val

/-- At fixed first answer i the packed rank is still uniform within block i. -/
private def saved (a b : Word 64) (hb : 0 < b.toNat) : Boundary (Fin a.toNat) S S where
  left i := Weight.pure (accept (start a b) i%2 i.val)
  right i := pushforward (fun j => rankState a b (finProdFinEquiv (i,j))) (Kuno.uniform b.toNat)
  left_prob _ := Weight.isProbability_pure _
  right_prob _ := by
    rw [Weight.IsProbability, mass_pushforward]
    exact uniform_prob hb

private def exits (a b : Word 64) : Boundary (Fin a.toNat × Fin b.toNat) S S :=
  .points
    (fun ij => (accept (accept (start a b) i%2 ij.1.val) i%3 ij.2.val).perform reply)
    (fun ij => ((rankState a b (finProdFinEquiv ij)).perform decode).perform reply)

private theorem first (ha : 0 < a.toNat) (hb : 0 < b.toNat) (fit : a.toNat * b.toNat < 2 ^ 64) :
    Refines (.fixed (start a b) (start a b))
      (Cmd.uniform i%2 v%0 (.need "First" []) : Code).run
      (Cmd.seq (.op product) (.uniform i%2 v%3 (.need "First" [])) : Code).run
      (saved a b hb) (fun _ => Kuno.uniform a.toNat) := by
  refine ⟨fun _ => (uniform_prob ha).isSubprob, fun _ => ?_, fun _ => ?_⟩
  · simp only [Boundary.fixed, Boundary.points, Weight.pure_bind]
    rw [Cmd.run_uniform (by rfl)]
    change below _ _ a.toNat = _
    rw [below, ite_eq_right ha.ne']
    rfl
  · let f := fun t => (Weight.pure (rankState a b t) : Weight S)
    have val : (Expr.eval ((start a b).perform product).store v%3).toNat = a.toNat * b.toNat :=
      Nat.mod_eq_of_lt fit
    simp only [Boundary.fixed, Boundary.points, Weight.pure_bind]
    change (Cmd.op product).after _ (Cmd.uniform i%2 v%3 (.need "First" []) : Code).run = _
    rw [Cmd.after_op, Cmd.run_uniform (by rfl), val, below, ite_eq_right (Nat.mul_pos ha hb).ne']
    change Weight.bind (Kuno.uniform (a.toNat * b.toNat)) f = _
    rw [Draw.fuse (n := a.toNat) (m := b.toNat)]
    rfl

private theorem second (a : Word 64) (hb : 0 < b.toNat) :
    Refines (saved a b hb)
      (Cmd.seq (.uniform i%3 v%1 (.need "Second" [v%2])) (.op reply) : Code).run
      (Cmd.seq (.op decode) (.op reply) : Code).run (exits a b)
      (fun i => pushforward (fun j => (i,j)) (Kuno.uniform b.toNat)) := by
  refine ⟨fun _ => ?_, fun i => ?_, fun i => ?_⟩
  · rw [Weight.IsSubprob, mass_pushforward]
    exact (uniform_prob hb).isSubprob
  · simp only [saved, Weight.pure_bind, bind_pushforward]
    change (Cmd.uniform i%3 v%1 (.need "Second" [v%2]) : Code).after _ (Cmd.op reply).run = _
    rw [Cmd.after_uniform _ (n := b.toNat) (by rfl) (by rfl) hb]
    rfl
  · simp only [saved, bind_pushforward, Cmd.run, Cmd.interpret, sem_seq, sem_assign,
      Weight.pure_bind]
    rfl

private def joint (a b : Word 64) : Weight (Fin a.toNat × Fin b.toNat) :=
  Weight.bind (Kuno.uniform a.toNat) fun i =>
    pushforward (fun j => (i,j)) (Kuno.uniform b.toNat)

private theorem certificate (ha : 0 < a.toNat) (hb : 0 < b.toNat)
    (fit : a.toNat * b.toNat < 2 ^ 64) :
    Refines (.fixed (start a b) (start a b)) draws.body.run packed.body.run
      (exits a b) (fun _ => joint a b) := by
  have proof := (first ha hb fit).seq (second a hb)
  -- The cut on the right follows the first two instructions of a right-associated block.
  refine ⟨proof.subprob, proof.left, fun u => Eq.trans ?_ (proof.right u)⟩
  simp only [Boundary.fixed, Boundary.points, Weight.pure_bind, packed, Cmd.block, Cmd.done,
    Cmd.run, Cmd.interpret, sem_seq, sem_assign]
  rfl

private theorem visible (hb : 0 < b.toNat) (fit : a.toNat * b.toNat < 2 ^ 64) :
    (exits a b).Agrees (fun s => s.result.closed) (fun t => t.result.closed) := by
  intro ij
  let t := finProdFinEquiv ij
  let z := BitVec.ofNat 64 t.val
  have hz : z.toNat = t.val := Nat.mod_eq_of_lt (t.isLt.trans fit)
  have coordinates := finProdFinEquiv.symm_apply_apply ij
  have x : z / b = BitVec.ofNat 64 ij.1.val := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_udiv, hz, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ij.1.isLt.trans a.isLt)]
    exact congrArg (fun p => p.1.val) coordinates
  have y : z % b = BitVec.ofNat 64 ij.2.val := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_umod, hz, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ij.2.isLt.trans b.isLt)]
    exact congrArg (fun p => p.2.val) coordinates
  have nz : (b == 0) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro eq
    exact hb.ne' (congrArg BitVec.toNat eq)
  let s := rankState a b t
  have decoded : s.perform decode =
      { s with store := (s.store.put i%2 (z / b)).put i%3 (z % b) } := by
    change ({ s with store := if b == 0 then { s.store with control := .fault .divideZero }
      else (s.store.put i%2 (z / b)).put i%3 (z % b) } : S) = _
    rw [nz]
    rfl
  simp only [exits, Boundary.points, pushforward_pure]
  rw [decoded, x, y]
  rfl

end Packing

/-- Packing saves a source draw while preserving the joint reply under fresh
input. The product must be representable as a positive word bound. -/
theorem packed_closed (a b : Word 64) (ha : 0 < a.toNat) (hb : 0 < b.toNat)
    (fit : a.toNat * b.toNat < 2 ^ 64) :
    (Sampling.Contract.closed (fun s => s = arguments a b)).Equivalent draws packed := by
  refine Sampling.Contract.Equivalent.ofRefines (Packing.certificate ha hb fit) ?_
    (Packing.visible hb fit)
  rintro _ rfl
  exact (Boundary.fixed (Packing.start a b) (Packing.start a b)).row ()

/-- The same certificate exposes different source draw counts at every legal input. -/
theorem packed_cursors (a b : Word 64) (ha : 0 < a.toNat) (hb : 0 < b.toNat)
    (fit : a.toNat * b.toNat < 2 ^ 64) :
    pushforward Result.cursor (draws.law (arguments a b)) = Weight.pure 2 ∧
    pushforward Result.cursor (packed.law (arguments a b)) = Weight.pure 1 := by
  have cert := Packing.certificate ha hb fit
  have total : Weight.IsProbability (Packing.joint a b) := by
    refine (uniform_prob ha).bind (fun i => ?_)
    rw [Weight.IsProbability, mass_pushforward]
    exact uniform_prob hb
  have left := cert.left ()
  have right := cert.right ()
  simp only [Boundary.fixed, Boundary.points, Weight.pure_bind] at left right
  change pushforward Result.cursor (pushforward State.result
      (draws.body.run (Packing.start a b))) = _ ∧
    pushforward Result.cursor (pushforward State.result
      (packed.body.run (Packing.start a b))) = _
  rw [left, right, pushforward_pushforward, pushforward_pushforward, pushforward_bind,
    pushforward_bind]
  have cursor (s : Packing.S) (o : Op 64 draws.shape) : (s.perform o).cursor = s.cursor := by
    unfold State.perform
    split <;> rfl
  simp only [Packing.exits, Boundary.points, pushforward_pure, State.result, cursor]
  exact ⟨Weight.bind_const_of_isProbability _ total (Weight.pure 2),
    Weight.bind_const_of_isProbability _ total (Weight.pure 1)⟩

/-! ## Conditional sampling and an input-dependent second bound -/

kuno sampler conditional given 4
  returns Skip(), Pick(Word)
where
  var x y
  x ← uniform(2)
  if x = 0 then return Skip()
  y ← uniform(2)
  return Pick(y)

def skipResult : Result 4 := ⟨.done "Skip" [], #[], 1⟩
def pick (j : Fin 2) : Result 4 := ⟨.done "Pick" [.ofNat 4 j.val], #[], 2⟩

/-- Only one branch consumes the second draw. -/
theorem conditional_law : conditional.law initial =
    Weight.bind (Kuno.uniform 2) fun i =>
      if i = 0 then Weight.pure skipResult else pushforward pick (Kuno.uniform 2) := by
  simp only [Program.law, conditional, Cmd.block, Cmd.done, Cmd.after_seq, Cmd.after_op]
  rw [Cmd.after_uniform _ (n := 2) (by rfl) (by rfl) (by decide)]
  apply congrArg (Weight.bind (Kuno.uniform 2))
  funext i
  fin_cases i
  · rw [Cmd.after_branch_yes _ (by rfl), Cmd.after_op, Cmd.after_stopped _ _ (by rfl)]
    rfl
  · rw [Cmd.after_branch_no _ (by rfl), Cmd.after_op,
      Cmd.after_uniform _ (n := 2) (by rfl) (by rfl) (by decide)]
    rfl

theorem conditional_skip : conditional.law initial skipResult = (2 : ℝ≥0∞)⁻¹ := by
  rw [conditional_law, Weight.bind_apply, tsum_eq_single 0]
  · simp [Kuno.uniform, Weight.pure_apply]
  · intro j ne
    simp [ne, pushforward, Weight.pure_apply, pick, skipResult]

theorem conditional_pick (j : Fin 2) : conditional.law initial (pick j) = (4 : ℝ≥0∞)⁻¹ := by
  rw [conditional_law, Weight.bind_apply, tsum_eq_single 1]
  · rw [ite_eq_right (by decide),
      pushforward_point _ (f := pick) (by unfold Function.Injective; decide),
      Kuno.uniform, Kuno.uniform, ← ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _))
        (Or.inl (ENNReal.natCast_ne_top _))]
    norm_num
  · intro i ne
    have eq : i = 0 := by omega
    simp [eq, Weight.pure_apply, pick, skipResult]

/-! ## When delaying a draw is visible -/

kuno sampler eager given 4
  returns Skip(), Pick(Word)
where
  var x y
  x ← uniform(2)
  y ← uniform(2)
  if x = 0 then return Skip()
  return Pick(y)

/-- Move the second draw into the path that returns a pick. -/
def delayed := eager.optimize [.find "pick" (.draw eager.slots.y), .delay "pick"]

theorem eager_law : eager.law initial =
    Weight.bind (Kuno.uniform 2) fun i =>
      if i = 0 then Weight.pure { skipResult with cursor := 2 }
      else pushforward pick (Kuno.uniform 2) := by
  simp only [Program.law, eager, Cmd.block, Cmd.done, Cmd.after_seq, Cmd.after_op]
  rw [Cmd.after_uniform _ (n := 2) (by rfl) (by rfl) (by decide)]
  apply congrArg (Weight.bind (Kuno.uniform 2))
  funext i
  rw [Cmd.after_uniform _ (n := 2) (by rfl) (by rfl) (by decide)]
  refine Eq.trans ?_ (Draw.delay (by decide : 0 < 2) (i = 0)
    (Weight.pure { skipResult with cursor := 2 }) (fun j => Weight.pure (pick j)))
  apply congrArg (Weight.bind (Kuno.uniform 2))
  funext j
  fin_cases i
  · rw [Cmd.after_branch_yes _ (by rfl), Cmd.after_op]
    rfl
  · rw [Cmd.after_branch_no _ (by rfl), Cmd.after_op]
    rfl

/-- Delaying the second draw preserves all visible exit fields and memory
when the caller hides the source draw count. -/
theorem delay_closed :
    (Sampling.Contract.closed (fun s => s = initial)).Equivalent eager conditional := by
  rintro _ rfl
  rw [eager_law, conditional_law, pushforward_bind, pushforward_bind]
  apply congrArg (Weight.bind (Kuno.uniform 2))
  funext i
  split
  · rw [pushforward_pure, pushforward_pure]
    rfl
  · rfl

private theorem eager_cursor :
    pushforward Result.cursor (eager.law initial) = Weight.pure 2 := by
  rw [eager_law, pushforward_bind, ← Weight.bind_const_of_isProbability _
    (uniform_prob (by decide : 0 < 2)) (Weight.pure (2 : Nat))]
  apply congrArg (Weight.bind (Kuno.uniform 2))
  funext i
  split
  · rw [pushforward_pure]
  · rw [pushforward_pushforward, pushforward]
    exact Weight.bind_const_of_isProbability _ (uniform_prob (by decide : 0 < 2))
      (Weight.pure (2 : Nat))

private theorem conditional_cursor :
    pushforward Result.cursor (conditional.law initial) =
      pushforward (fun i : Fin 2 => i.val + 1) (Kuno.uniform 2) := by
  rw [conditional_law, pushforward_bind]
  conv_rhs => unfold pushforward
  apply congrArg (Weight.bind (Kuno.uniform 2))
  funext i
  fin_cases i
  · rw [ite_eq_left (by rfl), pushforward_pure]
    rfl
  · rw [ite_eq_right (by decide), pushforward_pushforward, pushforward]
    exact Weight.bind_const_of_isProbability _ (uniform_prob (by decide : 0 < 2))
      (Weight.pure (2 : Nat))

/-- A caller observing the number of draws can distinguish the programs. -/
theorem delay_counting :
    ¬ (Sampling.Contract.counting (fun s => s = initial)).Equivalent eager conditional := by
  intro h
  have eq := h initial rfl
  change pushforward id _ = pushforward id _ at eq
  simp only [pushforward, id_eq, Weight.bind_pure] at eq
  have cursor := congrArg (pushforward Result.cursor) eq
  rw [eager_cursor, conditional_cursor] at cursor
  have impossible := congrFun cursor 1
  norm_num [pushforward, Weight.bind_apply, tsum_fintype, Fin.sum_univ_two,
    Weight.pure_apply, Kuno.uniform] at impossible
  exact (ENNReal.inv_ne_zero.mpr (by simp)) impossible.symm

/-- Both samplers terminate with mass one. Expected source draws fall from
2 to 3/2. This calculation makes no claim about physical word consumption. -/
theorem delay_cost :
    Weight.IsProbability (eager.law initial) ∧ Weight.IsProbability (conditional.law initial) ∧
      eager.expectedDraws initial = 2 ∧ conditional.expectedDraws initial = 3 / 2 := by
  obtain ⟨total, cost⟩ := exitWords_of_cursor eager_cursor
  refine ⟨total, ?_, by simpa [Program.expectedDraws, exitWords] using cost, ?_⟩
  · rw [Weight.IsProbability, ← mass_pushforward Result.cursor, conditional_cursor,
      mass_pushforward]
    exact uniform_prob (by decide)
  · unfold Program.expectedDraws
    rw [← Weight.expectation_pushforward Result.cursor _ (fun n => (n : ℝ≥0∞)),
      conditional_cursor, Weight.expectation_pushforward, Weight.expectation,
      tsum_fintype, Fin.sum_univ_two]
    norm_num [Kuno.uniform, div_eq_mul_inv, mul_comm]
    rw [mul_comm _ (3 : ℝ≥0∞), show (3 : ℝ≥0∞) = 1 + 2 by norm_num, add_mul, one_mul]

/-! ## Dependent draws -/

kuno sampler dependent given 4
  returns Pair(Word, Word)
  scratch 2
where
  var x y
  x ← uniform(3)
  y ← uniform(x + 1)
  return Pair(x, y)

theorem dependent_law : dependent.law initial =
    Weight.bind (Kuno.uniform 3) fun i =>
      pushforward (fun j : Fin (i.val + 1) => pairResult i.val j.val)
        (Kuno.uniform (i.val + 1)) := by
  simp only [Program.law, dependent, Cmd.block, Cmd.done, Cmd.after_seq, Cmd.after_op]
  rw [Cmd.after_uniform _ (n := 3) (by rfl) (by rfl) (by decide)]
  apply congrArg (Weight.bind (Kuno.uniform 3))
  funext i
  rw [Cmd.after_uniform _ (n := i.val + 1) (by rfl) (by fin_cases i <;> rfl) (Nat.succ_pos _)]
  rfl

/-- The six reachable pairs have different weights. For instance
`(0,0)` has mass 1/3 and `(2,0)` has mass 1/9. -/
theorem dependent_point (i : Fin 3) (j : Fin (i.val + 1)) :
    dependent.law initial (pairResult i.val j.val) =
      (3 : ℝ≥0∞)⁻¹ * ((i.val + 1 : Nat) : ℝ≥0∞)⁻¹ := by
  rw [dependent_law, Weight.bind_apply, tsum_eq_single i]
  · have inj : Function.Injective (fun y : Fin (i.val + 1) => pairResult (w := 4) i.val y.val) := by
      intro a b h
      exact Fin.ext (pair_inj (by omega) (by omega) (by omega) (by omega) h).2
    rw [pushforward_point _ inj j]
    norm_num [Kuno.uniform]
  · intro a ne
    rw [pushforward, Weight.bind_apply]
    have diff (b : Fin (a.val + 1)) : pairResult (w := 4) i.val j.val ≠ pairResult a.val b.val := by
      intro h
      exact ne (Fin.ext (pair_inj (by omega) (by omega) (by omega) (by omega) h).1.symm)
    simp [Weight.pure_apply, diff]

/-- The same script can focus on a pair inside a larger sampler. -/
def fusePair {g : Shape} (x : Slot g) (k : Nat) : Schedule.Script g :=
  [.find "pair" (.draw x), .fuse "pair" k]

def pairPlan := dependent.optimize (fusePair dependent.slots.x 5)

def fused := pairPlan.target

section
open scoped Kuno.Lang.Slots
variable {w : Nat}

private abbrev secondBound : Expr w dependent.shape := .add v%0 (.lit 1)
private def finishPair : Cmd w dependent.shape := .done "Pair" [v%0, v%1]

private theorem validPair {n : Nat} (hn : 0 < n) (fit : n < 2 ^ w)
    (tail : Cmd w dependent.shape) (ready : tail.check [i%0] = some none) :
    (Cmd.seq (.uniform i%0 (.lit (.ofNat w n))) tail).valid = true := by
  have hw : 0 < w := by
    cases w
    · simp at fit
      omega
    · exact Nat.succ_pos _
  have nz : (BitVec.ofNat w n) ≠ 0 := by
    intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit] at this
    exact hn.ne' this
  have start : (Cmd.uniform (g := dependent.shape) i%0 (.lit (.ofNat w n))).check [] =
      some (some [i%0]) :=
    Cmd.check_uniform_iff.mpr ⟨fun h => nz (Expr.lit.inj h), by simp [inputs], trivial, rfl⟩
  rw [Cmd.valid, Cmd.check, Bool.and_eq_true]
  refine ⟨by simpa using hw, ?_⟩
  change (Checker.seq _ tail.check [] == some none) = true
  rw [Checker.seq, start]
  change (tail.check [i%0] == some none) = true
  rw [ready]
  rfl

/-- Two draws in a checked word frame at any width. -/
def dependentWith (n : Nat) (hn : 0 < n) (fit : n < 2 ^ w) : Program w dependent.shape where
  body := (Fusion.separate i%0 i%1 n secondBound).append finishPair
  checked := validPair hn fit (.seq (.uniform i%1 secondBound) finishPair) rfl

/-- Fuse with any positive factor whose product fits the word. -/
def fusedWith (n k : Nat) (hn : 0 < n) (hk : 0 < k) (fit : n * k < 2 ^ w) :
    Program w dependent.shape where
  body := (Fusion.fuse i%0 i%1 i%2 i%3 n k secondBound).append finishPair
  checked := by
    unfold Fusion.fuse Fusion.pack
    simp only [Cmd.append]
    apply validPair (Nat.mul_pos hn hk) fit
    rfl

/-- The factor affects the draw schedule and preserves the dependent pair law. -/
theorem fusedWith_closed (n k : Nat) (hn : 0 < n) (hk : 0 < k) (fit : n * k < 2 ^ w) :
    (Sampling.Contract.closed (fun _ => True)).Equivalent
      (dependentWith n hn ((Nat.le_mul_of_pos_right n hk).trans_lt fit))
      (fusedWith n k hn hk fit) := by
  let L : Slots dependent.shape := {i%0, i%1}
  have edit : Fusion.separate i%0 i%1 n (secondBound (w := w)) ≃[L]
      Fusion.fuse i%0 i%1 i%2 i%3 n k secondBound := by kuno_fuse
  have tail : finishPair (w := w) ≃[L] finishPair := by kuno_frame
  exact Relates.closed (L := L) (edit.append tail)

/-- Expected physical words for the reference at any legal first bound. -/
theorem dependentWith_words (n : Nat) (hn : 0 < n) (fit : n < 2 ^ w) :
    (dependentWith n hn fit).words initial = drawWords w n +
      Weight.expectation (Kuno.uniform n) fun i => drawWords w (i.val + 1) := by
  rw [Program.words, dependentWith, Cmd.work_append,
    Fusion.separate_words _ _ _ (by rfl) hn fit,
    show (finishPair (w := w)).work = fun _ => 0 from rfl,
    Weight.expectation_const_zero, add_zero]
  simp only [secondBound, Fusion.successor_value _ _ hn fit]

/-- Every legal fusion factor has a cost certificate. Its effect on the
first rejection rate can outweigh a smaller fallback probability. -/
theorem fusedWith_words (n k : Nat) (hn : 0 < n) (hk : 0 < k) (fit : n * k < 2 ^ w) :
    (fusedWith n k hn hk fit).words initial = drawWords w (n*k) +
      Weight.expectation (Kuno.uniform n) fun i =>
        (k % (i.val + 1) : Nat) / (k : ℝ≥0∞) * drawWords w (i.val + 1) := by
  have safe : Fusion.Safe ({i%0, i%1} : Slots dependent.shape) i%1 i%2 i%3
      (secondBound (w := w)) := by constructor <;> exact of_decide_eq_true rfl
  have fn := (Nat.le_mul_of_pos_right n hk).trans_lt fit
  rw [Program.words, fusedWith, Cmd.work_append, Fusion.fuse_words _ (by rfl) hn hk fit safe
    (by intro i; rw [secondBound, Fusion.successor_value _ _ hn fn]; exact Nat.succ_pos _),
    show (finishPair (w := w)).work = fun _ => 0 from rfl,
    Weight.expectation_const_zero, add_zero]
  simp only [secondBound, Fusion.successor_value _ _ hn fn]

end

/-- Distributional correctness is supplied by the script. -/
theorem fused_closed :
    (Sampling.Contract.closed (fun _ => True)).Equivalent dependent fused :=
  pairPlan.correct

/-- Both 64-bit plans start from the same reference. Six fits at this width. -/
def pair64 := dependentWith (w := 64) 3 (by decide) (by decide)

def five := pair64.optimize (fusePair dependent.slots.x 5)
def six := pair64.optimize (fusePair dependent.slots.x 6)

local macro "pair_cost" : tactic =>
  `(tactic|
    (have diff : (16 : ℝ≥0∞) - 1 = 15 := by
       exact ENNReal.sub_eq_of_eq_add (by simp) (by norm_num)
     norm_num [Weight.expectation, tsum_fintype, Fin.sum_univ_succ, Kuno.uniform, drawWords, diff]
     apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
     simp (disch := finiteness) [ENNReal.toReal_add]
     norm_num))

/-- Expected reads for the original pair with independent four-bit words. -/
theorem dependent_words : dependent.words initial = 94 / 45 := by
  rw [show dependent = dependentWith (w := 4) 3 (by decide) (by decide) from rfl,
    dependentWith_words]
  pair_cost

/-- Expected reads for the same pair after factor-five fusion. -/
theorem fused_words : fused.words initial = 287 / 225 := by
  rw [show fused = fusedWith (w := 4) 3 5 (by decide) (by decide) (by decide) from rfl,
    fusedWith_words]
  pair_cost

/-- The factor-five schedule saves 61/75 of a four-bit word on average. -/
theorem pair_saves : pairPlan.Saves (fun t => t = initial) (61 / 75) := by
  constructor
  · exact fun t _ => dependent.probability (by repeat' constructor) t
  · rintro _ rfl
    rw [dependent_words]
    finiteness
  · rintro _ rfl
    change fused.words initial + _ ≤ _
    rw [dependent_words, fused_words]
    apply le_of_eq
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    simp (disch := finiteness) [ENNReal.toReal_add]
    norm_num

/-- The optimized word entry saves exactly 61/75 of a four-bit word
on average. The contract hides the counter and uses independent refill. -/
theorem fused_improves :
    Logic.Improves (Sampling.Contract.closed (fun t => Lowering.trim t = initial)).freshOnly
      (dependent.lower (some "Empty")).body (fused.lower (some "Empty")).body (61 / 75) :=
  pair_saves.lower (dependent.lower_ok (some "Empty")) (fused.lower_ok (some "Empty"))

/-! ## Replacing a draw inside an adaptive loop

Both calls return the number of committed pairs. The caller also receives
the entire buffer, including the old suffix after an early stop.
-/

kuno sampler collectPairs (enabled : Word) (xs : RWBuffer) given 4
  returns Count(Word)
  scratch 2
where
  var i live x y
  i := 0
  live := 1
  if enabled != 0 then
    while i < len(xs) && live = 1 do
      x ← uniform(3)
      y ← uniform(x + 1)
      xs[i] := x + x + x + y
      i := i + 1
      if y = 0 then live := 0
  return Count(i)

/-- The scheduler discovers the enclosing branch, loop invariant, live
buffer index and available scratch slots from the source. -/
def collectPlan := collectPairs.optimize (fusePair collectPairs.slots.x 5)

def collectFused := collectPlan.target

/-- Bind the loop before changing its body. The cursor survives fusion,
so grouping duplicates the new body and rechecks the sampled stop flag. -/
def collectGrouped := collectPairs.optimize
  ([.find "visits" .loop] ++ fusePair collectPairs.slots.x 5 ++ [.group "visits"])

/-- Save a rank in [0,5) across the dependent second draw, the store and
the stop decision. On another visit only ranks 3 and 4 need a new x. -/
def collectCached := collectPairs.optimize [.find "visits" .loop, .recycle "visits" 5]

namespace Batch
open scoped Kuno.Lang.Slots

abbrev Code := Cmd 4 collectPairs.shape

def live : Slots collectPairs.shape := {i%0, i%1, i%2, i%3, i%4}

abbrev reference : Code := Fusion.separate i%3 i%4 3 (.add v%3 (.lit 1))
abbrev optimized (k : Nat) : Code := Fusion.fuse i%3 i%4 i%5 i%6 3 k (.add v%3 (.lit 1))

/-- One visit preserves both answers, the counter, flag, and all memory. -/
theorem optimize (k : Nat) (hk : 0 < k) (fit : 3 * k < 2 ^ 4) :
    reference ≃[live] optimized k := by
  kuno_fuse

end Batch

/-- The named programs agree on the joint law of control and all memory
for every initial store. The number of source requests is private. -/
theorem collect_closed :
    (Sampling.Contract.closed (fun _ => True)).Equivalent collectPairs collectFused :=
  collectPlan.correct

/-! ## Caching across buffer writes

Stop after the first zero or when the output buffer fills. Neither the number
of visits nor the number of unconsumed cached bits is known at entry.
-/

kuno sampler bitRun (xs : RWBuffer) given 64 returns Count(Word) scratch 2 where
  var i x
  i := 0
  x := 1
  while i < len(xs) && x = 1 do
    x ← uniform(2)
    xs[i] := x
    i := i + 1
  return Count(i)

/-- One word supplies up to two visits, including the sampled stop bit. -/
def twoBits := bitRun.optimize [.find "loop" .loop, .batch "loop"]

/-- The second pass caches an entire two-bit ticket. -/
def fourBits := bitRun.optimize [.find "loop" .loop, .batch "loop", .batch "loop"]

section
open scoped Kuno.Lang.Slots

private def bitGuard : Test 64 bitRun.shape := .both (.lt v%0 (.len i%0)) (.eq v%1 (.lit 1))

private def writeBit : Cmd 64 bitRun.shape :=
  .seq (.op (.store i%0 v%0 v%1)) (.op (.set i%0 (.add v%0 (.lit 1))))

private def bitLoop (a : Cmd 64 bitRun.shape) : Cmd 64 bitRun.shape :=
  .block [.op (.set i%0 (.lit 0)), .op (.set i%1 (.lit 1)), .loop bitGuard a, .done "Count" [v%0]]

private def startBits (s : Store 64 bitRun.shape) :=
  (({store := s} : State 64 bitRun.shape).perform (.set i%0 (.lit 0))).perform (.set i%1 (.lit 1))

private theorem setup_bits (s : Store 64 bitRun.shape) (a : Cmd 64 bitRun.shape) :
    (bitLoop a).work {store := s} = (Cmd.loop bitGuard a).work (startBits s) := by
  simp only [bitLoop, Cmd.block, Cmd.done, Cmd.work, Cmd.run, Cmd.interpret, sem_assign,
    Weight.expectation_pure, zero_add, Weight.expectation_const_zero, add_zero, startBits]

private theorem bit_price : drawWords 64 2 = 1 := by
  norm_num [drawWords]
  exact ENNReal.div_self (by norm_num) (by finiteness)

/-- For every input buffer the generated pair loop costs at most half the
source's expected words plus half a word for an unmatched last visit. -/
theorem bitRun_words (s : Store 64 bitRun.shape) :
    2 * twoBits.target.words s ≤ bitRun.words s + 1 := by
  have safe : Prefetch.Safe bitGuard i%1 i%2 writeBit {i%0, i%1} := by constructor <;> decide
  have free : ∀ t, writeBit.work t = 0 := by simp [writeBit, Cmd.work]
  have price : drawWords 64 4 ≤ drawWords 64 2 := by norm_num [drawWords]
  change 2 * (bitLoop (Prefetch.batch bitGuard i%1 i%2 2 writeBit)).work {store := s} ≤
    (bitLoop (Prefetch.visit i%1 2 writeBit)).work {store := s} + 1
  rw [setup_bits, setup_bits, ← bit_price]
  exact Prefetch.work (v := 2) safe (by decide) (by decide) free price _

private def writePair : Cmd 64 bitRun.shape := .seq (.op (.divRem i%1 i%2 v%1 (.lit 2)))
  (.seq writeBit (.branch bitGuard (.seq (.op (.set i%1 v%2)) writeBit) (.op .skip)))

/-- Batching the already scheduled program again pays at most three
unused visits, independently of the size and contents of the buffer. -/
theorem fourBits_words (s : Store 64 bitRun.shape) :
    4 * fourBits.target.words s ≤ bitRun.words s + 3 := by
  have safe : Prefetch.Safe bitGuard i%1 i%3 writePair {i%0, i%1} := by constructor <;> decide
  have free : ∀ t, writePair.work t = 0 := by
    have zero : writeBit.work = fun _ => 0 := by funext t; simp [writeBit, Cmd.work]
    simp [writePair, Cmd.work, zero]
  have price : drawWords 64 16 ≤ drawWords 64 4 := by norm_num [drawWords]
  have half : 2 * fourBits.target.words s ≤ twoBits.target.words s + 1 := by
    rw [Program.words, Program.words,
      show fourBits.target.body = bitLoop (Prefetch.batch bitGuard i%1 i%3 4 writePair)
        by decide +kernel,
      show twoBits.target.body = bitLoop (Prefetch.visit i%1 4 writePair) by decide +kernel,
      setup_bits, setup_bits, show (1 : ℝ≥0∞) = drawWords 64 4 by
      rw [← bit_price]; norm_num [drawWords]]
    exact Prefetch.work (v := 4) safe (by decide) (by decide) free price _
  rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, mul_assoc]
  refine (mul_le_mul_right half 2).trans ?_
  rw [mul_add, mul_one, show (3 : ℝ≥0∞) = 1 + 2 by norm_num, ← add_assoc]
  exact add_le_add (bitRun_words s) le_rfl

-- The continuation bit alone pays for the source loop. A full buffer
-- can only stop it earlier, and writing a bit never changes its value.
private theorem bit_budget (s : Store 64 bitRun.shape) :
    Weight.IsProbability (bitRun.law s) ∧ bitRun.words s ≤ 2 := by
  let visit := Prefetch.visit (g := bitRun.shape) i%1 2 writeBit
  let V := fun t : State 64 bitRun.shape => if t.store.slot[1] = 1 then (2 : ℝ≥0∞) else 0
  have bound (t) : V t ≤ 2 := by unfold V; split <;> simp
  have keep (t) : Weight.expectation (writeBit.run t) V = V t := by
    have inc (u : State 64 bitRun.shape) :
        V (u.perform (.set i%0 (.add v%0 (.lit 1)))) = V u := by
      unfold State.perform
      split <;> simp [V, Op.eval, Store.put]
    simp only [writeBit, Cmd.run, Cmd.interpret, sem_seq, sem_assign, Weight.pure_bind,
      Weight.expectation_pure, inc]
    unfold State.perform
    split
    · simp only [Op.eval]
      split
      · rfl
      · split <;> rfl
    · rfl
  have step (t) (on : bitGuard.guard t) :
      1 + Weight.expectation (visit.run t) V ≤ V t := by
    simp only [bitGuard, Test.guard, Test.holds, Bool.and_eq_true, Test.eval,
      Expr.eval, beq_iff_eq] at on
    have live : V t = 2 := ite_eq_left on.2.2
    have roll : visit.run t = Weight.bind (Kuno.uniform 2)
        (fun i => writeBit.run (accept t i%1 i.val)) :=
      Cmd.after_uniform (x := i%1) (e := .lit 2) (k := .unspecified) writeBit.run
        on.1 rfl (by decide)
    rw [live, roll, Weight.expectation_bind]
    simp only [keep]
    rw [Weight.expectation, tsum_fintype, Fin.sum_univ_two]
    norm_num [V, accept, Store.put, Kuno.uniform]
    rw [ENNReal.inv_mul_cancel (by norm_num) (by simp)]
    norm_num
  have ok : visit.LoopFree := by repeat' constructor
  constructor
  · have total (t) : Weight.IsProbability ((Cmd.loop bitGuard visit).run t) :=
      loopSem_probability_of_potential _ _ ok.probability V step t
        (ne_top_of_le_ne_top (by norm_num) (bound t))
    simp only [Program.law, bitRun, Cmd.block, Cmd.done, Cmd.after_seq, Cmd.after_op]
    exact (total _).bind fun _ => Weight.isProbability_pure _
  · change (bitLoop visit).work {store := s} ≤ 2
    rw [setup_bits, Cmd.work]
    refine (costSem_le_of_potential _ _ _ _ V ?_ (fun _ _ => zero_le) _).trans (bound _)
    intro t on
    have one : visit.work t = 1 := by
      have live := (Bool.and_eq_true _ _ |>.mp on).1
      have zero : writeBit.work = fun _ => 0 := by funext u; simp [writeBit, Cmd.work]
      simp only [visit, Prefetch.visit, Cmd.work, live, ↓reduceIte, Expr.eval, zero,
        Weight.expectation_const_zero, add_zero]
      exact bit_price
    rw [one]
    exact step t on

/-- Both lowered entries terminate almost surely under fresh refill. The
four-bit bound applies to the actual word cursor and has a finite baseline. -/
theorem fourBits_lower (t : Store 64 (Lowering.frame bitRun.shape (some "Empty"))) :
    let a := freshLaw (bitRun.lower (some "Empty")).body t
    let b := freshLaw (fourBits.target.lower (some "Empty")).body t
    Weight.IsProbability a ∧ Weight.IsProbability b ∧ exitWords a ≤ 2 ∧
      4 * exitWords b ≤ exitWords a + 3 := by
  intro a b
  obtain ⟨prob, cost⟩ := bit_budget (Lowering.trim t)
  have target : Weight.IsProbability (fourBits.target.law (Lowering.trim t)) := by
    have law := congrArg Weight.mass (fourBits.correct (Lowering.trim t) trivial)
    rw [mass_pushforward, mass_pushforward, prob] at law
    exact law.symm
  have left := bitRun.lower_ok (some "Empty")
  have right := fourBits.target.lower_ok (some "Empty")
  unfold a b
  rw [Program.lower_words left t prob, Program.lower_words right t target]
  refine ⟨?_, ?_, cost, fourBits_words _⟩
  · rw [Weight.IsProbability, ← mass_pushforward Result.closed, Program.lower_closed left,
      mass_pushforward, prob]
  · rw [Weight.IsProbability, ← mass_pushforward Result.closed, Program.lower_closed right,
      mass_pushforward, target]

end

/-! ## Compressing a weighted table

The weights (2,0,6,4) have a common factor of two. There are no tickets
for label 1. The low bit remains uniform conditional on the returned label.
-/

namespace Table

kuno sampler tickets given 4 returns Choice(Word) where
  var t
  t ← uniform(12)
  if t < 2 then
    return Choice(0)
  else
    if t < 8 then return Choice(2) else return Choice(3)

/-- Turn (2,0,6,4) into (1,0,3,2) by rescaling the whole decision tree. -/
def compressed := tickets.optimize [.find "t" (.draw tickets.slots.t), .compress "t" 2]

def label (i : Nat) : Fin 4 := if i < 2 then 0 else if i < 8 then 2 else 3

def ticket (i : Fin 12) : Fin 4 × Nat := (label i.val, i.val % 2)

/-- Number of tickets per label after removing the shared factor of two. -/
def copies (a : Fin 4) : Nat := match a.val with
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | _ => 2

private theorem fibers (a : Fin 4) (i : Nat) :
    (Finset.univ.filter (fun t => ticket t = (a, i))).card =
      if i < 2 then copies a else 0 := by
  by_cases small : i < 2
  · have cases : i = 0 ∨ i = 1 := by omega
    rcases cases with h | h <;> subst i <;> fin_cases a <;> decide
  · have outside (t : Fin 12) : ticket t ≠ (a,i) := by
      intro h
      have eq : t.val % 2 = i := congrArg Prod.snd h
      omega
    simp [outside, small]

/-- The public law and conditional bit use the same count, even for the
zero-weight label. -/
theorem mass (a : Fin 4) :
    pushforward (fun i : Fin 12 => label i.val) (Kuno.uniform 12) a =
      2 * ((copies a : ℝ≥0∞) * (12 : ℝ≥0∞)⁻¹) := by
  simpa [ticket] using Draw.label_mass ticket (fun _ => 2) copies fibers a

/-- Each label has the same number of even and odd tickets. -/
theorem offset : UniformState (fun _ => 2) (pushforward ticket (Kuno.uniform 12)) :=
  Draw.factor ticket _ copies fibers

/-- A live continuation may use the saved bit instead of requesting a new one. -/
theorem keep_bit {X : Type} (f : Fin 4 × Nat → Weight X) :
    Weight.bind (pushforward ticket (Kuno.uniform 12))
      (fun p => Weight.bind (redraw (fun _ => 2) p) f) =
    Weight.bind (pushforward ticket (Kuno.uniform 12)) f :=
  Draw.reuse offset f

/-- If the caller wants only the label, six equally likely tickets suffice. -/
theorem compress : pushforward (fun i : Fin 12 => label i.val) (Kuno.uniform 12) =
    pushforward (fun i : Fin 6 => label (2 * i.val)) (Kuno.uniform 6) := by
  have same : ∀ i : Fin 6, ∀ j : Fin 2,
      label (finProdFinEquiv (i,j)).val = label (2 * i.val) := by decide
  rw [pushforward, Draw.fuse (n := 6) (m := 2)]
  simp only [same, Draw.drop (by decide : 0 < 2)]
  rfl

end Table

/-! ## Recovery with a visible proposal

For this proposal the rejected rank is uniform below three. The two
recovery labels have weights two and three. The boundary in the expanded
table is 6. The block endpoints 10 and 15 overflow a three-bit word.
-/

kuno sampler recover (proposal r : Word) given 3
  returns Recovered(Word, Word)
where
  var hi lo v
  (hi, lo) := mulWide(5, r + 1)
  if hi = 0 && lo < 7 then return Recovered(proposal, 0)
  (hi, lo) := mulWide(5, r)
  if hi = 0 && lo < 6 then
    v ← uniform(5)
    if v < 6 - lo then return Recovered(proposal, 0)
  return Recovered(proposal, 1)

def recoveryInput (p : Word 3) (r : Fin 3) : Store 3 recover.shape :=
  { slot := #v[p, .ofNat 3 r.val, 0, 0, 0], mem := #v[] }

def recoveryLabel (i : Nat) : Nat := if i < 2 then 0 else 1

/-- For every visible proposal, use a fresh ticket only on the middle
block. The joint reply agrees with a fresh draw from the original table. -/
theorem recover_law (p : Word 3) :
    (Weight.bind (Kuno.uniform 3) fun r =>
      pushforward Result.closed (recover.law (recoveryInput p r))) =
    Weight.bind (Kuno.uniform 5) (fun v =>
      Weight.pure (.done "Recovered" [p, .ofNat 3 (recoveryLabel v.val)], #[])) := by
  have mono : Monotone recoveryLabel := by
    intro i j h
    unfold recoveryLabel
    split_ifs <;> omega
  refine Eq.trans ?_ (Draw.interval (k := 3) (n := 5) (by decide) (by decide) recoveryLabel mono
    (fun a => Weight.pure ((Control.done "Recovered" [p, .ofNat 3 a], #[]) :
      Control 3 × Array (Array (Word 3)))))
  apply congrArg (Weight.bind (Kuno.uniform 3))
  funext r
  simp only [Program.law, recover, Cmd.block, Cmd.done, Cmd.after_seq, Cmd.after_op]
  fin_cases r
  · rw [Cmd.after_branch_yes _ (by decide +revert), Cmd.after_op,
      Cmd.after_stopped _ _ (by rfl), pushforward_pure]
    rfl
  · rw [Cmd.after_branch_no _ (by decide +revert), Cmd.after_op,
      Cmd.after_branch_yes _ (by decide +revert), Cmd.after_seq,
      Cmd.after_uniform _ (n := 5) (by rfl) (by rfl) (by decide),
      pushforward_bind, ite_eq_right (by decide)]
    apply congrArg (Weight.bind (Kuno.uniform 5))
    funext v
    fin_cases v
    · rw [Cmd.after_branch_yes _ (by decide +revert), Cmd.after_op, pushforward_pure]
      rfl
    all_goals
      rw [Cmd.after_branch_no _ (by decide +revert), Cmd.after_op, pushforward_pure]
      rfl
  · rw [Cmd.after_branch_no _ (by decide +revert), Cmd.after_op,
      Cmd.after_branch_no _ (by decide +revert), Cmd.after_op, pushforward_pure]
    rfl

/-! ## A coin with a private retry phase

Give two of eight tickets to heads and five to tails. After ticket seven,
flip the meaning of the answers and draw again. A fresh
restart without this change would have success probability 2/7.
-/

kuno sampler third given 3
  returns Coin(Word)
  requests More(Word)
where
  var flip u
  u ← uniform(3) or need More(0)
  if u = 0 then return Coin(1)
  return Coin(0)

kuno sampler retryThird given 3
  returns Coin(Word)
  requests More(Word)
where
  var flip u
  flip := 0
  u := 7
  while u = 7 do
    u ← word or need More(flip)
    if u = 7 then flip := 1 - flip
  if u < 2 then return Coin(1 - flip)
  return Coin(flip)

namespace Third
open scoped Kuno.Lang.Slots

abbrev Phase := Bool × Nat
abbrev S := State 3 retryThird.shape
abbrev Reply := Control 3 × Array (Array (Word 3))
def bit (b : Bool) : Word 3 := if b then 1 else 0
def header (a : Phase) : S := { store := { slot := #v[bit a.1, 7], mem := #v[] }, cursor := a.2 }
def next (a : Phase) : Phase := (!a.1, a.2 + 1)
def reply (b : Bool) : Reply := (.done "Coin" [bit b], #[])
def inputs : Boundary Phase Phase S := .points id header
def outputs : Boundary Bool Bool Reply := .points id reply
def test : Test 3 retryThird.shape := .eq v%1 (.lit 7)
def step : Cmd 3 retryThird.shape :=
  .seq (.word i%1 (.need "More" [v%0]))
    (.branch test (.op (.set i%0 (.sub (.lit 1) v%0))) (.op .skip))
def finish : Cmd 3 retryThird.shape :=
  .seq (.branch (.lt v%1 (.lit 2)) (.done "Coin" [.sub (.lit 1) v%0]) (.op .skip))
    (.done "Coin" [v%0])
def observe (s : S) : Weight Reply := finish.after s fun t => Weight.pure t.result.closed

def target (a : Phase) : Weight Bool :=
  pushforward (fun i : Fin 3 => if i = 0 then !a.1 else a.1) (Kuno.uniform 3)

def done (a : Phase) : Weight Bool :=
  (8 : ℝ≥0∞)⁻¹ •
    ((2 : ℝ≥0∞) • Weight.pure (!a.1) + (5 : ℝ≥0∞) • Weight.pure a.1 : Weight Bool)

def retry (a : Phase) : Weight Phase := (8 : ℝ≥0∞)⁻¹ • Weight.pure (next a)

private theorem total (a : Phase) : Weight.IsProbability (target a) := by
  rw [Weight.IsProbability, target, mass_pushforward]
  exact uniform_prob (by decide)

private theorem balance (a : Phase) : target a = done a + Weight.bind (retry a) target := by
  funext b
  simp only [retry, Weight.smul_bind, Weight.pure_bind, done, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, target, pushforward, Weight.bind_apply, tsum_fintype, Fin.sum_univ_succ,
    Finset.univ_eq_empty, Finset.sum_empty, Kuno.uniform, next]
  rcases a with ⟨a,n⟩
  cases a <;> cases b <;> norm_num [Weight.pure_apply]
  all_goals
    apply (ENNReal.mul_right_inj (a := 8) (by norm_num) (by simp)).mp
    conv_rhs => rw [← mul_add, ENNReal.mul_inv_cancel_left (by norm_num) (by simp)]
    apply (ENNReal.mul_left_inj (c := 3) (by norm_num) (by simp)).mp
    simp only [mul_add, add_mul, mul_assoc, ENNReal.inv_mul_cancel (by norm_num : (3 : ℝ≥0∞) ≠ 0)
      (by simp)]
    norm_num

private instance : DecidablePred test.guard :=
  fun s => inferInstanceAs (Decidable (test.holds s = true))

private theorem round : Resolve.Round inputs.right test.guard step.run observe
    (fun a => Weight.bind (done a) outputs.right) retry := by
  refine ⟨inputs.right_prob, ?_, ?_⟩
  · intro a s hs
    rw [Algebra.Weighted.eq_of_mem_support_pure hs]
    rfl
  · intro a f
    simp only [inputs, Boundary.points, Weight.pure_bind]
    change step.after (header a) _ = _
    rw [step, Cmd.after_seq, Cmd.after_word _ (by rfl)]
    let draw := fun i : Fin 8 =>
      if i.val < 2 then Weight.pure (reply (!a.1))
      else if i.val < 7 then Weight.pure (reply a.1) else f (header (next a))
    refine Eq.trans (b := Weight.bind (Kuno.uniform 8) draw) ?_ ?_
    · apply congrArg (Weight.bind (Kuno.uniform 8))
      funext i
      rcases a with ⟨b,n⟩
      fin_cases i <;> first
        | rw [Cmd.after_branch_no _ (by rfl), Cmd.after_op,
            ite_eq_right (by intro h; contradiction)]
        | rw [Cmd.after_branch_yes _ (by rfl), Cmd.after_op, ite_eq_left (by rfl)]
      all_goals
        first
        | simp only [observe, finish, Cmd.done, Cmd.after_seq, Cmd.after_op]
          first
          | rw [Cmd.after_branch_no _ (by rfl), Cmd.after_op]
          | rw [Cmd.after_branch_yes _ (by rfl), Cmd.after_op]
          cases b <;> simp [header, State.fill, State.perform, State.active, Op.eval, Expr.eval,
            bit, Store.put, State.result, Result.closed, draw, reply]
        | simp only [draw, show ¬ (7 : Nat) < 2 by decide]
          cases b <;> congr 1 <;> simp [header, next, State.fill, State.perform, State.active,
            Op.eval, Expr.eval, bit, Store.put]
    · funext x
      simp only [done, retry, Weight.smul_bind, Weight.add_bind, Weight.pure_bind, outputs,
        Boundary.points, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Weight.bind_apply,
        tsum_fintype, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, Kuno.uniform]
      norm_num [draw]
      split_ifs <;> ring

/-- One in eight words leads to a new phase, at any cursor. -/
theorem progress : Resolve.Progress retry := by
  apply Resolve.Progress.geometric (q := (8 : ℝ≥0∞)⁻¹) (by
    norm_num [ENNReal.inv_lt_one])
  intro a
  simp [retry, Weight.mass_smul]

/-- Every retry complements the requested coin, and the number of words
already consumed is part of the reconstructed state. -/
theorem certificate :
    Refines inputs target (fun s => Weight.bind (loopSem test.guard step.run s) observe)
      outputs target := by
  refine Refines.resolveRight (fun a => (total a).isSubprob) ?_ round progress balance
  intro a
  exact (Weight.pure_bind a target).trans (Weight.bind_pure _).symm

private theorem step_words (s : S) (live : s.active = true) : step.work s = 1 := by
  let toggle : Cmd 3 retryThird.shape :=
    .branch test (.op (.set i%0 (.sub (.lit 1) v%0))) (.op .skip)
  have no : toggle.work = fun _ => 0 := by funext u; simp [toggle, Cmd.work]
  rw [step, Cmd.work, no, Weight.expectation_const_zero, Cmd.work, ite_eq_left live, add_zero]

/-- Independently of the phase and the words already spent, a live
header has one compulsory read and a one-in-eight retry. -/
theorem loop_words (a : Phase) :
    (Cmd.loop test step).work (header a) = 8 / 7 := by
  have fin (p : Phase) : Weight.bind (done p) outputs.right (reply true) ≠ ∞ := by
    simp only [done, Weight.smul_bind, Weight.add_bind, Weight.pure_bind, outputs,
      Boundary.points, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Weight.pure_apply]
    split_ifs <;> finiteness
  have mean (p : Phase) : Weight.expectation (inputs.right p) step.work = 1 := by
    rw [inputs, Boundary.points, Weight.expectation_pure, step_words _ rfl]
  have pay := round.work (reply true) fin step.work (fun _ => 1) mean a
  rw [inputs, Boundary.points, Weight.expectation_pure] at pay
  refine pay.trans (progress.work_eq _ (fun _ => 8 / 7) (8/7)
    (by finiteness) (fun _ => le_rfl) ?_ a)
  intro p
  rw [retry, Weight.expectation_smul, Weight.expectation_pure]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  simp (disch := finiteness) [ENNReal.toReal_add]
  norm_num

end Third

open Third in
/-- Uniform sampling below three and the alternating retry loop agree on
the public payload and memory. Refill checkpoints and cursors can differ. -/
theorem third_closed :
    (Sampling.Contract.closed (fun s => s = initial)).Equivalent third retryThird := by
  rintro _ rfl
  have law := certificate.right (false,0)
  simp only [Third.inputs, Boundary.points, Weight.pure_bind] at law
  change pushforward Result.closed (third.law initial) =
    pushforward Result.closed (retryThird.law initial)
  have view (p : Program 3 third.shape) :
      pushforward Result.closed (p.law initial) =
        p.body.after {store := initial} (fun t => Weight.pure t.result.closed) :=
    pushforward_pushforward State.result Result.closed _
  rw [view, view]
  refine Eq.trans ?_ (Eq.trans law.symm ?_)
  · simp only [third, Cmd.block, Cmd.done, Cmd.after_seq, Cmd.after_op]
    rw [Cmd.after_uniform _ (n := 3) (by rfl) (by rfl) (by decide), target, bind_pushforward]
    apply congrArg (Weight.bind (Kuno.uniform 3))
    funext i
    fin_cases i <;> first
      | rw [Cmd.after_branch_yes _ (by rfl), Cmd.after_op]; rfl
      | rw [Cmd.after_branch_no _ (by rfl), Cmd.after_op]; rfl
  · unfold Third.observe
    simp only [finish, retryThird, Cmd.block, Cmd.after_seq, Cmd.after_op]
    rfl

/-- The original one-third coin rejects two of the eight words. -/
theorem third_words : third.words initial = 4 / 3 := by
  let suffix : Cmd 3 third.shape :=
    .seq (.branch (.eq (.slot third.slots.u) (.lit 0)) (.done "Coin" [.lit 1]) (.op .skip))
      (.done "Coin" [.lit 0])
  have no : suffix.work = fun _ => 0 := by
    funext u
    unfold suffix
    rw [Cmd.work, show (Cmd.done "Coin" [.lit 0] : Cmd 3 third.shape).work =
      fun _ => 0 from rfl, Weight.expectation_const_zero]
    simp [Cmd.work, Cmd.done]
  change (Cmd.seq (.uniform third.slots.u (.lit 3) (.need "More" [.lit 0])) suffix).work
    { store := initial } = _
  rw [Cmd.work, no, Weight.expectation_const_zero, add_zero]
  change (8 : ℝ≥0∞) / 6 = _
  apply (ENNReal.div_eq_div_iff (by norm_num) (by simp) (by norm_num) (by simp)).mpr
  norm_num

open Third in
/-- The alternating coin rejects one of eight words at each visit. -/
theorem retryThird_words : retryThird.words initial = 8 / 7 := by
  have no : finish.work = fun _ => 0 := by
    funext u
    simp only [finish, Cmd.work, Cmd.done]
    split <;> simp [Weight.expectation]
  simp only [Program.words, retryThird, Cmd.block, Cmd.work, zero_add, Cmd.run, Cmd.interpret,
    sem_assign, Weight.expectation_pure]
  change (Cmd.loop test step).work (header (false,0)) +
    Weight.expectation _ finish.work = _
  rw [no, Weight.expectation_const_zero, add_zero, loop_words]

/-- Both lowered coin implementations produce the same public coin.
Each optimized call saves 4/21 of a three-bit word on average. -/
theorem third_improves :
    Logic.Improves (Sampling.Contract.closed (fun t => Lowering.trim t = initial)).freshOnly
      third.lower.body retryThird.lower.body (4 / 21) := by
  apply third_closed.improves third.lower_ok retryThird.lower_ok
  · exact fun t _ => third.probability (by repeat' constructor) t
  · rintro _ rfl
    rw [third_words]
    finiteness
  · rintro _ rfl
    rw [third_words, retryThird_words]
    apply le_of_eq
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    simp (disch := finiteness) [ENNReal.toReal_add]
    norm_num

/-! ## An in-place shuffle of three elements -/

kuno sampler shufflePrefix (n : Word) (xs : RWBuffer) given 64
  returns Complete(Word)
  requests Prefix(Word)
where
  var j x y
  while 1 < n do
    j ← uniform(n) or need Prefix(n)
    n := n - 1
    x ← xs[n]
    y ← xs[j]
    xs[n] := y
    xs[j] := x
  return Complete(n)


/-- Recheck the guard after the first swap. The second reads the updated
array even if the two swaps touch the same cell. -/
kuno sampler shuffleGrouped (n : Word) (xs : RWBuffer) given 64
  returns Complete(Word)
  requests Prefix(Word)
where
  var j x y
  while 1 < n do
    j ← uniform(n) or need Prefix(n)
    n := n - 1
    x ← xs[n]
    y ← xs[j]
    xs[n] := y
    xs[j] := x
    if 1 < n then
      j ← uniform(n) or need Prefix(n)
      n := n - 1
      x ← xs[n]
      y ← xs[j]
      xs[n] := y
      xs[j] := x
  return Complete(n)

/-- Grouping alone preserves the full result distribution for every store,
including odd tails, faults and the number of source draws. -/
theorem shuffleGrouped_law (s : Store 64 shufflePrefix.shape) :
    shufflePrefix.law s = shuffleGrouped.law s := by
  simp only [Program.law, shufflePrefix, shuffleGrouped, Cmd.block, Cmd.after_seq]
  unfold Cmd.after
  rw [Cmd.run_group]
  rfl

/-- Unrolling changes the control flow and leaves the expected number
of physical words unchanged, including rejected shuffle indices. -/
theorem shuffleGrouped_words (s : Store 64 shufflePrefix.shape) :
    shufflePrefix.words s = shuffleGrouped.words s := by
  simp only [Program.words, shufflePrefix, shuffleGrouped, Cmd.block]
  conv_lhs => rw [Cmd.work, Cmd.work_group, Cmd.run_group]
  conv_rhs => rw [Cmd.work]
  rfl

def three : Store 64 shufflePrefix.shape := { slot := #v[3,0,0,0], mem := #v[#[0,1,2]] }

/-- The two indices name the successive swap partners at positions 2 and 1. -/
def order (ij : Fin 3 × Fin 2) : Array (Word 64) :=
  match ij.1.val, ij.2.val with
  | 0, 0 => #[1,2,0]
  | 0, _ => #[2,1,0]
  | 1, 0 => #[2,0,1]
  | 1, _ => #[0,2,1]
  | _, 0 => #[1,0,2]
  | _, _ => #[0,1,2]

def shuffled (ij : Fin 3 × Fin 2) : Result 64 :=
  ⟨.done "Complete" [1], #[order ij], 2⟩

/-- Two live iterations give a uniform joint law on the six swap paths. -/
theorem shuffle_law : shufflePrefix.law three = pushforward shuffled (Logic.flat _) := by
  rw [two_draws]
  simp only [Program.law, shufflePrefix, Cmd.block, Cmd.done, Cmd.after_seq, Cmd.after_op]
  rw [Cmd.after_loop_step _ (by rfl)]
  simp only [Cmd.after_seq, Cmd.after_op]
  rw [Cmd.after_uniform _ (n := 3) (by rfl) (by rfl) (by decide)]
  apply congrArg (Weight.bind (Kuno.uniform 3))
  funext i
  fin_cases i <;> rw [Cmd.after_loop_step _ (by rfl)] <;>
    simp only [Cmd.after_seq, Cmd.after_op] <;>
    rw [Cmd.after_uniform _ (n := 2) (by rfl) (by rfl) (by decide)] <;>
    apply congrArg (Weight.bind (Kuno.uniform 2)) <;> funext j <;> fin_cases j <;>
    rw [Cmd.after_loop_exit _ (by rfl)] <;> rfl

/-- All six output arrays are distinct and each occurs with probability 1/6. -/
theorem shuffle_point (ij : Fin 3 × Fin 2) :
    shufflePrefix.law three (shuffled ij) = (6 : ℝ≥0∞)⁻¹ := by
  have inj : Function.Injective shuffled := by unfold Function.Injective; decide
  rw [shuffle_law, pushforward_point _ inj]
  norm_num [Logic.flat, Fintype.card_prod]

/-- Every permutation of the input has probability 1/6 with exactly two draws. -/
theorem shuffle_permutation (xs : Array (Word 64)) (perm : xs.toList.Perm [0, 1, 2]) :
    shufflePrefix.law three ⟨.done "Complete" [1], #[xs], 2⟩ = (6 : ℝ≥0∞)⁻¹ := by
  have cover : ([0,1,2] : List (Word 64)).permutations'.toFinset =
      Finset.univ.image (fun i => (order i).toList) := by decide
  have mem := List.mem_toFinset.mpr (List.mem_permutations'.mpr perm)
  rw [cover, Finset.mem_image] at mem
  obtain ⟨ij, _, eq⟩ := mem
  rw [← Array.toList_inj.mp eq]
  exact shuffle_point ij

/-! ## The existing raw-word implementation -/

kuno sampler zeros given 64
  returns Sample(Word)
  requests Zeros(Word)
where
  var total x
  total := 0
  x := 0
  while x = 0 do
    x ← word or need Zeros(total)
    if x = 0 then total := total + 64
  x := ctz(x)
  return Sample(total + x)

/-- Every fresh call has the same distribution as Kuno's executable
geometric sampler, including the number of whole zero words consumed. -/
theorem zeros_law (s : Store 64 zeros.shape) :
    zeros.law s = freshLaw Programs.geo.body s :=
  Program.law_of_projection (e := Programs.geo) rfl s

/-! ## The complete finite-tape interface for independent draws -/

open Lowering
open scoped Kuno.Lang.Slots

/-- Two scans on the same tape. The second starts at the unread suffix
and saves the accepted first value if it runs out of input. -/
def pairReply (a b : Word 64) (xs : Tape 64) : Result 64 :=
  let first := scan a.toNat 0 xs
  match first.1 with
  | none => ⟨.need "First" [], #[], first.2⟩
  | some i =>
    let second := scan b.toNat first.2 (xs.drop first.2)
    match second.1 with
    | none => ⟨.need "Second" [.ofNat 64 i], #[], second.2⟩
    | some j => ⟨.done "Pair" [.ofNat 64 i, .ofNat 64 j], #[], second.2⟩

/-- The two lowered draws implement the scanner, including checkpoints,
rejected words and the exact boundary between the two draws. -/
theorem draws_exec (a b : Word 64) (ha : 0 < a.toNat) (hb : 0 < b.toNat) (xs : Tape 64) :
    ∃ r, Exec draws.lower.body { store := extend (arguments a b), tape := xs } r ∧
      r.result = pairReply a b xs := by
  let t : State 64 (frame draws.shape none) := { store := extend (arguments a b), tape := xs }
  let finish : Op 64 (frame draws.shape none) := .ret "Pair" [v%2, v%3]
  let suffix : Stmt 64 (frame draws.shape none) :=
    .seq (bounded draws.slots.y v%1 "Second" [v%2]) (.op finish)
  change ∃ r, Exec (.seq (bounded draws.slots.x v%0 "First" []) suffix) t r ∧ _
  have init : trim t.store = arguments a b := trim_extend _
  obtain ⟨u, first, left, count⟩ := bounded_exec (t := t) (e := v%0)
    draws.slots.x "First" [] rfl (by rw [init]; rfl) ha
  change u.cursor = (scan a.toNat 0 xs).2 at count
  rw [init] at left
  have rest : u.tape = xs.drop (scan a.toNat 0 xs).2 := by
    obtain ⟨used, tape, length⟩ := first.consumes
    change xs = used ++ u.tape at tape
    change u.cursor = 0 + used.length at length
    rw [← count, length, tape]
    simp
  dsimp only [pairReply]
  dsimp only [t] at left
  cases h : (scan a.toNat 0 xs).1 with
  | none =>
    rw [h] at left
    have inactive : u.active = false := by
      change ((trim u.store).control == .running) = false
      rw [left]
      rfl
    have stop : Exec suffix u u :=
      tape_sem_iff.mp (by rw [sem_stopped .tape _ _ inactive]; simp [Weight.pure_apply])
    refine ⟨u, .seq first stop, ?_⟩
    change Result.mk (trim u.store).control (trim u.store).mem.toArray u.cursor = _
    rw [left, count]
    rfl
  | some i =>
    rw [h] at left
    have live : u.store.control = .running := by
      change (trim u.store).control = .running
      rw [left]
      rfl
    obtain ⟨v, second, right, words⟩ := bounded_exec (t := u) (e := v%1)
      draws.slots.y "Second" [v%2] live (by rw [left]; rfl) hb
    rw [left, count, rest] at right
    rw [count, rest] at words
    refine ⟨_, .seq first (.seq second (.op finish _)), ?_⟩
    have endView : (v.perform finish).result =
        let s := trim v.store
        ⟨if s.control == .running then .done "Pair" [s.slot[2], s.slot[3]] else s.control,
         s.mem.toArray, v.cursor⟩ := by
      by_cases run : v.store.control = .running
      · simp only [State.perform, State.active, finish, State.result, trim, beq_iff_eq, run,
          ↓reduceIte, Op.eval, List.map_cons, List.map_nil, Expr.eval, Vector.getElem_ofFn]
        rfl
      · simp [State.perform, State.active, State.result, trim, run]
    rw [endView, right, words]
    dsimp only
    cases (scan b.toNat (scan a.toNat 0 xs).2 (xs.drop (scan a.toNat 0 xs).2)).1 <;> rfl

/-! ## Costs after lowering

All three examples choose a nullary exhaustion exit. Their probability
and cost theorems use independent fresh words. Finite callers can instead
inspect the exact checkpoint, partial writes and cursor.
-/

/-- Six faces do not divide the sixteen possible words. Twelve words
accept immediately and four retry, giving a mean of 4/3 physical reads. -/
theorem die_words :
    exitWords (freshLaw (die.lower (some "Empty")).body (Lowering.extend initial)) = 4 / 3 := by
  rw [Program.lower_words (die.lower_ok (some "Empty")) _
    (die.probability (by repeat' constructor) _), Lowering.trim_extend]
  simp only [Program.words, die, Cmd.block, Cmd.work, Cmd.done, Weight.expectation]
  change (16 : ℝ≥0∞) / 12 + (∑' u : State 4 die.shape, _ * 0) = _
  simp only [mul_zero, tsum_zero, add_zero]
  apply (ENNReal.div_eq_div_iff (by norm_num) (by simp) (by norm_num) (by simp)).mpr
  norm_num

/-- The two lowered programs retain the exact costs of their source
programs because neither binary choice can reject a word. -/
theorem delay_words (t : Store 4 (Lowering.frame eager.shape (some "Empty")))
    (start : Lowering.trim t = initial) :
    exitWords (freshLaw (eager.lower (some "Empty")).body t) = 2 ∧
    exitWords (freshLaw (conditional.lower (some "Empty")).body t) = 3 / 2 := by
  have a : eager.body.OneWord := by
    simp [eager, Cmd.OneWord, Cmd.block, Cmd.done, bound, Expr.eval]
  have b : conditional.body.OneWord := by
    simp [conditional, Cmd.OneWord, Cmd.block, Cmd.done, bound, Expr.eval]
  rw [Program.lower_counting (eager.lower_ok (some "Empty")) a,
    Program.lower_counting (conditional.lower_ok (some "Empty")) b, start]
  exact delay_cost.2.2

/-- Under the same observation as `delay_closed`, the existing word-level
optimization judgment certifies half a word saved per call in expectation. -/
theorem delay_improves :
    Logic.Improves (Sampling.Contract.closed (fun t => Lowering.trim t = initial)).freshOnly
      (eager.lower (some "Empty")).body (conditional.lower (some "Empty")).body (1 / 2) := by
  refine ⟨delay_closed.lower (eager.lower_ok (some "Empty"))
    (conditional.lower_ok (some "Empty")), ?_, ?_, ?_⟩
  all_goals
    intro t u ht
    cases u <;> first | exact False.elim ht | simp only [Supply.law]
  · rw [Weight.IsProbability, ← mass_pushforward Result.closed, Program.lower_closed
      (eager.lower_ok (some "Empty")), mass_pushforward, show Lowering.trim t = initial from ht]
    exact delay_cost.1
  · rw [(delay_words t ht).1]
    simp
  · rw [(delay_words t ht).1, (delay_words t ht).2, ← ENNReal.add_div]
    exact le_of_eq (by
      rw [show (3 : ℝ≥0∞) + 1 = 2 * 2 by norm_num,
        ENNReal.mul_div_cancel_right (by norm_num) (by simp)])

end
end Kuno.Sampling.Examples
