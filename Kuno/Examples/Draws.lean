import Kuno.Sampling.Notation
import Kuno.Sampling.Lowering
import Kuno.Scheduling.Sampler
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

/-- Factor a uniform product into its two independent coordinates. -/
theorem two_draws {m n : Nat} {B : Type} (out : Fin m × Fin n → B) :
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

/-- The result payload identifies both coordinates when they fit. -/
theorem pair_inj {w i j k l : Nat} (hi : i < 2 ^ w) (hj : j < 2 ^ w)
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
    have stop : Exec suffix u u := Exec.inert _ inactive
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
