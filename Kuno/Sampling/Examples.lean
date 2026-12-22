import Kuno.Sampling.Notation
import Kuno.Sampling.Lowering
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Exact laws for named sampling programs

These are equalities of distributions on complete results, including the
number of source draws. Point probabilities follow by counting the preimages.
-/

namespace Kuno.Sampling.Examples
open Lang RelOL
open RelOL.Prob hiding Cmd
open scoped ENNReal

noncomputable section

/-- A running store with zeroed scalar slots and empty buffers. -/
def initial {w : Nat} {g : Shape} : Store w g :=
  { slot := Vector.replicate g.slots 0, mem := Vector.replicate g.buffers.length #[] }

private theorem flat_fin (n : Nat) : Logic.flat (Fin n) = Kuno.uniform n := by
  funext i
  simp [Logic.flat, Kuno.uniform]

private theorem two_draws {m n : Nat} {B : Type} (out : Fin m × Fin n → B) :
    pushforward out (Logic.flat _) =
      Weight.bind (Kuno.uniform m) fun i =>
        Weight.bind (Kuno.uniform n) fun j => Weight.pure (out (i,j)) := by
  rw [pushforward, Logic.flat_product, flat_fin, flat_fin]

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

theorem eager_law : eager.law initial =
    Weight.bind (Kuno.uniform 2) fun i =>
      if i = 0 then Weight.pure { skipResult with cursor := 2 }
      else pushforward pick (Kuno.uniform 2) := by
  simp only [Program.law, eager, Cmd.block, Cmd.done, Cmd.after_seq, Cmd.after_op]
  rw [Cmd.after_uniform _ (n := 2) (by rfl) (by rfl) (by decide)]
  apply congrArg (Weight.bind (Kuno.uniform 2))
  funext i
  rw [Cmd.after_uniform _ (n := 2) (by rfl) (by rfl) (by decide)]
  fin_cases i
  · rw [ite_eq_left (by rfl), ← Weight.bind_const_of_isProbability _
      (uniform_prob (by decide : 0 < 2)) (Weight.pure _)]
    apply congrArg (Weight.bind (Kuno.uniform 2))
    funext j
    rw [Cmd.after_branch_yes _ (by rfl), Cmd.after_op]
    rfl
  · rw [ite_eq_right (by decide), pushforward]
    apply congrArg (Weight.bind (Kuno.uniform 2))
    funext j
    rw [Cmd.after_branch_no _ (by rfl), Cmd.after_op]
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
  let t : State 4 (Lowering.frame die.shape (some "Empty")) :=
    { store := Lowering.extend initial }
  let e : Expr 4 die.shape := bound 6
  let finish : Stmt 4 (Lowering.frame die.shape (some "Empty")) :=
    .op (.ret "Face" [.slot ⟨0, by decide⟩])
  change exitWords (freshLaw (.seq (Lowering.bounded die.slots.x e "Empty" []) finish) t.store) = _
  rw [exitWords, freshLaw, Weight.expectation_pushforward, Lang.interpret, sem_seq,
    Weight.expectation_bind]
  have final (u : State 4 (Lowering.frame die.shape (some "Empty"))) :
      Weight.expectation (sem (Lang.interpret .fresh finish) u) (fun r => r.result.cursor) =
        ↑u.cursor := by
    simp only [finish, Lang.interpret, sem_assign, Weight.expectation_pure, State.perform]
    split <;> rfl
  simp only [final]
  exact (Lowering.bounded_words (t := t) (e := e) (n := 6) die.slots.x "Empty" []
    rfl rfl (by decide) rfl).trans (by
      apply (ENNReal.div_eq_div_iff (by norm_num) (by simp) (by norm_num) (by simp)).mpr
      norm_num)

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
