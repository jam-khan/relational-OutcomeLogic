import Kuno.Examples.Draws
import Kuno.Samplers.Programs

/-! # Caching, retry phases and in-place updates -/

namespace Kuno.Sampling.Examples
open Lang RelOL
open RelOL.Prob hiding Cmd
open scoped ENNReal

noncomputable section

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

/-- The continuation bit alone pays for the source loop. A full buffer
can only stop it earlier, and writing a bit never changes its value. -/
theorem bitRun_budget (s : Store 64 bitRun.shape) :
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
  obtain ⟨prob, cost⟩ := bitRun_budget (Lowering.trim t)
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
def shuffleGrouped := (shufflePrefix.optimize [.find "swaps" .loop, .group "swaps"]).target

/-- Grouping alone preserves the full result distribution for every store,
including odd tails, faults and the number of source draws. -/
theorem shuffleGrouped_law (s : Store 64 shufflePrefix.shape) :
    shufflePrefix.law s = shuffleGrouped.law s := by
  simp only [Program.law, shufflePrefix, Cmd.block, Cmd.after_seq]
  unfold Cmd.after
  rw [Cmd.run_group, ← Weight.bind_assoc]
  rfl

/-- Unrolling changes the control flow and leaves the expected number
of physical words unchanged, including rejected shuffle indices. -/
theorem shuffleGrouped_words (s : Store 64 shufflePrefix.shape) :
    shufflePrefix.words s = shuffleGrouped.words s := by
  simp only [Program.words, shufflePrefix, Cmd.block]
  conv_lhs => rw [Cmd.work, Cmd.work_group, Cmd.run_group]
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

end
end Kuno.Sampling.Examples
