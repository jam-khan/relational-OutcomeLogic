import Kuno.Examples.Loops
import Kuno.Examples.DependentPairs

/-! Named programs, fresh laws and exact interoperability with word programs. -/

open Kuno.Lang Kuno.Sampling
open scoped Kuno.Lang.Slots

private def pairSig : Shape := { slots := 2, args := 0, results := [("Pair", 2)] }

-- This program needs no scratch slots. At four bits both bounds fit separately
-- even though their product does not.
private def pair : Program 4 pairSig where
  body := .block [
    .uniform i%0 (bound 6),
    .uniform i%1 (bound 10),
    .done "Pair" [v%0, v%1]]
  checked := rfl

#guard pair.toEntry?.isNone

-- A finite interface can record a previously accepted value on exhaustion.
private def separateSig : Shape := { Programs.separateSig with slots := 4 }

private def separate (w : Nat) [NeZero w] : Program w separateSig where
  body := .block [
    .uniform i%2 v%0 (.need "First" []),
    .uniform i%3 v%1 (.need "Second" [v%2]),
    .done "Pair" [v%2, v%3]]
  checked := by
    have hw : w > 0 := Nat.pos_of_ne_zero (NeZero.ne _)
    simp only [Cmd.valid, hw, decide_true]
    rfl

example (w : Nat) [NeZero w] : (separate w).toEntry? = none := rfl

private def sig : Shape :=
  { slots := 3, args := 1, buffers := [.ro], results := [("Sample", 1), ("Invalid", 0)]
    requests := [("Save", 1)] }

-- A branch can leave early. Only the continuing branch initializes slot 2.
private def guarded : Program 4 sig where
  body := .block [
    .word i%1 (.need "Save" [v%0]),
    .branch (.lt v%1 v%0)
      (.uniform i%2 (.sub v%0 v%1) (.need "Save" [v%1]))
      (.done "Invalid" []),
    .done "Sample" [v%2]]
  checked := rfl

#guard guarded.toEntry?.isNone

-- A changing bound and a committed prefix use ordinary mutable buffer operations.
private def prefixSig : Shape := { Programs.shuffleSig with slots := 4 }

private def shuffle : Program 64 prefixSig where
  body := .seq (.loop (.lt (.lit 1) v%0) (.block [
    .uniform i%1 v%0 (.need "Prefix" [v%0]),
    .op (.set i%0 (.sub v%0 (.lit 1))),
    .op (.load i%2 i%0 v%0),
    .op (.load i%3 i%0 v%1),
    .op (.store i%0 v%0 v%3),
    .op (.store i%0 v%1 v%2)]))
    (.done "Complete" [v%0])
  checked := rfl

#guard shuffle.toEntry?.isNone

-- Check the old value of the destination before a draw. The same field and
-- bound are ill-scoped when the destination has never been initialized.
private def accepts (c : Cmd 4 sig) : Bool := (c.seq (.done "Invalid" [])).valid

#guard accepts (.uniform i%0 v%0 (.need "Save" [v%0]))
#guard !accepts (.uniform i%1 v%1)
#guard !accepts (.uniform i%1 (.add v%0 v%2))
#guard !accepts (.uniform i%1 (bound 3) (.need "Save" [v%1]))
#guard !accepts (.word i%1 (.need "Save" [v%1]))
#guard !accepts (.uniform i%1 v%0 (.need "Wrong" [v%0]))
#guard !accepts (.uniform i%1 v%0 (.need "Save" []))
#guard !accepts (.uniform i%1 (.lit 0))
#guard accepts (.uniform i%1 (bound 1)) && accepts (.uniform i%1 (bound 15))
-- Lengths can be zero. Their positivity belongs to the caller or a branch guard.
#guard accepts (.uniform i%1 (.len i%0))
#guard accepts (.word i%1)
#guard !accepts (.op (.store i%0 (.lit 0) v%0))
#guard !accepts (.op (.divRem i%1 i%1 v%0 (.lit 1)))
#guard !accepts (.done "Invalid" [])

-- Constant bounds are checked before conversion to a word.
example : True := by
  fail_if_success have _ : Expr 4 sig := bound 0
  fail_if_success have _ : Expr 4 sig := bound 16
  fail_if_success have _ : Expr 4 sig := bound 17
  trivial

private def enabled : Test 4 sig := .lt (.lit 0) v%0

#guard !accepts (.seq (.branch enabled (.word i%1) (.op .skip)) (.uniform i%2 v%1))
#guard !accepts (.seq (.loop enabled (.word i%1)) (.uniform i%2 v%1))
#guard accepts (.seq (.branch enabled (.word i%1) (.uniform i%1 v%0)) (.uniform i%2 v%1))
#guard !(Cmd.word (g := sig) (w := 4) i%1).valid
#guard !(Cmd.done (g := sig) (w := 4) "Sample" []).valid
#guard !(Cmd.done (g := sig) (w := 0) "Invalid" []).valid
#guard !(Cmd.done (g := { sig with args := 4 }) (w := 4) "Invalid" []).valid
#guard !(Cmd.done (g := { sig with results := [("Invalid", 0), ("Invalid", 1)] })
  (w := 4) "Invalid" []).valid
#guard !(Cmd.done (g := { sig with requests := [("Save", 0), ("Save", 1)] })
  (w := 4) "Invalid" []).valid

-- Projection never supplies a checkpoint implicitly or skips an untaken arm.
#guard (Cmd.word (g := sig) (w := 4) i%1).toStmt?.isNone
#guard (Cmd.branch (g := sig) (w := 4) (.eq (.lit 0) (.lit 0)) (.done "Invalid" [])
  (.uniform i%0 (bound 1) (.need "Save" [v%0]))).toStmt?.isNone

private def raw : Program 4 sig where
  body := .seq (.word i%0 (.need "Save" [v%0])) (.done "Sample" [v%0])
  checked := rfl

#guard raw.toEntry?.bind (·.run 8 [3] [] #[#[]]) == some ⟨.need "Save" [3], #[#[]], 0⟩
#guard raw.toEntry?.bind (·.run 8 [3] [5] #[#[]]) == some ⟨.done "Sample" [5], #[#[]], 1⟩

-- Retry loops survive a round trip literally, including the cursor on exhaustion.
example (w : Nat) [NeZero w] :
    (Program.ofEntry (Programs.shuffle w)).toEntry? = some (Programs.shuffle w) := by simp

#guard (Program.ofEntry (Programs.separate 4)).toEntry?.bind (·.run 64 [3,3] [0,1,0]) ==
  some ⟨.need "Second" [0], #[], 3⟩

/-! The frontend must elaborate to the hand-written programs above. These
equalities include slot numbering, test structure, and checkpoint fields. -/

namespace Named

open Kuno.Sampling.Examples (draws shufflePrefix zeros)

kuno sampler dice given 4
  returns Pair(Word, Word)
where
  var x y
  x ← uniform(6)
  y ← uniform(10)
  return Pair(x, y)

example : dice = pair := rfl

example : draws = separate 64 := rfl
example : draws.slots.x.val = 2 := rfl

kuno sampler mixed (n : Word) (xs : ROBuffer) given 4
  returns Sample(Word), Invalid()
  requests Save(Word)
where
  var i x
  i ← word or need Save(n)
  if i < n then
    x ← uniform(n - i) or need Save(i)
  else
    return Invalid()
  return Sample(x)

example : mixed = guarded := rfl

example : shufflePrefix = shuffle := rfl
example : shufflePrefix.buffers.xs.val = 0 := rfl

-- The raw-word fragment connects directly to an existing executable kernel.
example : zeros.toEntry? = some Programs.geo := rfl
#guard zeros.toEntry?.bind (·.run 32 [] [0,8]) == some ⟨.done "Sample" [67], #[], 2⟩
#guard zeros.toEntry?.bind (·.run 32 [] [0,0]) == some ⟨.need "Zeros" [128], #[], 2⟩

-- Buffer numbering is independent of scalar arguments. Both arms initialize x.
kuno sampler arithmetic (src : ROBuffer) (n : Word) (dst : RWBuffer) given 8
  returns Pair(Word, Word), Invalid()
where
  var hi lo
  var x
  if len(src) = 0 then return Invalid()
  if n > 0 && len(dst) ≥ 1 then
    x ← src[0]
  else
    x := 0
  if n = 0 then return Invalid()
  -- The opening parenthesis starts a new command after a bare variable.
  lo := x
  (hi, lo) := mulWide(lo, n)
  (x, lo) := divRem(lo, n)
  if !(n = 1) && n ≤ 50 && len(dst) != 0 then
    dst[0] := (x + 1) >>> 1 &&& 7
  return Pair(hi, lo)

example : arithmetic.slots.n.val = 0 := rfl
example : arithmetic.buffers.dst.val = 1 := rfl
#guard arithmetic.toEntry?.bind (·.run 40 [3] [] #[#[103], #[0]]) ==
  some ⟨.done "Pair" [1,2], #[#[103], #[1]], 0⟩
#guard arithmetic.toEntry?.bind (·.run 40 [0] [] #[#[103], #[0]]) ==
  some ⟨.done "Invalid" [], #[#[103], #[0]], 0⟩

-- Draw inputs refer to the old destination, including when a refill is needed.
kuno sampler overwrite (x : Word) given 4
  returns Value(Word)
  requests Save(Word)
where
  x ← uniform(x) or need Save(x)
  return Value(x)

example : overwrite.body = Cmd.seq (.uniform i%0 v%0 (.need "Save" [v%0]))
    (.done "Value" [v%0]) := rfl

-- Opening the notation keeps these ordinary Lean identifiers available.
example (uniform word len sampler : Nat) : uniform + word + len + sampler =
    uniform + word + len + sampler := rfl

end Named

/-! Fresh-input laws retain faults, missing mass and draw counts separately. -/

namespace Fresh
open RelOL
open Kuno.Sampling.Examples (initial draws arguments die packed packed_cursors)

-- A bad first bound costs no draws. A bad second bound preserves the
-- first draw's count. The return statement cannot overwrite either fault.
example : draws.law (arguments 0 3) = Weight.pure ⟨.fault .divideZero, #[], 0⟩ := by
  simp only [Program.law, draws, Cmd.block, Cmd.done, Cmd.after_seq]
  rw [Cmd.after_invalid _ (by rfl) (by rfl), Cmd.after_stopped _ _ (by rfl),
    Cmd.after_stopped _ _ (by rfl)]
  rfl

example : draws.law (arguments 3 0) = Weight.pure ⟨.fault .divideZero, #[], 1⟩ := by
  simp only [Program.law, draws, Cmd.block, Cmd.done, Cmd.after_seq]
  rw [Cmd.after_uniform _ (n := 3) (by rfl) (by rfl) (by decide),
    ← Weight.bind_const_of_isProbability _ (Kuno.uniform_prob (by decide : 0 < 3))
      (Weight.pure _)]
  apply congrArg (Weight.bind (Kuno.uniform 3))
  funext i
  rw [Cmd.after_invalid _ (by rfl) (by rfl), Cmd.after_stopped _ _ (by rfl)]
  rfl

-- Even a computation with a syntactically present return can diverge.
kuno sampler spin (x : Word) given 4 returns Done() where
  while x = 0 do x := 0
  return Done()

private theorem spin_zero : spin.law initial = 0 := by
  simp only [Program.law, spin, Cmd.block, Cmd.after_seq]
  rw [Cmd.after, Cmd.run_loop_stuck (by rfl) (by rfl), Weight.zero_bind]

-- No choice of private representation makes divergence match a total run.
example {A : Type} (out : Boundary A (Result 4) (Result 4)) :
    ¬ out.Matches (spin.law initial) (die.law initial) := by
  intro h
  have eq := h.mass_eq
  rw [spin_zero, Weight.mass_zero, Kuno.Sampling.Examples.die_law, Prob.mass_pushforward,
    show Weight.mass (Kuno.uniform 6) = 1 from Kuno.uniform_prob (by decide)] at eq
  exact zero_ne_one eq

-- A completely empty exit relation still admits two diverging runs.
example : (Boundary.related (fun _ _ : Result 4 => False)).Matches
    (spin.law initial) (spin.law initial) := by
  rw [spin_zero]
  exact ⟨0, Weight.isSubprob_zero, (Weight.zero_bind _).symm, (Weight.zero_bind _).symm⟩

-- The two source cursors differ for every pair of positive, packable bounds.
example (a b : Word 64) (ha : 0 < a.toNat) (hb : 0 < b.toNat)
    (fit : a.toNat * b.toNat < 2 ^ 64) :
    ¬ (Kuno.Sampling.Contract.counting (fun s => s = arguments a b)).Equivalent draws packed := by
  intro h
  have eq := h.map Result.cursor (arguments a b) rfl
  change Prob.pushforward Result.cursor _ = Prob.pushforward Result.cursor _ at eq
  obtain ⟨two, one⟩ := packed_cursors a b ha hb fit
  rw [two, one] at eq
  have impossible := congrFun eq 1
  simp [Weight.pure_apply] at impossible

-- If the product wraps to zero, packing introduces a visible fault even
-- with unlimited fresh input. Independent positive draws always return a pair.
example (a b : Word 64) (ha : 0 < a.toNat) (hb : 0 < b.toNat)
    (wrap : 2 ^ 64 ∣ a.toNat * b.toNat) :
    ¬ (Kuno.Sampling.Contract.closed (fun s => s = arguments a b)).Equivalent draws packed := by
  have fault : packed.law (arguments a b) = Weight.pure ⟨.fault .divideZero, #[], 0⟩ := by
    simp only [Program.law, packed, Cmd.block, Cmd.done, Cmd.after_seq]
    rw [Cmd.after_op, Cmd.after_invalid _ (by rfl) (by exact Nat.mod_eq_zero_of_dvd wrap),
      Cmd.after_stopped _ _ (by rfl), Cmd.after_stopped _ _ (by rfl)]
    rfl
  intro h
  have eq := h (arguments a b) rfl
  change Prob.pushforward Result.closed _ = Prob.pushforward Result.closed _ at eq
  rw [Kuno.Sampling.Examples.draws_law a b ha hb, fault, Prob.pushforward_pure,
    Prob.pushforward_pushforward] at eq
  have impossible := congrFun eq (.fault .divideZero, #[])
  simp [Prob.pushforward, Weight.pure_apply, Kuno.Sampling.Examples.pair,
    Kuno.Sampling.Examples.pairResult, Result.closed] at impossible

-- Compare the same program with and without explicit exhaustion annotations.
-- Both branches, the loop invariant, and the final reply use local rules.
private def repeated (annotate : Bool) : Program 4 sig where
  body :=
    let k := if annotate then OnEmpty.need "Save" [v%0] else .unspecified
    .seq (.loop (.lt v%0 (.lit 3))
      (.seq (.branch (.eq v%0 (.lit 0)) (.uniform i%1 (.lit 3) k) (.word i%1 k))
        (.op (.set i%0 (.add v%0 (.lit 1))))))
      (.done "Sample" [v%0])
  checked := by cases annotate <;> rfl

example : (Kuno.Sampling.Contract.counting (fun _ => True)).Equivalent
    (repeated true) (repeated false) := by
  refine Kuno.Sampling.Contract.Equivalent.ofRelates (R := Eq) (S := Eq)
    (fun _ _ => rfl) ?_ (by rintro _ _ rfl; rfl)
  unfold repeated
  refine Relates.seq (S := Eq) ?_ (Relates.same _)
  refine Relates.loop Eq (fun _ _ h => h) (by rintro _ _ rfl; rfl) ?_ (fun _ _ h _ => h)
  refine Relates.seq (S := Eq) ?_ (Relates.op (by rintro _ _ rfl; rfl))
  refine Relates.branch (by rintro _ _ ⟨rfl, _⟩; rfl) ?_ ?_
  · apply Relates.uniform
    · rintro _ _ ⟨⟨rfl, _⟩, _⟩
      rfl
    · rintro _ _ ⟨⟨rfl, _⟩, _⟩ _
      exact ⟨by change 0 < (3 : Nat); decide, rfl⟩
    · rintro _ _ ⟨⟨rfl, _⟩, _⟩ _ _ _
      rfl
    · exact fun _ _ h _ => h.1.1
  · apply Relates.word
    · rintro _ _ ⟨⟨rfl, _⟩, _⟩
      rfl
    · rintro _ _ ⟨⟨rfl, _⟩, _⟩ _ _
      rfl
    · exact fun _ _ h _ => h.1.1

-- A different frame can add scratch space while exposing the same result.
kuno sampler withScratch given 4 returns Face(Word) where
  var x tmp
  tmp ← uniform(6)
  x := tmp
  return Face(x)

example : die.law initial = withScratch.law initial := by
  let left : State 4 die.shape := { store := initial }
  let right : State 4 withScratch.shape := { store := initial }
  let agree := fun (s : State 4 die.shape) (t : State 4 withScratch.shape) =>
    ∃ i, s = accept left die.slots.x i ∧ t = accept right withScratch.slots.tmp i
  have proof : Relates (fun s t => s = left ∧ t = right) die.body withScratch.body
      (fun s t => s.result = t.result) := by
    simp only [die, withScratch, Cmd.block, Cmd.done]
    refine Relates.seq (S := agree) ?_ ?_
    · apply Relates.uniform
      · rintro _ _ ⟨rfl, rfl⟩
        rfl
      · rintro _ _ ⟨rfl, rfl⟩ _
        exact ⟨by decide, rfl⟩
      · rintro _ _ ⟨rfl, rfl⟩ _ i _
        exact ⟨i, rfl, rfl⟩
      · rintro _ _ ⟨rfl, rfl⟩ h
        contradiction
    · rintro _ _ ⟨i, rfl, rfl⟩
      simp only [Cmd.run, Cmd.interpret, Prob.sem_seq, Prob.sem_assign, Weight.pure_bind]
      exact Prob.Coupled.pure rfl
  obtain ⟨_, cert⟩ := relates_iff_refines.mp proof
  refine cert.observe (s := left) (t := right) (f := State.result) (g := State.result) ?_ ?_
  · exact (Boundary.related (fun s t => s = left ∧ t = right)).row ⟨(left,right), rfl, rfl⟩
  · intro xy
    simp only [Boundary.related, Boundary.points, Prob.pushforward_pure, xy.property]

end Fresh

/-! A cut between two independent bit draws. One program already has x and
the other already has y. Each must still draw the missing coordinate. -/

namespace PrivateDraws
open RelOL RelOL.Prob
noncomputable section

private abbrev Bit := Fin 2
private def coin := Kuno.uniform 2
private theorem fair : Weight.IsProbability coin := Kuno.uniform_prob (by decide)

private def drawY (x : Bit) : Weight (Bit × Bit) := pushforward (fun y => (x,y)) coin
private def drawX (y : Bit) : Weight (Bit × Bit) := pushforward (fun x => (x,y)) coin

private def pending : Boundary Unit Bit Bit :=
  ⟨fun _ => coin, fun _ => coin, fun _ => fair, fun _ => fair⟩

private def output : Boundary (Bit × Bit) (Bit × Bit) (Bit × Bit) := .points id id

-- Neither state is a point at the cut. Exchange the order of the two finite sums.
example : Refines pending drawY drawX output (fun _ => Weight.bind coin drawY) := by
  refine Refines.ofRows (fun x => ?_) (fun _ => ?_) (fun _ => ?_)
  · rw [drawY, Weight.IsSubprob, mass_pushforward]
    exact fair.isSubprob
  · exact (Weight.bind_pure _).symm
  · change Weight.bind coin drawX = Weight.bind (Weight.bind coin drawY) Weight.pure
    rw [Weight.bind_pure]
    exact Draw.move coin coin (fun y x => Weight.pure (x,y))

-- Fix x. Every mixture of right states still draws x afresh. Its first
-- coordinate cannot equal the left point mass, regardless of how y is chosen.
private theorem noMix (x : Bit) (d : Weight Bit) (hd : Weight.IsProbability d) :
    drawY x ≠ Weight.bind d drawX := by
  intro h
  have eq := congrArg (pushforward Prod.fst) h
  have fixed : pushforward Prod.fst (drawY x) = Weight.pure x := by
    rw [drawY, pushforward_pushforward, pushforward]
    exact Weight.bind_const_of_isProbability _ fair (Weight.pure x)
  have fresh (y : Bit) : pushforward Prod.fst (drawX y) = coin := by
    rw [drawX, pushforward_pushforward, pushforward]
    exact Weight.bind_pure _
  simp only [fixed, pushforward_bind, fresh, Weight.bind_const_of_isProbability _ hd] at eq
  have mismatch := congrFun eq (1 - x)
  fin_cases x <;> norm_num [Weight.pure_apply, coin, Kuno.uniform] at mismatch
  all_goals exact (ENNReal.inv_ne_zero.mpr (by simp)) mismatch.symm

-- Neither point relations nor one-sided reconstruction can justify this cut.
example (x y : Bit) : ¬ Coupled Eq (drawY x) (drawX y) := by
  intro h
  exact noMix x _ (Weight.isProbability_pure y)
    ((coupled_eq_iff.mp h).trans (Weight.pure_bind y drawX).symm)

example : ¬ ∃ (r : Bit → Weight Bit) (hr : ∀ x, Weight.IsProbability (r x))
    (k : Bit → Weight (Bit × Bit)), Refines (.reconstruct r hr) drawY drawX output k := by
  rintro ⟨r, hr, k, h⟩
  apply noMix 0 _ (hr 0)
  simpa only [Boundary.reconstruct, Weight.pure_bind] using (h.left 0).trans (h.right 0).symm

-- An implementation may reveal an independent y that it drew earlier.
private theorem drawY_prob (x : Bit) : Weight.IsProbability (drawY x) := by
  rw [drawY, Weight.IsProbability, mass_pushforward]
  exact fair

example : Refines (.reconstruct drawY drawY_prob) drawY Weight.pure
    (.reconstruct Weight.pure Weight.isProbability_pure) drawY := by
  rw [Refines.reconstruct_iff _ _ (fun x => (drawY_prob x).isSubprob), quad_lifted_iff]
  intro x
  rfl

-- The branch for one is unreachable here. Its two arms disagree even
-- on their first coordinate. A split must not require its simulation.
example :
    Refines ((Boundary.points (id : Bit → Bit) id).mix
      (fun _ : Unit => Weight.pure 0) (fun _ => Weight.isProbability_pure _))
      drawY (fun x => if x = 0 then drawY x else drawX x)
      output (fun _ => Weight.bind (Weight.pure 0) drawY) := by
  apply Refines.ofCases (step := fun _ => drawY)
  · exact fun _ a _ => (drawY_prob a).isSubprob
  · intro _ a _
    exact (Weight.pure_bind a drawY).trans (Weight.bind_pure _).symm
  · intro _ a ha
    rw [Algebra.Weighted.eq_of_mem_support_pure ha]
    simp only [Boundary.points, output, Weight.pure_bind, id_eq, ↓reduceIte]
    exact (Weight.bind_pure _).symm

-- The optimized loop uses the saved bit as the next public answer, then
-- refreshes the cache. Only the public bit decides whether to continue.
private def cache := Boundary.reconstruct drawY drawY_prob
private def fresh := loopSem (fun x : Bit => x = 0) (fun _ => coin)
private def cached := loopSem (fun p : Bit × Bit => p.1 = 0) (fun p => drawY p.2)

private theorem nextBit : Refines cache fresh cached cache fresh := by
  apply Refines.loop (fun _ => fair.isSubprob)
  · intro x u hu
    rw [Algebra.Weighted.eq_of_mem_support_pure hu]
  · intro x p hp
    change p ∈ Weight.support (Weight.bind coin (fun y => Weight.pure (x,y))) at hp
    rw [Weight.mem_support_bind_iff] at hp
    obtain ⟨y, _, h⟩ := hp
    rw [Algebra.Weighted.eq_of_mem_support_pure h]
  · intro x _
    exact (Weight.pure_bind x _).trans (Weight.bind_pure _).symm
  · intro x _
    change Weight.bind (drawY x) _ = Weight.bind coin drawY
    rw [drawY, bind_pushforward]

-- Mix over the initial public bit and expose the joint exit law with
-- the cache still present. Neither step needs another loop invariant.
example : Refines (cache.mix (fun _ : Unit => coin) (fun _ => fair)) fresh cached
    (.points Prod.fst id) (fun _ => Weight.bind (Weight.bind coin fresh) drawY) := by
  apply (nextBit.cases (fun _ : Unit => coin) (fun _ => fair)).change drawY drawY_prob
  · intro x
    change Weight.pure x = pushforward Prod.fst (drawY x)
    rw [drawY, pushforward_pushforward, pushforward]
    exact (Weight.bind_const_of_isProbability _ fair (Weight.pure x)).symm
  · exact fun x => (Weight.bind_pure _).symm

-- Copying x gives a fair second bit marginally, but fails conditional on x.
example : ¬ ∃ k, Refines (.points id (fun x => (x,x))) drawY Weight.pure output k := by
  rintro ⟨k, h⟩
  have eq := (h.left 0).trans (h.right 0).symm
  simp only [Boundary.points, id_eq, Weight.pure_bind] at eq
  have mismatch := congrFun eq (0,1)
  norm_num [drawY, pushforward, Weight.bind_apply, tsum_fintype, Fin.sum_univ_two,
    Weight.pure_apply, coin, Kuno.uniform] at mismatch

end
end PrivateDraws

/-! The same two local theorems under different callers. -/

namespace Context
open RelOL
open RelOL.Prob hiding Cmd
open Kuno.Sampling.Examples (collectPairs collectFused collect_closed dependent fused fused_closed)
open Kuno.Sampling.Examples.Batch

private def enabled : Test 4 collectPairs.shape := .neg (.eq v%0 (.lit 0))
private def more : Test 4 collectPairs.shape :=
  .both (.lt v%1 (.len i%0)) (.eq v%2 (.lit 1))

private abbrev pairs : Code := Fusion.separate i%3 i%4 3 (.lit 4)
private abbrev ranks : Code := Fusion.pack i%3 i%4 3 4
private theorem pack : pairs ≃[live] ranks := by kuno_fuse

-- A different second bound leaves its positivity as a local obligation.
example : pairs ≃[live] Fusion.fuse i%3 i%4 i%5 i%6 3 5 (.lit 4) := by
  kuno_fuse
  intro _ _ _
  exact of_decide_eq_true rfl

-- A branch, a loop and a loop with a committed buffer and data-dependent stop.
example : Cmd.branch enabled pairs (.op .skip) ≃[live]
    Cmd.branch enabled ranks (.op .skip) := by kuno_context pack

private def inc : Code := .op (.set i%1 (.add v%1 (.lit 1)))
example : Cmd.loop more (pairs.seq inc) ≃[live] Cmd.loop more (ranks.seq inc) := by
  kuno_context pack

private def save : Code := .op (.store i%0 v%1 v%4)
example : Cmd.loop more (pairs.seq (save.seq inc)) ≃[live]
    Cmd.loop more (ranks.seq (save.seq inc)) := by kuno_context pack

private def stop : Code :=
  .branch (.eq v%4 (.lit 0)) (.op (.set i%2 (.lit 0))) (.op .skip)
private def adaptive (draw : Code) :=
  Cmd.branch enabled (.loop more (draw.seq (save.seq (inc.seq stop)))) (.op .skip)

example : adaptive pairs ≃[live] adaptive ranks := by
  unfold adaptive
  kuno_context pack

example (k : Nat) (hk : 0 < k) (fit : 3 * k < 2 ^ 4) :
    adaptive reference ≃[live] adaptive (optimized k) := by
  unfold adaptive
  kuno_context (optimize k hk fit)

-- The optimized loop can also group two fused visits. The second visit
-- checks the updated stop flag and buffer index before drawing again.
example (k : Nat) (hk : 0 < k) (fit : 3 * k < 2 ^ 4) :
    let tail := save.seq (inc.seq stop)
    Cmd.loop more (reference.seq tail) ≃[live]
      Cmd.loop more (((optimized k).seq tail).group more) := by
  intro tail
  have visit : reference.seq tail ≃[live] (optimized k).seq tail := by
    kuno_context (optimize k hk fit)
  apply Relates.groupLeft
  apply Relates.loopEdit (by decide)
  unfold Cmd.group
  apply Relates.append visit
  kuno_context visit

-- Reuse dependent fusion in the single enabled branch without the outer loop.
example : Cmd.branch enabled reference (.op .skip) ≃[live]
    Cmd.branch enabled (optimized 5) (.op .skip) := by
  kuno_context (optimize 5 (by decide) (by decide))

-- A loop which does no stores preserves the caller's entire buffer.
example (s t : State 4 collectPairs.shape)
    (h : t ∈ Weight.support ((Cmd.loop more ranks).run s)) :
    t.store.mem[0] = s.store.mem[0] :=
  (Cmd.loop more ranks).stable (l := .buffer i%0) (by decide) s t h

-- A caller may also preserve an arbitrary relation on an untouched
-- private slot. The ordinary live view says nothing about this slot.
example (P : Word 4 → Word 4 → Prop) :
    Relates (fun s t => LiveEq live s t ∧ P s.store.slot[5] t.store.slot[5]) pairs ranks
      (fun s t => LiveEq live s t ∧ P s.store.slot[5] t.store.slot[5]) :=
  pack.protect (.slot i%5) (by decide) (by decide) P

open scoped ENNReal

-- Recovery with three ranks. One direct hit and one fallback ticket
-- require a fallback probability of 1/5 to attain the target of 2/5.
example (p : ℝ≥0∞) : 1 + p = 3 * (2 / 5) ↔ p = 1 / 5 := by
  simpa using (Draw.fallback_iff (k := 3) (a := 1) (b := 1) (d := 2) (D := 5)
    (by decide) (by decide) p)

-- Two direct hits would exceed the target for every fallback.
example (p : ℝ≥0∞) : 2 + p ≠ 3 * (1 / 2) := by
  simpa using (Draw.fallback_iff (k := 3) (a := 2) (b := 1) (d := 1) (D := 2)
    (by decide) (by decide) p)

-- The tactic must leave an obligation if the product wraps or the rank escapes.
example : True := by
  fail_if_success
    have invalid : reference ≃[live] optimized 6 := by kuno_fuse
  fail_if_success
    have invalid : reference ≃[insert i%5 live] optimized 5 := by kuno_fuse
  trivial

-- A read of the residual in the suffix invalidates the frame proof.
private def leak : Code := .op (.store i%0 v%1 v%5)
example : ¬ leak.liveIn live ⊆ live := by decide
example : ¬ Fusion.Safe (leak.liveIn live) i%4 i%5 i%6 (.add v%3 (.lit 1) : Expr 4 _) :=
  fun h => h.rank (by decide)

-- The previous x matters at the first return. The previous rank only
-- matters at the next visit. This demands a second backwards pass.
private def carried : Code := .block [
  .op (.set i%4 v%3), .op (.set i%3 v%5), .uniform i%5 (bound 2)]

#guard i%5 ∉ carried.liveIn {i%4}
#guard i%5 ∈ (Cmd.loop more carried).liveIn {i%4}

-- Even a dead destination can fault on a zero bound. A checkpoint sees
-- the value of its field before the draw overwrites that slot.
#guard i%0 ∈ (Cmd.uniform (w := 4) (g := collectPairs.shape) i%3 v%0).liveIn ∅
#guard i%3 ∈ (Cmd.word (w := 4) (g := collectPairs.shape) i%3 (.need "Save" [v%3])).liveIn ∅

example : ¬ ((Cmd.uniform i%3 v%0 : Code) ≃[∅] Cmd.op .skip) := by
  let s : State 4 collectPairs.shape := { store := Kuno.Sampling.Examples.initial }
  intro edit
  have eq := edit s s (.refl _ _)
  rw [Cmd.run_invalid (by rfl) (by rfl)] at eq
  have pair := (Coupled.pure_left_iff.mp eq).2 s (by
    change s ∈ Weight.support (Weight.pure s)
    simp)
  have impossible : Control.fault .divideZero = (Control.running : Control 4) := pair.control
  contradiction

-- High halves distinguish 10 from 2 and 15 from 7. Only the middle
-- rank needs another word. Each completed call retains the proposal.
open Kuno.Sampling.Examples (recover)
#guard (recover.lower (some "Empty")).run 64 [7,0] [] ==
  some ⟨.done "Recovered" [7,0], #[], 0⟩
#guard (recover.lower (some "Empty")).run 64 [7,1] [] ==
  some ⟨.need "Empty" [], #[], 0⟩
#guard (recover.lower (some "Empty")).run 64 [7,2] [] ==
  some ⟨.done "Recovered" [7,1], #[], 0⟩

-- Both closed laws lift to checked word programs under fresh input.
example : (Kuno.Sampling.Contract.closed (fun _ => True)).freshOnly.Equivalent
    (dependent.lower (some "Empty")).body (fused.lower (some "Empty")).body :=
  fused_closed.lower (dependent.lower_ok (some "Empty")) (fused.lower_ok (some "Empty"))

example : (Kuno.Sampling.Contract.closed (fun _ => True)).freshOnly.Equivalent
    (collectPairs.lower (some "Empty")).body (collectFused.lower (some "Empty")).body :=
  collect_closed.lower (collectPairs.lower_ok (some "Empty")) (collectFused.lower_ok (some "Empty"))

-- Bin all pairs in lexicographic order, then checkpoints, then failures
-- (including timeout, a wrong payload, a fault or an out-of-range pair).
private def histogram {g : Shape} (entry : Entry 4 g) (len : Nat) : Array Nat :=
  let ws := List.finRange 16
  let tapes := (List.range len).foldl (fun ts _ =>
    ts.flatMap fun t => ws.map fun u => u :: t) ([[]] : List (Tape 4))
  tapes.foldl (fun counts tape =>
    let index := match entry.run 64 [] tape with
      | some ⟨.done "Pair" [x,y], _, _⟩ =>
        let a := x.toNat
        if a < 3 && y.toNat ≤ a then a * (a + 1) / 2 + y.toNat else 7
      | some ⟨.need "Empty" [], _, _⟩ => 6
      | _ => 7
    counts.modify index (· + 1)) (Array.replicate 8 0)

#guard histogram (dependent.lower (some "Empty")) 1 == #[0,0,0,0,0,0,16,0]
#guard histogram (fused.lower (some "Empty")) 1 == #[5,2,2,1,1,1,4,0]
#guard histogram (dependent.lower (some "Empty")) 2 == #[80,40,40,25,25,25,21,0]
#guard histogram (fused.lower (some "Empty")) 2 == #[85,42,42,27,27,27,6,0]

#guard (collectFused.lower (some "Empty")).run 96 [0] [] #[#[9,8]] ==
  some ⟨.done "Count" [0], #[#[9,8]], 0⟩
#guard (collectFused.lower (some "Empty")).run 96 [1] [1] #[#[9,8]] ==
  some ⟨.done "Count" [1], #[#[0,8]], 1⟩

end Context

/-! Generating certified programs from the source and a schedule. -/

namespace Scheduled
open Kuno.Sampling.Examples

private def rejection {w : Nat} {g : Shape} (p : Program w g) (script : Schedule.Script g) :
    Option String :=
  match Schedule.checked p script with
  | .error msg => some msg
  | .ok _ => none

#guard rejection dependent (fusePair dependent.slots.x 6) ==
  some "'pair': fused bound 3 * 6 = 18 does not fit in 4 bits"
#guard rejection dependent (fusePair dependent.slots.x 0) ==
  some "'pair': fusion factor must be positive"
#guard rejection dependent (fusePair dependent.slots.y 5) ==
  some "'pair': expected two adjacent bounded draws"
#guard rejection dependent (fusePair dependent.slots.x 5 ++ [.fuse "pair" 2]) ==
  some "unknown or stale cursor 'pair'"

-- The second pair overwrites both temps before reading them. The scheduler
-- must move its cursor past two extra commands inserted by the first edit.
kuno sampler twoPairs given 4 returns Four(Word, Word, Word, Word) where
  var x y u v
  x ← uniform(3)
  y ← uniform(x + 1)
  u ← uniform(2)
  v ← uniform(4)
  return Four(x, y, u, v)

private def both := twoPairs.optimize
  [.find "first" (.draw twoPairs.slots.x), .find "last" (.draw twoPairs.slots.u),
   .fuse "first" 5, .pack "last"]

example : (Kuno.Sampling.Contract.closed (fun _ => True)).Equivalent twoPairs both.target :=
  both.correct

-- Check actual emission, including allocation, splicing and the second edit.
#guard both.target.body ==
    (Fusion.fuse i%0 i%1 i%2 i%3 3 5 (.add v%0 (.lit 1))).append
      ((Fusion.pack i%2 i%3 2 4).append (.done "Four" [v%0, v%1, v%2, v%3]))

private def first := twoPairs.optimize (fusePair twoPairs.slots.x 5)
private def last := first.target.optimize [.find "last" (.draw twoPairs.slots.u), .pack "last"]
#guard (first.follow last).target.body == both.target.body

-- A pair can occupy the entire else arm. The earlier arm must stay untouched.
kuno sampler choosePair (flag : Word) given 4 returns Pair(Word, Word) where
  var x y
  if flag = 0 then
    x ← uniform(3)
    y ← uniform(4)
  else
    x ← uniform(2)
    y ← uniform(3)
  return Pair(x, y)

private def secondArm := choosePair.optimize
  [.find "second" (.draw choosePair.slots.x) (some 1), .pack "second"]

#guard secondArm.target.body ==
  .seq (.branch (.eq v%0 (.lit 0))
    (Fusion.separate i%1 i%2 3 (.lit 4)) (Fusion.pack i%1 i%2 2 3))
    (.done "Pair" [v%1, v%2])

-- The only other local is read on a later iteration, even though no
-- instruction after this pair in the current body reads its old value.
kuno sampler carried given 4 returns Done() scratch 1 where
  var flag x y
  flag := 1
  while flag = 1 do
    x ← uniform(3)
    y ← uniform(x + 1)
    if y = 0 then flag := 0
  return Done()

#guard rejection carried (fusePair carried.slots.x 5) ==
  some "'pair': fusion needs two dead local slots"

kuno sampler saved given 4 returns Pair(Word, Word) requests Save(Word) scratch 2 where
  var x y
  x ← uniform(3)
  y ← uniform(x + 1) or need Save(x)
  return Pair(x, y)

#guard rejection saved (fusePair saved.slots.x 5) ==
  some "'pair': fusion cannot replace an explicit checkpoint"

-- The first bound restricts x to [0,2], so adding two cannot wrap.
kuno sampler offset given 4 returns Pair(Word, Word) scratch 2 where
  var x y
  x ← uniform(3)
  y ← uniform(x + 2)
  return Pair(x, y)

#guard (Schedule.checked offset (fusePair offset.slots.x 5)).isOk

kuno sampler wrapOffset given 4 returns Pair(Word, Word) scratch 2 where
  var x y
  x ← uniform(3)
  y ← uniform(x + 14)
  return Pair(x, y)

#guard rejection wrapOffset (fusePair wrapOffset.slots.x 5) ==
  some "unproved bound, use Session.finish"

-- Independent intervals forget the correlation between the two uses of x.
kuno sampler correlated given 4 returns Pair(Word, Word) scratch 2 where
  var x y
  x ← uniform(3)
  y ← uniform((x + 1) - x)
  return Pair(x, y)

#guard rejection correlated (fusePair correlated.slots.x 5) ==
  some "unproved bound, use Session.finish"

private def manual := (correlated.prepare (fusePair correlated.slots.x 5)).finish (by
  change Schedule.Solved [Schedule.Positive correlated.slots.x 3
    (.sub (.add v%0 (.lit 1)) v%0 : Expr 4 _)]
  intro p hp
  obtain rfl := List.mem_singleton.mp hp
  intro s _ i
  fin_cases i <;> simp [Expr.eval, accept, Store.put])

example : (Kuno.Sampling.Contract.closed (fun _ => True)).Equivalent correlated manual.target :=
  manual.correct

kuno sampler masked (a : Word) given 64 returns Pair(Word, Word) where
  var x y
  x ← uniform((a &&& 255) + 1)
  y ← uniform((a >>> 3) + 1)
  return Pair(x, y)

#guard (Schedule.checked masked [.find "pair" (.draw masked.slots.x), .swap "pair"]).isOk

-- Cursors on memory effects, assignments and tests in the surviving suffix
-- must still point to those instructions, even after fusion adds a branch.
private def tracked : Except String Bool := do
  let s ← Schedule.run collectPairs
    ([.find "save" (.store collectPairs.buffers.xs),
      .find "inc" (.assign collectPairs.slots.i) (some 1),
      .find "stop" .branch (some 1)] ++ fusePair collectPairs.slots.x 5)
  let save ← s.focus "save"
  let inc ← s.focus "inc"
  let stop ← s.focus "stop"
  return save.code == .op (.store i%0 v%1 (.add (.add (.add v%3 v%3) v%3) v%4)) &&
    inc.code == .op (.set i%1 (.add v%1 (.lit 1))) &&
    stop.code == .branch (.eq v%4 (.lit 0)) (.op (.set i%2 (.lit 0))) (.op .skip)

#guard tracked.toOption == some true

-- Grouping duplicates the body. Stale or ambiguous references must fail.
#guard rejection collectPairs [.find "x" (.draw collectPairs.slots.x), .find "loop" .loop,
    .group "loop", .fuse "x" 5] == some "unknown or stale cursor 'x'"
#guard rejection collectPairs [.find "loop" .loop, .group "loop",
    .find "x" (.draw collectPairs.slots.x)] ==
  some "'x': ambiguous selection, specify the occurrence"
#guard (Schedule.checked collectPairs [.find "loop" .loop, .group "loop",
    .find "x" (.draw collectPairs.slots.x) (some 1), .fuse "x" 5]).isOk

-- The script preserves memory under independent refill. Grouping also
-- rechecks the sampled stop flag on a short, concrete tape.
example : (Kuno.Sampling.Contract.closed (fun _ => True)).freshOnly.Equivalent
    (collectPairs.lower (some "Empty")).body (collectGrouped.target.lower (some "Empty")).body :=
  collectGrouped.correct.lower (collectPairs.lower_ok (some "Empty"))
    (collectGrouped.target.lower_ok (some "Empty"))

#guard (collectGrouped.target.lower (some "Empty")).run 128 [1] [1] #[#[9,8]] ==
  some ⟨.done "Count" [1], #[#[0,8]], 1⟩

-- A rule outside the scheduler can shrink a pair to one command. The
-- cursor on the suffix follows the surviving branch after the splice.
private def discardFirst {g : Shape} : Schedule.Rule g where
  region := .adjacent
  rewrite L
    | .seq (.uniform x (.lit v) .unspecified) b => do
      let ⟨pos⟩ ← Schedule.Rule.check (0 < v.toNat) "invalid bound"
      let ⟨dead⟩ ← Schedule.Rule.check (x ∉ b.liveIn L) "still needed"
      return .proved b (by
        intro s t h
        have edit := (Transform.drop x v pos dead).suffix b s t h
        simpa [Cmd.run, Cmd.interpret, State.perform, Op.eval] using edit)
    | _ => .error "not a constant draw"

kuno sampler overwritten given 4 returns Pick(Word) where
  var x
  x ← uniform(3)
  x ← uniform(4)
  if x < 2 then return Pick(0)
  return Pick(x)

private def shrunk : Except String Bool := do
  let s ← Schedule.run overwritten [.find "cut" .branch,
    .find "first" (.draw overwritten.slots.x) (some 0), .applyRule "first" discardFirst]
  return (← s.focus "cut").code == .branch (.lt v%0 (.lit 2)) (.done "Pick" [.lit 0]) (.op .skip)

#guard shrunk.toOption == some true
#guard (Schedule.checked overwritten [.find "x" (.draw overwritten.slots.x) (some 0), .drop "x"]).isOk
#guard rejection overwritten [.find "x" (.draw overwritten.slots.x) (some 1), .drop "x"] ==
  some "'x': draw is still live"
#guard rejection overwritten [.find "x" (.draw overwritten.slots.x) (some 0), .swap "x"] ==
  some "'x': the draws overwrite the same slot"
#guard rejection dependent [.find "x" (.draw dependent.slots.x), .swap "x"] ==
  some "'x': second bound depends on the first answer"
#guard rejection draws [.find "x" (.draw draws.slots.x), .swap "x"] ==
  some "'x': expected two open draws"
#guard rejection saved [.find "y" (.draw saved.slots.y), .drop "y"] ==
  some "'y': expected a positive constant draw without a checkpoint"

kuno sampler openBounds (a b : Word) given 4 returns Pair(Word, Word) where
  var x y
  x ← uniform(a)
  y ← uniform(b)
  return Pair(x,y)

#guard rejection openBounds [.find "x" (.draw openBounds.slots.x), .swap "x"] ==
  some "unproved bound, use Session.finish"

-- Check the generated program against the separately written conditional
-- sampler on every tape of length two, plus the two exhaustion paths.
#guard (List.range 16).all fun i => (List.range 16).all fun j =>
  let xs := [Fin.ofNat 16 i, Fin.ofNat 16 j]
  (delayed.target.lower (some "Empty")).run 96 [] xs ==
    (conditional.lower (some "Empty")).run 96 [] xs
#guard (delayed.target.lower (some "Empty")).run 96 [] [0] == some skipResult
#guard (delayed.target.lower (some "Empty")).run 96 [] [15] == some ⟨.need "Empty" [], #[], 1⟩
#guard rejection conditional [.find "x" (.draw conditional.slots.x), .delay "x"] ==
  some "'x': guard reads the draw"

kuno sampler bothLive (flag : Word) given 4 returns Pick(Word) where
  var x
  x ← uniform(4)
  if flag = 0 then return Pick(x)
  return Pick(x + 1)

#guard rejection bothLive [.find "x" (.draw bothLive.slots.x), .delay "x"] ==
  some "'x': both branches need the draw"

-- Scheduling a swap changes which coordinate is the quotient. A second
-- rule can specialize the division generated by the first one.
private def decoded := choosePair.optimize
  [.find "a" (.draw choosePair.slots.x) (some 1), .swap "a",
   .find "b" (.draw choosePair.slots.y) (some 1), .pack "b",
   .find "div" (.assign choosePair.slots.x), .shift "div"]

#guard decoded.target.body == .seq (.branch (.eq v%0 (.lit 0))
  (Fusion.separate i%1 i%2 3 (.lit 4))
  (.seq (.uniform i%2 (.lit 6)) (Transform.shift i%2 i%1 v%2 ⟨1, by decide⟩)))
  (.done "Pair" [v%1, v%2])
#guard rejection secondArm.target [.find "div" (.assign choosePair.slots.x), .shift "div"] ==
  some "'div': divisor is not a power of two"

kuno sampler clobber (n : Word) given 4 returns Pair(Word, Word) where
  var q
  (q, n) := divRem(n, 2)
  return Pair(q, n)

#guard rejection clobber [.find "div" (.assign clobber.slots.q), .shift "div"] ==
  some "'div': remainder would overwrite the numerator"

#guard Table.compressed.target.body == .seq (.uniform i%0 (.lit 6))
  (.branch (.lt v%0 (.lit 1)) (.done "Choice" [.lit 0])
    (.branch (.lt v%0 (.lit 4)) (.done "Choice" [.lit 2]) (.done "Choice" [.lit 3])))
#guard rejection Table.tickets [.find "t" (.draw Table.tickets.slots.t), .compress "t" 3] ==
  some "'t': ticket threshold 2 is not divisible by 3"
#guard rejection overwritten [.find "t" (.draw overwritten.slots.x) (some 1), .compress "t" 2] ==
  some "'t': a leaf or suffix still observes the original ticket"

-- A dead scratch slot could still be overwritten before the cached draw.
kuno sampler overwrittenCache given 4 returns Done() where
  var x tmp
  x := 1
  while x = 1 do
    x ← uniform(2)
    if x = 1 then tmp := 0
  return Done()

#guard rejection overwrittenCache [.find "l" .loop, .batch "l"] ==
  some "'l': batching needs one private local untouched by the loop"
#guard rejection collectPairs [.find "l" .loop, .batch "l", .batch "l"] ==
  some "'l': paired loop bound does not fit"
-- The quotient can reuse y since the client writes it before reading it.
-- Only the rank has to survive the whole first visit.
#guard (Schedule.checked carried [.find "l" .loop, .recycle "l" 5]).isOk

kuno sampler oneTemp given 4 returns Done() scratch 1 where
  var x
  x := 1
  while x = 1 do
    x ← uniform(3)
    if x = 0 then return Done()
  return Done()

#guard rejection oneTemp [.find "l" .loop, .recycle "l" 5] ==
  some "'l': recycling needs a second dead local for division"
#guard rejection collectPairs [.find "l" .loop, .recycle "l" 0] ==
  some "'l': cache factor must be positive"
#guard rejection shufflePrefix [.find "l" .loop, .batch "l"] ==
  some "'l': expected a loop starting with an open constant draw"

-- A cached rank lives across the first y draw and a memory write. With
-- rank 3 a stop skips the refill. Continuing needs a new x, which can
-- itself reject a word without changing the already committed prefix.
private def cached (xs : Tape 4) :=
  (collectCached.target.lower (some "Empty")).run 200 [1] xs #[#[9,9]]

#guard cached [6,15,1] == some ⟨.done "Count" [2], #[#[4,0]], 3⟩
#guard cached [9,1] == some ⟨.done "Count" [1], #[#[3,9]], 2⟩
#guard cached [9,15] == some ⟨.need "Empty" [], #[#[4,9]], 2⟩
#guard cached [9,15,0,15,1] == some ⟨.done "Count" [2], #[#[4,6]], 5⟩

#guard rejection bitRun [.find "l" .loop, .find "b" (.draw bitRun.slots.x), .batch "l", .drop "b"] ==
  some "unknown or stale cursor 'b'"
#guard (twoBits.target.lower (some "Empty")).run 200 [] [0xffffffffffffffff] #[#[9,9,9,9,9]] ==
  some ⟨.need "Empty" [], #[#[1,1,9,9,9]], 1⟩
#guard (fourBits.target.lower (some "Empty")).run 200 [] [0xffffffffffffffff] #[#[9,9,9,9,9]] ==
  some ⟨.need "Empty" [], #[#[1,1,1,1,9]], 1⟩
#guard (fourBits.target.lower (some "Empty")).run 200 [] [0xd000000000000000] #[#[9,9,9,9,9]] ==
  some ⟨.done "Count" [3], #[#[1,1,0,9,9]], 1⟩

example : True := by
  fail_if_success
    have wrong : (Kuno.Sampling.Contract.counting (fun _ => True)).Equivalent dependent fused :=
      pairPlan.correct
  trivial

end Scheduled

/-! Lowering chooses a finite execution policy explicitly. These checks use
physical tape positions, including failed attempts. -/

namespace Lowered
open Kuno.Sampling.Examples (die draws conditional eager dependent shufflePrefix zeros)
open Kuno.Sampling.Examples (arguments packed packed_closed)

-- The packed proof survives lowering under fresh input on the original domain.
example (a b : Word 64) (ha : 0 < a.toNat) (hb : 0 < b.toNat)
    (fit : a.toNat * b.toNat < 2 ^ 64) :
    (Kuno.Sampling.Contract.closed (fun t => Lowering.trim t = arguments a b)).freshOnly.Equivalent
      draws.lower.body packed.lower.body :=
  (packed_closed a b ha hb fit).lower draws.lower_ok packed.lower_ok

-- A short tape exposes the difference between the two checkpoints.
#guard draws.lower.run 64 [2,3] [1] == some ⟨.need "Second" [0], #[], 1⟩
#guard packed.lower.run 64 [2,3] [1] == some ⟨.done "Pair" [0,0], #[], 1⟩

-- Equality with the word range already overflows the packed bound.
#guard draws.lower.run 64 [2^32,2^32] [0,0] == some ⟨.done "Pair" [0,0], #[], 2⟩
#guard packed.lower.run 64 [2^32,2^32] [0,0] == some ⟨.fault .divideZero, #[], 0⟩


-- An open site requires a caller-supplied exit. A duplicate tag is invalid.
#guard die.lower?.isNone
#guard (draws.lower? (some "First")).isNone
#guard (die.lower (some "Empty")).run 64 [] [0,0] == some ⟨.need "Empty" [], #[], 2⟩
#guard (die.lower (some "Empty")).run 64 [] [0,0,15] == some ⟨.done "Face" [5], #[], 3⟩
#guard (dependent.lower (some "Empty")).run 64 [] [15,0,15] ==
  some ⟨.done "Pair" [2,2], #[], 3⟩

-- The two fresh-equivalent samplers can disagree on a short tape.
#guard (eager.lower (some "Empty")).run 64 [] [0] == some ⟨.need "Empty" [], #[], 1⟩
#guard (conditional.lower (some "Empty")).run 64 [] [0] == some ⟨.done "Skip" [], #[], 1⟩

-- The destination is also the bound and a checkpoint field.
#guard Named.overwrite.lower.run 64 [6] [0,0] == some ⟨.need "Save" [6], #[], 2⟩
#guard Named.overwrite.lower.run 64 [6] [0,15] == some ⟨.done "Value" [5], #[], 2⟩
#guard Named.overwrite.lower.run 64 [0] [] == some ⟨.fault .divideZero, #[], 0⟩
#guard draws.lower.run 64 [3,0] [0,1] == some ⟨.fault .divideZero, #[], 2⟩
#guard draws.lower.run 64 [3,3] [0,2^63,0] == some ⟨.need "Second" [1], #[], 3⟩

-- All 16 bounds on all 273 tapes of length at most two, including zero.
private def overwriteSpec (x : Word 4) (xs : Tape 4) : Result 4 :=
  if x = 0 then ⟨.fault .divideZero, #[], 0⟩
  else
    let r := Kuno.scan x.toNat 0 xs
    match r.1 with
    | none => ⟨.need "Save" [x], #[], r.2⟩
    | some i => ⟨.done "Value" [.ofNat 4 i], #[], r.2⟩

#guard
  let ws := List.finRange 16
  let tapes : List (Tape 4) :=
    [[]] ++ ws.map (fun x => [x]) ++ ws.flatMap (fun x => ws.map fun y => [x,y])
  ws.all fun word =>
    let n : Word 4 := .ofFin word
    tapes.all fun xs => Named.overwrite.lower.run 64 [n] xs == some (overwriteSpec n xs)

-- A retry and an accepted swap precede this incomplete shuffle.
#guard shufflePrefix.lower.run 64 [3] [0,1] #[#[0,1,2]] ==
  some ⟨.need "Prefix" [2], #[#[2,1,0]], 2⟩
#guard shufflePrefix.lower.run 64 [3] [0,1,2] #[#[0,1,2]] ==
  some ⟨.done "Complete" [1], #[#[1,2,0]], 3⟩

-- The lifted law applies inside loops, with mutable memory and on raw words.
open RelOL.Prob

example (t : State 4 (Lowering.frame conditional.shape (some "Empty"))) :
    ∃ r, Exec (conditional.lower (some "Empty")).body t r :=
  Program.lower_total (conditional.lower_ok (some "Empty"))
    (by simp [conditional, Cmd.LoopFree, Cmd.block, Cmd.done]) t

example : pushforward Result.closed (freshLaw shufflePrefix.lower.body
    (Lowering.extend Kuno.Sampling.Examples.three)) =
    pushforward (Result.closed ∘ Kuno.Sampling.Examples.shuffled) (Kuno.Logic.flat _) := by
  rw [Program.lower_closed shufflePrefix.lower_ok, Lowering.trim_extend,
    Kuno.Sampling.Examples.shuffle_law, pushforward_pushforward]
  rfl

example (t : Store 64 (Lowering.frame zeros.shape none)) :
    freshLaw zeros.lower.body t = freshLaw Programs.geo.body (Lowering.trim t) := by
  rw [Program.lower_counting zeros.lower_ok (by simp [zeros, Cmd.OneWord, Cmd.block, Cmd.done]),
    Kuno.Sampling.Examples.zeros_law]
  rfl

end Lowered

/-! Check the user-facing diagnostics, including failures under control flow. -/

/-- error: 'x' may be uninitialized here -/
#guard_msgs in
kuno sampler badBranch (n : Word) given 8 returns Value(Word) where
  var x
  if 0 < n then x ← word
  return Value(x)

/-- error: 'x' may be uninitialized here -/
#guard_msgs in
kuno sampler badLoop (n : Word) given 8 returns Value(Word) where
  var x
  while n > 0 do
    x ← uniform(n)
    n := n - 1
  return Value(x)

/-- error: 'x' may be uninitialized here -/
#guard_msgs in
kuno sampler badSave given 8 returns Value(Word) requests Save(Word) where
  var x
  x ← uniform(5) or need Save(x)
  return Value(x)

/-- error: cannot write to read-only buffer 'xs' -/
#guard_msgs in
kuno sampler badWrite (xs : ROBuffer) given 8 returns Done() where
  xs[0] := 2
  return Done()

/-- error: uniform bound 17 does not fit in 4 bits -/
#guard_msgs in
kuno sampler tooLarge (n : Word) given 4 returns Done() where
  n ← uniform((17))
  return Done()

/-- error: use 'word' to draw from the full 4-bit range -/
#guard_msgs in
kuno sampler fullRange (n : Word) given 4 returns Done() where
  n ← uniform(16)
  return Done()

/-- error: uniform bound must be positive -/
#guard_msgs in
kuno sampler zeroBound (n : Word) given 8 returns Done() where
  n ← uniform(0)
  return Done()

/-- error: literal 256 does not fit in 8 bits -/
#guard_msgs in
kuno sampler truncated given 8 returns Value(Word) where
  return Value(256)

/-- error: undeclared result 'Unexpected' -/
#guard_msgs in
kuno sampler badExit given 8 returns Done() where
  return Unexpected()

/-- error: checkpoint 'Saved' expects 1 field, got 0 -/
#guard_msgs in
kuno sampler badArity (n : Word) given 8 returns Done() requests Saved(Word) where
  n ← word or need Saved()
  return Done()

/-- error: sampler can reach the end without returning a result -/
#guard_msgs in
kuno sampler fallThrough (n : Word) given 8 returns Done() where
  if n > 0 then return Done()

/-- error: duplicate sampler variable 'n' -/
#guard_msgs in
kuno sampler duplicate (n : Word) given 8 returns Done() where
  var n
  return Done()

/-- error: shift must be below 8 -/
#guard_msgs in
kuno sampler badShift (n : Word) given 8 returns Value(Word) where
  return Value(n >>> 8)

/-- error: the two destinations must be distinct -/
#guard_msgs in
kuno sampler aliasedOutputs (n : Word) given 8 returns Done() where
  (n, n) := mulWide(n, n)
  return Done()

/-- error: unknown word variable 'missing' -/
#guard_msgs in
kuno sampler unknown given 8 returns Value(Word) where
  return Value(missing)

/-- error: unreachable command after return -/
#guard_msgs in
kuno sampler unreachable given 8 returns Done() where
  return Done()
  return Done()

/-! Private retries, progress and grouping. -/

namespace InternalSteps
open RelOL
open RelOL.Prob hiding Cmd
open Kuno.Sampling.Examples
open scoped ENNReal

-- The fixed point equation alone cannot certify a reply from a spinning loop.
private noncomputable def spin : Unit → Weight Unit := Weight.pure

example : (∀ s, spin s = 0 + Weight.bind (spin s) spin) ∧
    ¬ Resolve.Progress spin ∧ loopSem (fun _ => True) spin () = 0 := by
  refine ⟨fun s => by simp [spin], ?_, ?_⟩
  · have one (n : Nat) : Resolve.pending spin n () = 1 := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Resolve.pending, show spin () = Weight.pure () from rfl, Weight.expectation_pure]
        exact ih
    intro h
    simpa [one] using h ()
  · have empty (n : Nat) : loopIter (fun _ => True) spin n () = 0 := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [loopIter_succ_pos trivial]
        exact (Weight.pure_bind ..).trans ih
    simp [loopSem, empty]

-- One round can be certain to continue. Across any two the probability
-- of still being pending is at most one half.
private noncomputable def stages : Bool → Weight Bool
  | false => Weight.pure true
  | true => (2 : ℝ≥0∞)⁻¹ • Weight.pure false

example : Resolve.Progress stages := by
  apply Resolve.Progress.blocks 2 (q := (2 : ℝ≥0∞)⁻¹) (by norm_num [ENNReal.inv_lt_one])
  intro a
  cases a <;> simp [Resolve.pending, stages, Weight.expectation_smul]

example : Resolve.Progress (fun n : Nat => if n = 0 then 0 else Weight.pure (n-1)) := by
  apply Resolve.Progress.ranked id
  intro n m h
  split at h
  · exact (h rfl).elim
  · rw [Algebra.Weighted.eq_of_mem_support_pure h]
    simp only [id_eq]
    omega

example : (Kuno.Sampling.Contract.closed (fun s => Lowering.trim s = initial)).freshOnly.Equivalent
    third.lower.body retryThird.lower.body :=
  third_closed.lower third.lower_ok retryThird.lower_ok

#guard third.lower.run 64 [] [7] == some ⟨.done "Coin" [0], #[], 1⟩
#guard retryThird.lower.run 64 [] [7] == some ⟨.need "More" [1], #[], 1⟩
#guard retryThird.lower.run 64 [] [7,0] == some ⟨.done "Coin" [0], #[], 2⟩
#guard retryThird.lower.run 64 [] [7,7,0] == some ⟨.done "Coin" [1], #[], 3⟩

-- Keeping the same flag on rejection violates the actual recurrence
-- at the first phase, even though that loop would still terminate.
open Third in
example : target (false,0) ≠ done (false,0) + (8 : ℝ≥0∞)⁻¹ • target (false,1) := by
  intro bad
  have h := congrFun bad true
  norm_num [target, done, pushforward, tsum_fintype, Fin.sum_univ_succ,
    Weight.pure_apply, Kuno.uniform] at h
  have h8 := congrArg (fun z : ℝ≥0∞ => 8 * z) h
  conv_rhs at h8 => rw [← mul_add, ENNReal.mul_inv_cancel_left (by norm_num) (by simp)]
  have h24 := congrArg (fun z : ℝ≥0∞ => z * 3) h8
  simp only [add_mul, mul_assoc, ENNReal.inv_mul_cancel (by norm_num : (3 : ℝ≥0∞) ≠ 0)
    (by simp)] at h24
  norm_num at h24

-- One iteration remains after the first pair. Every swap reads the
-- previous write. The second test also has to respect faults.
#guard shuffleGrouped.lower.run 256 [4] [1,1,1] #[#[0,1,2,3]] ==
  some ⟨.done "Complete" [1], #[#[1,2,3,0]], 3⟩
#guard shuffleGrouped.lower.run 256 [3] [1] #[#[4]] ==
  some ⟨.fault .bounds, #[#[4]], 1⟩

-- Exhaust all short word prefixes, counting labels and pending prefixes.
private def histogram (n : Nat) : Array Nat :=
  let states := (List.range n).foldl (fun ss _ =>
    ss.flatMap fun s => (List.finRange 16).map (Digits.advance s))
    ([.inl (0,0)] : List Digits.Node)
  states.foldl (fun counts s =>
    counts.modify (s.elim (fun _ => 6) Fin.val) (· + 1)) (Array.replicate 7 0)

#guard histogram 1 == #[5,2,2,1,1,1,4]
#guard histogram 2 == #[85,42,42,28,28,28,3]
#guard histogram 3 == #[1365,682,682,455,455,455,2]
#guard histogram 4 == #[21845,10922,10922,7281,7281,7281,4]

/-! Expected physical reads under independent refill. -/

-- Losing all exit mass cannot turn a word-consuming loop into a free call.
example : Resolve.work spin (fun _ => 1) () = ∞ := by
  have one (n : Nat) : Resolve.pending spin n () = 1 := by
    induction n with
    | zero => rfl
    | succ n ih => simpa [Resolve.pending, spin] using ih
  rw [Resolve.work_unit]
  simp only [one, ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]

-- Zero bounds fault without reading. A stopped continuation consumes nothing.
example : drawWords 4 0 = 0 := rfl
example (s : State 4 die.shape) (off : s.active = false) :
    (Cmd.uniform die.slots.x (bound 6)).work s = 0 ∧
    (Cmd.word die.slots.x).work s = 0 := by simp [Cmd.work, off]

-- The counter of each lowered entry includes the rejected words.
example (t : Store 4 (Lowering.frame dependent.shape (some "Empty")))
    (start : Lowering.trim t = initial) :
    exitWords (freshLaw (dependent.lower (some "Empty")).body t) = 94 / 45 ∧
    exitWords (freshLaw (fused.lower (some "Empty")).body t) = 287 / 225 := by
  rw [Program.lower_words (dependent.lower_ok (some "Empty")) t
      (dependent.probability (by repeat' constructor) _),
    Program.lower_words (fused.lower_ok (some "Empty")) t
      (fused.probability (by repeat' constructor) _), start]
  exact ⟨dependent_words, fused_words⟩

-- A decoder which always returns by word two cannot meet these quotas.
example (d : Fin (16 ^ 2) → Option Digits.Label) (valid : Digits.SoundPrefix d) :
    (3 : ℝ≥0∞) / 256 ≤ pushforward d (Kuno.uniform (16 ^ 2)) none := by
  have lower := Digits.prefix_optimal 2 d valid
  rw [Digits.pending_probability, show Digits.size ((Digits.next^[2]) 0) = 3 from rfl] at lower
  norm_num at lower
  exact lower

-- A client may stop on a bit and retain every earlier bit.
private def logBit (xs : List (Fin 2)) (b : Fin 2) := b :: xs
private def keep (xs : List (Fin 2)) := xs.head? ≠ some 1

example :
    pushforward Prod.fst (((Cache.reference logBit 64).loop (fun a => keep a.1)).run ([],0)) =
    pushforward (fun t => t.1.1)
      (((Cache.cached logBit 64).loop (fun t => keep t.1.1)).run (([],0),0)) :=
  Cache.law logBit keep 64 []

-- Check the empty-cache charge, including both sides of the refill boundary.
example :
    Cache.batch logBit 0 (([], (0 : Fin 64)),0) = 0 ∧
    Cache.batch logBit 1 (([], (0 : Fin 64)),0) = 1 ∧
    Cache.batch logBit 64 (([], (0 : Fin 64)),0) = 1 ∧
    Cache.batch logBit 65 (([], (0 : Fin 64)),0) = 2 := by
  norm_num [Cache.empty_words]

#guard Cache.take logBit ([], (0 : Fin 4)) 13 == (([1],3),6)
#guard Cache.take logBit ([1], (3 : Fin 4)) 6 == (([0,1],2),3)

end InternalSteps

namespace WordSaving
open RelOL
open RelOL.Prob hiding Cmd
open Kuno.Sampling.Examples (initial)
open scoped ENNReal

-- Eliminate a singleton draw. Charge the initial credit when converting
-- a local quantitative proof to a contract on the lowered entries.
kuno sampler request given 4 returns Value(Word) where
  var x
  x ← uniform(1)
  return Value(x)

kuno sampler constant given 4 returns Value(Word) where
  var x
  x := 0
  return Value(x)

private def start : State 4 request.shape := { store := initial }
private def finish (cursor : Nat) : State 4 request.shape :=
  { store := { initial with control := .done "Value" [0] }, cursor }

private theorem reads_one : request.words initial = 1 := by
  simp only [Program.words, request, Cmd.block, Cmd.work, Cmd.done, Weight.expectation]
  change (16 : ℝ≥0∞) / 16 + (∑' u : State 4 request.shape, _ * 0) = _
  simp only [mul_zero, tsum_zero, add_zero]
  exact ENNReal.div_self (by norm_num) (by simp)

private theorem localProof :
    Amortized (.fixed start start) request.body.costed constant.body.costed
      (.fixed (finish 1) (finish 0)) Weight.pure (fun _ => 1) (fun _ => 0) (fun _ => 2) := by
  refine ⟨⟨Weight.isSubprob_pure, ?_, ?_⟩, ?_⟩
  · intro i
    simp only [Boundary.fixed, Boundary.points, Weight.pure_bind, Cmd.costed]
    rw [← Weight.bind_pure (request.body.run start)]
    change request.body.after start Weight.pure = _
    simp only [request, Cmd.block, Cmd.after_seq, Cmd.done, Cmd.after_op]
    rw [Cmd.after_uniform _ (n := 1) (by rfl) rfl (by decide)]
    funext t
    simp only [Weight.bind_apply, tsum_fintype, Fin.sum_univ_one, Kuno.uniform]
    norm_num
    rfl
  · intro i
    simp only [Boundary.fixed, Boundary.points, Weight.pure_bind, Cmd.costed,
      constant, Cmd.block, Cmd.run, Cmd.interpret, sem_seq, sem_assign]
    rfl
  · intro i
    simp only [Boundary.fixed, Boundary.points, Weight.expectation_pure]
    change constant.words initial + 2 + 0 ≤ request.words initial + 1
    have zero : constant.words initial = 0 := by
      simp [Program.words, constant, Cmd.block, Cmd.done, Cmd.work, Weight.expectation]
    rw [zero, reads_one]
    norm_num

example :
    Kuno.Logic.Improves
      (Kuno.Sampling.Contract.closed (fun t => Lowering.trim t = initial)).freshOnly
      (request.lower (some "Empty")).body (constant.lower (some "Empty")).body 1 := by
  apply localProof.improves (ok := fun t => t = initial) (saving := 1)
    (request.lower_ok (some "Empty")) (constant.lower_ok (some "Empty"))
  · rintro _ rfl
    exact ⟨(), rfl, rfl, by norm_num, by simp⟩
  · intro i
    simp only [Boundary.fixed, Boundary.points, pushforward_pure]
    rfl
  · exact fun t _ => request.probability (by repeat' constructor) t
  · rintro _ rfl
    rw [reads_one]
    simp

end WordSaving
