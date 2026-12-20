import Kuno.Samplers.Integers
import Mathlib.GroupTheory.Perm.Fin

/-! # Fisher–Yates shuffling -/

/-!
## Checkpoints and entry points

One transition consumes one word. Rejection leaves the position and array
unchanged. A paired success commits both swaps in order.
-/

namespace Kuno.Shuffle
open Lang Lang.Programs

abbrev Rows := Array (Word 64)
abbrev M := 2 ^ 64

def swap (a : Rows) (i j : Nat) : Rows :=
  (a.setIfInBounds i (a[j]?.getD 0)).setIfInBounds j (a[i]?.getD 0)

@[simp] theorem swap_size (a : Rows) (i j : Nat) : (swap a i j).size = a.size := by
  simp [swap]

def paired (i n : Nat) : Bool := decide (n < 2 ^ 32 ∧ (n-i) % 2 = 0)

def bound (pair : Bool) (i : Nat) := if pair then (i+1)*(i+2) else i+1

theorem bound_pos (p : Bool) (i : Nat) : 0 < bound p i := by
  cases p <;> simp [bound]

theorem pair_room {i n : Nat} (lt : i < n) (h : paired i n) : i + 2 ≤ n ∧ n < 2 ^ 32 := by
  simp only [paired, decide_eq_true_eq] at h
  omega

theorem fits {i n : Nat} (lt : i < n) (hn : n < M) {p : Bool}
    (allowed : p → paired i n) : bound p i < M := by
  cases p with
  | false => exact show i+1 < M from by omega
  | true =>
    obtain ⟨le, small⟩ := pair_room lt (allowed rfl)
    have h := Nat.mul_lt_mul_of_lt_of_lt (show i + 1 < 2 ^ 32 by omega)
      (Nat.lt_of_le_of_lt le small)
    exact h

structure Stage where
  i : Nat
  a : Rows
  deriving DecidableEq, Repr

def Stage.draw (s : Stage) (p : Bool) (r : Nat) : Stage :=
  if p then
    let b := s.i + 2
    ⟨b, swap (swap s.a s.i (r / b)) (s.i+1) (r % b)⟩
  else ⟨s.i + 1, swap s.a s.i r⟩

@[simp] theorem Stage.draw_size (s : Stage) (p : Bool) (r : Nat) :
    (s.draw p r).a.size = s.a.size := by cases p <;> simp [draw]

def Stage.step (s : Stage) (duo : Bool) (x : Fin M) : Stage :=
  let p := duo && paired s.i s.a.size
  match trial M (bound p s.i) x.val with
  | none => s
  | some r => s.draw p r

/-- Cursor is local to this chunk. Unused suffixes belong to the caller. -/
def feed (duo : Bool) (s : Stage) : Tape 64 → Stage × Nat
  | [] => (s,0)
  | x :: xs =>
    if s.i < s.a.size then
      let z := feed duo (s.step duo x) xs
      (z.1,z.2+1)
    else (s,0)

theorem stopped (duo : Bool) (s : Stage) (xs : Tape 64) (done : s.a.size ≤ s.i) :
    feed duo s xs = (s,0) := by cases xs <;> simp [feed, Nat.not_lt.mpr done]

theorem feed_append (duo : Bool) (s : Stage) (xs ys : Tape 64) :
    feed duo s (xs ++ ys) =
      let t := feed duo s xs
      let u := feed duo t.1 ys
      (u.1,t.2 + u.2) := by
  induction xs generalizing s with
  | nil => simp [feed]
  | cons x xs ih =>
    by_cases h : s.i < s.a.size
    · simp [feed, h, ih, Nat.add_right_comm]
    · simp [stopped duo s _ (Nat.le_of_not_gt h)]

theorem feed_size (duo : Bool) (s : Stage) (xs : Tape 64) :
    (feed duo s xs).1.a.size = s.a.size := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : s.i < s.a.size
    · simp only [feed, ite_eq_left h, ih]
      simp only [Stage.step]
      split <;> simp
    · rw [stopped _ _ _ (Nat.le_of_not_gt h)]

/-- A request for refill has consumed every available word, including
rejections. This justifies advancing the input buffer by the reported cursor. -/
theorem exhausted (duo : Bool) (s : Stage) (xs : Tape 64)
    (need : (feed duo s xs).1.i < (feed duo s xs).1.a.size) :
    (feed duo s xs).2 = xs.length := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : s.i < s.a.size
    · simp only [feed, ite_eq_left h] at need ⊢
      rw [ih _ need, List.length_cons]
    · simp [feed, h] at need

def reply (s : Stage) (c : Nat) : Result 64 :=
  ⟨if s.i < s.a.size then .need "Next" [.ofNat 64 s.i] else .done "Complete" [], #[s.a], c⟩

def outcome (duo : Bool) (s : Stage) (xs : Tape 64) : Result 64 :=
  let z := feed duo s xs
  reply z.1 z.2

abbrev answer := outcome true

def input (s : Stage) : Store 64 gccShuffleSig :=
  { slot := #v[.ofNat 64 s.i,0,0,0,0,0,0,0,0], mem := #v[s.a] }

/-- One accepted word suffices for both swaps of three positions.
The single-draw caller still has a visible checkpoint. -/
theorem short_tape :
    let s : Stage := ⟨1, #[0,1,2]⟩
    (feed false s [1]).1.i = 2 ∧ (feed true s [1]).1.i = 3 := by decide

/-- A caller uses only the checkpoint and memory from the preceding return.
It adds the two local cursors and never restarts a completed shuffle. -/
def continueWith (duo : Bool) (out : Result 64) (ys : Tape 64) : Result 64 :=
  match out.control with
  | .need "Next" [i] =>
    let z := outcome duo ⟨i.toNat, out.memory[0]?.getD #[]⟩ ys
    { z with cursor := out.cursor + z.cursor }
  | _ => out

theorem resume (duo : Bool) (s : Stage) (fit : s.a.size < M) (xs ys : Tape 64) :
    outcome duo s (xs ++ ys) = continueWith duo (outcome duo s xs) ys := by
  have size := feed_size duo s xs
  unfold outcome
  rw [feed_append]
  generalize feed duo s xs = z at *
  obtain ⟨u,c⟩ := z
  change u.a.size = s.a.size at size
  by_cases lt : u.i < u.a.size
  · have fits : u.i < M := by omega
    simp [-Nat.reducePow, continueWith, reply, lt, outcome, Nat.mod_eq_of_lt fits]
  · simp [continueWith, reply, lt, stopped duo u ys (Nat.le_of_not_gt lt)]

end Kuno.Shuffle

/-!
## One accepted swap

A shuffle iteration. The rejection threshold is materialized only on
the slow path. No swap can occur until both indices are available.
-/

namespace Kuno.Shuffle
open Lang Lang.Programs
open Expr (lit slot)

open scoped Kuno.Lang.Slots

abbrev S := State 64 gccShuffleSig
abbrev Cmd := Stmt 64 gccShuffleSig

structure Ready (s : Stage) (t : S) : Prop where
  live : t.store.control = .running
  mem : t.store.mem = #v[s.a]
  idx : t.store.slot[0].toNat = s.i

/-- The expected final result, with the caller's existing cursor. -/
def target (duo : Bool) (s : Stage) (t : S) : Result 64 :=
  let v := feed duo s t.tape
  reply v.1 (t.cursor + v.2)

variable {s : Stage} {t u z : S} {duo p fast : Bool}

theorem inert (c : Cmd) (off : t.active = false) : Exec c t t := by
  induction c with
  | op a => simpa [State.perform, off] using Exec.op a t
  | read x tag fields => simpa [State.read, off] using Exec.read x tag fields t
  | seq _ _ h k => exact .seq h k
  | branch _ _ _ _ h => exact .no (by simp [Test.holds, off]) h
  | loop => exact .stop (by simp [Test.holds, off])

private def a : Expr 64 gccShuffleSig := .add v%0 (lit 1)
private def b : Expr 64 gccShuffleSig := .add v%0 (lit 2)

private def setup (p : Bool) : Op 64 gccShuffleSig :=
  if p then .mulWide i%4 i%1 a b else .set i%1 a

private def attempt (f : Bool) : Cmd :=
  .seq (.read i%2 "Next" [v%0]) (if f then
    .seq (.op (.mulWide i%2 i%3 v%2 a)) (.op (.mulWide i%6 i%3 v%3 b))
    else .op (.mulWide i%2 i%3 v%2 v%1))

private def advance (f : Bool) (t : S) : S :=
  let r := t.read i%2 "Next" [v%0]
  if f then (r.perform (.mulWide i%2 i%3 v%2 a)).perform (.mulWide i%6 i%3 v%3 b)
  else r.perform (.mulWide i%2 i%3 v%2 v%1)

private theorem tried (f : Bool) (t : S) : Exec (attempt f) t (advance f t) := by
  cases f
  · exact .seq (.read ..) (.op ..)
  · exact .seq (.read ..) (.seq (.op ..) (.op ..))

private structure Range (s : Stage) (p : Bool) (t : S) : Prop extends Ready s t where
  total : t.store.slot[1].toNat = bound p s.i

structure Turn (duo : Bool) (s : Stage) (p : Bool) : Prop where
  lt : s.i < s.a.size
  fit : s.a.size < M
  mode : (duo && paired s.i s.a.size) = p

private theorem Turn.small (h : Turn duo s p) : bound p s.i < M :=
  fits h.lt h.fit (fun hp => (Bool.and_eq_true _ _ |>.mp (h.mode.trans hp)).2)

private theorem Turn.second (h : Turn duo s true) : s.i+2 ≤ s.a.size :=
  (pair_room h.lt (Bool.and_eq_true _ _ |>.mp h.mode).2).1

private theorem prepared (h : Turn duo s p) (ok : Ready s t) :
    Range s p (t.perform (setup p)) ∧ (t.perform (setup p)).tape = t.tape ∧
    (t.perform (setup p)).cursor = t.cursor := by
  have fit₁ : s.i + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt h.lt h.fit
  have fit := h.small
  cases p
  · refine ⟨⟨⟨?_,?_,?_⟩,?_⟩,?_,?_⟩ <;>
      simp only [State.perform, State.active, ok.live, BEq.rfl, ↓reduceIte, Op.eval, setup,
        Bool.false_eq_true, a, BitVec.ofNat_eq_ofNat, Store.put, Expr.eval, ok.mem, ne_eq,
        one_ne_zero, not_false_eq_true, Vector.getElem_set_ne, ok.idx,
        Vector.getElem_set_self, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow,
        Nat.one_mod, bound, Nat.mod_succ_eq_iff_lt, Nat.succ_eq_add_one, Nat.reduceAdd]
    · rfl
    · exact fit₁
  · change (s.i+1)*(s.i+2) < 2^64 at fit
    refine ⟨⟨⟨?_,?_,?_⟩,?_⟩,?_,?_⟩ <;>
      simp [-Nat.reducePow, setup, State.perform, State.active, Op.eval, Expr.eval, Store.put,
        ok.live,
        ok.idx, ok.mem, a, b, bound, Nat.mod_eq_of_lt fit]
    rfl

private def codes (f : Bool) (i r : ℕ) (t : S) : Prop :=
  if f then t.store.slot[2].toNat = r / (i+2) ∧ t.store.slot[6].toNat = r % (i+2)
  else t.store.slot[2].toNat = r

private structure Product (s : Stage) (p f : Bool) (t : S) (x : Fin M) (xs : Tape 64)
    (u : S) : Prop extends Range s p u where
  tape : u.tape = xs
  cursor : u.cursor = t.cursor+1
  cut : t.store.slot[5].toNat = M % bound p s.i → u.store.slot[5].toNat = M % bound p s.i
  low : u.store.slot[3].toNat = x.val * bound p s.i % M
  rank : codes f s.i (x.val * bound p s.i / M) u

private theorem advanced (h : Turn duo s p) (ok : Range s p t) (f : Bool) (hf : f → p)
    (x : Fin M) (xs : Tape 64) (tape : t.tape = x :: xs) :
    Product s p f t x xs (advance f t) := by
  have hi := (high_lt x.isLt (bound_pos p s.i)).trans h.small
  cases f with
  | false =>
    refine ⟨⟨⟨?_,?_,?_⟩,?_⟩,?_,?_,?_,?_,?_⟩ <;>
      simp [-Nat.reducePow, codes, advance, State.read, State.fill, State.perform, State.active,
        Op.eval,
        Expr.eval, Store.put, ok.live, ok.idx, ok.mem, ok.total, tape, M, Nat.mod_eq_of_lt hi]
    rfl
  | true =>
    have hp := hf rfl
    subst p
    have fit₁ : s.i+1 < M := lt_of_lt_of_le (by omega : s.i+1 < s.i+2) (h.second.trans h.fit.le)
    have fit₂ : s.i+2 < M := h.second.trans_lt h.fit
    have hi₁ := (high_lt x.isLt (Nat.succ_pos s.i)).trans fit₁
    have hi₂ := (high_lt (Nat.mod_lt (x.val*(s.i+1)) (by decide : 0 < M))
      (Nat.succ_pos (s.i+1))).trans fit₂
    obtain ⟨_, left, right⟩ :=
      batch_products (by decide : 0 < M) (by omega : 0 < s.i+2) (s.i+1) x.val
    refine ⟨⟨⟨?_,?_,?_⟩,?_⟩,?_,?_,?_,?_,?_⟩ <;>
      simp only [advance, ↓reduceIte, State.perform, State.active, State.read, ok.live, BEq.rfl,
        tape, State.fill, Store.put, ok.mem, Op.eval, Expr.eval, Vector.getElem_set_self,
        BitVec.toNat_ofFin, a, BitVec.ofNat_eq_ofNat, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, Vector.getElem_set_ne, BitVec.toNat_add,
        ok.idx, BitVec.toNat_ofNat, Nat.one_mod, Nat.mod_eq_of_lt fit₁, Vector.set_set, b,
        Nat.mod_eq_of_lt fit₂, OfNat.ofNat_ne_one, ok.total, bound,
        Nat.reduceEqDiff, Nat.succ_ne_self, imp_self,
        Nat.mod_mul_mod, codes, Nat.mod_eq_of_lt hi₁, Nat.succ_eq_add_one,
        Nat.mod_eq_of_lt hi₂]
    · rfl
    · simp [Nat.mul_assoc, M]
    · exact ⟨left,right⟩

private def cutoff : Op 64 gccShuffleSig := .divRem i%4 i%5 (.sub (lit 0) v%1) v%1
private def slow : Test 64 gccShuffleSig := .lt v%3 v%1
private def reject : Test 64 gccShuffleSig := .lt v%3 v%5

private def tail (first f : Bool) : Cmd :=
  let loop := Stmt.loop reject (attempt f)
  if first then .branch slow (.seq (.op cutoff) loop) (.op .skip) else loop

private def draw (first f : Bool) : Cmd := .seq (attempt f) (tail first f)

variable {f : Bool} {x : Fin M} {xs : Tape 64}

private theorem setCut (h : Turn duo s p) (pr : Product s p f t x xs u) :
    Product s p f t x xs (u.perform cutoff) ∧
      (u.perform cutoff).store.slot[5].toNat = M % bound p s.i := by
  have pos := bound_pos p s.i
  have fit := h.small
  have nz : u.store.slot[1] ≠ 0#64 := by
    intro eq
    have := pr.total
    rw [eq] at this
    exact pos.ne' this.symm
  have cut : (M - bound p s.i) % M % bound p s.i = M % bound p s.i := by
    rw [Nat.mod_eq_of_lt (by omega : M - bound p s.i < M)]
    have he := Nat.add_mod_right (M - bound p s.i) (bound p s.i)
    rw [Nat.sub_add_cancel fit.le] at he
    exact he.symm
  have code := pr.rank
  refine ⟨⟨⟨⟨?_,?_,?_⟩,?_⟩,?_,?_,?_,?_,?_⟩,?_⟩ <;>
    simp [-Nat.reducePow, cutoff, State.perform, State.active, Op.eval, Expr.eval, Store.put,
      pr.live, nz,
      pr.total, pr.mem, pr.idx, pr.tape, pr.cursor, pr.low, M, cut]
  · rfl
  · simpa [codes, M] using code

private theorem loopPath (pr : Product s p f t x xs u)
    (cut : u.store.slot[5].toNat = M % bound p s.i) (z : S)
    (exec : if x.val * bound p s.i % M < M % bound p s.i then Exec (draw false f) u z
      else u = z) : Exec (.loop reject (attempt f)) u z := by
  have guard : reject.holds u = true ↔ x.val * bound p s.i % M < M % bound p s.i := by
    simp [reject, Test.holds, State.active, Test.eval, Expr.eval, pr.live, pr.low, cut,
      BitVec.ult_iff_lt, BitVec.lt_def]
  split at exec
  · cases exec with
    | seq one rest => exact .step (guard.mpr ‹_›) one rest
  · subst z
    exact .stop (Bool.eq_false_iff.mpr (mt guard.mp ‹_›))

private theorem path (h : Turn duo s p) (pr : Product s p f t x xs u) (first : Bool)
    (hc : first = false → t.store.slot[5].toNat = M % bound p s.i) :
    ∃ q, Product s p f t x xs q ∧
      (x.val * bound p s.i % M < M % bound p s.i → q.store.slot[5].toNat = M % bound p s.i) ∧
      ∀ z, (if x.val * bound p s.i % M < M % bound p s.i then Exec (draw false f) q z
        else q = z) → Exec (tail first f) u z := by
  cases first with
  | false =>
    have cut := pr.cut (hc rfl)
    exact ⟨u, pr, fun _ => cut, loopPath pr cut⟩
  | true =>
    have guard : slow.holds u = true ↔ x.val * bound p s.i % M < bound p s.i := by
      simp [slow, Test.holds, State.active, Test.eval, Expr.eval, pr.live, pr.low, pr.total,
        BitVec.ult_iff_lt, BitVec.lt_def]
    by_cases small : x.val * bound p s.i % M < bound p s.i
    · obtain ⟨post, cut⟩ := setCut h pr
      exact ⟨_, post, fun _ => cut, fun z run =>
        .yes (guard.mpr small) (.seq (.op ..) (loopPath post cut z run))⟩
    · have good := not_lt.mpr ((Nat.mod_lt M (bound_pos p s.i)).le.trans (not_lt.mp small))
      refine ⟨u, pr, fun bad => (good bad).elim, fun z run => ?_⟩
      rw [ite_eq_right good] at run
      subst z
      exact .no (Bool.eq_false_iff.mpr (mt guard.mp small))
        (by simpa [State.perform, Op.eval] using Exec.op .skip u)

private def Found (duo : Bool) (s : Stage) (p f : Bool) (t z : S) : Prop :=
  (z.active = false ∧ z.result = target duo s t) ∨
    ∃ r, r < bound p s.i ∧ Ready s z ∧ codes f s.i r z ∧
      z.tape.length < t.tape.length ∧ target duo (s.draw p r) z = target duo s t

private theorem ticket (h : Turn duo s p) (f : Bool) (hf : f → p) (ok : Range s p t)
    (first : Bool) (hc : first = false → t.store.slot[5].toNat = M % bound p s.i) :
    ∃ z, Exec (draw first f) t z ∧ Found duo s p f t z := by
  generalize he : t.tape = ws
  induction ws generalizing t first with
  | nil =>
    have off : (advance f t).active = false := by
      cases f <;> simp [advance, State.read, State.perform, State.active, he, ok.live]
    refine ⟨_, .seq (tried f t) (inert _ off), .inl ⟨off, ?_⟩⟩
    have idx : t.store.slot[0] = BitVec.ofNat 64 s.i := by
      rw [BitVec.toNat_eq, BitVec.toNat_ofNat, ← ok.idx, Nat.mod_eq_of_lt (t.store.slot[0].isLt)]
    cases f <;>
      simp [advance, State.read, State.perform, State.active, he, ok.live, ok.mem, idx,
        State.result, Expr.eval, target, feed, reply, h.lt]
  | cons x xs ih =>
    obtain ⟨q, pr, cut, rest⟩ := path h (advanced h ok f hf x xs he) first hc
    let r := x.val * bound p s.i / M
    have step : target duo s t = target duo (s.step duo x) q := by
      simp [target, he, feed, h.lt, pr.cursor, pr.tape, Nat.add_assoc,
        Nat.add_comm 1]
    simp only [Stage.step, h.mode, trial] at step
    by_cases bad : x.val * bound p s.i % M < M % bound p s.i
    · rw [ite_eq_left bad] at step
      obtain ⟨z, ex, hz⟩ := ih pr.toRange false (fun _ => cut bad) pr.tape
      refine ⟨z, .seq (tried f t) (rest z (by rw [ite_eq_left bad]; exact ex)), ?_⟩
      rcases hz with endp | ⟨k, hk, live, code, lt, eq⟩
      · exact .inl ⟨endp.1, endp.2.trans step.symm⟩
      · exact .inr ⟨k, hk, live, code, by rw [he]; rw [pr.tape] at lt; simp; omega,
          eq.trans step.symm⟩
    · rw [ite_eq_right bad] at step
      exact ⟨q, .seq (tried f t) (rest q (by rw [ite_eq_right bad])),
        .inr ⟨r, high_lt x.isLt (bound_pos p s.i), pr.toReady, pr.rank,
          by simp [he, pr.tape], step.symm⟩⟩

private def swapped (s : Stage) (j : ℕ) : Stage := ⟨s.i+1, swap s.a s.i j⟩

private def doSwap (t : S) (k : Slot gccShuffleSig) : S :=
  let u := (t.perform (.load i%7 i%0 v%0)).perform (.load i%8 i%0 (slot k))
  let v := (u.perform (.store i%0 v%0 v%8)).perform (.store i%0 (slot k) v%7)
  v.perform (.set i%0 a)

set_option maxHeartbeats 800000 in
-- Normalize two indexed stores for each of the two possible source slots.
private theorem swapped_ok (ok : Ready s t) (fit : s.a.size < M) (lt : s.i < s.a.size)
    (k : Slot gccShuffleSig) (hk : k = i%2 ∨ k = i%6) {j : ℕ} (hj : j ≤ s.i)
    (index : t.store.slot[k.val].toNat = j) :
    ∃ z, Exec (swapNext k) t z ∧ Ready (swapped s j) z ∧ z.tape = t.tape ∧
      z.cursor = t.cursor ∧ z.store.slot[6] = t.store.slot[6] := by
  refine ⟨doSwap t k, .seq (.op ..) (.seq (.op ..) (.seq (.op ..)
    (.seq (.op ..) (.op ..)))), ?_⟩
  have lj := hj.trans_lt lt
  have fit' : s.i+1 < M := Nat.lt_of_le_of_lt lt fit
  have row : t.store.mem[0] = s.a := by rw [ok.mem]; rfl
  have rwbuf : gccShuffleSig.buffers[0] ≠ .ro := by decide
  rcases hk with rfl | rfl <;>
    refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩ <;>
    simp only [doSwap, State.perform, State.active, ok.live, BEq.rfl, ↓reduceIte, Op.eval, row,
        Expr.eval, ok.idx, lt, getElem?_pos, Store.put, ne_eq, Nat.reduceEqDiff,
        not_false_eq_true, Vector.getElem_set_ne, index, lj, List.get_eq_getElem,
        beq_iff_eq, rwbuf, OfNat.ofNat_ne_zero, Vector.getElem_set_self,
        Array.size_setIfInBounds, Nat.succ_ne_self, Vector.set_set, a,
        BitVec.ofNat_eq_ofNat, swapped, swap, Option.getD_some, BitVec.toNat_add,
        BitVec.toNat_ofNat, Nat.reducePow, Nat.one_mod, Nat.mod_succ_eq_iff_lt,
        Nat.succ_eq_add_one, Nat.reduceAdd, OfNat.zero_ne_ofNat] <;>
    first | exact fit' | (rw [ok.mem]; rfl)

private def both : Cmd := .seq (swapNext i%2) (swapNext i%6)

private def moves (fast p : Bool) : Cmd :=
  if p then if fast then both else .seq (.op (.divRem i%2 i%6 v%2 b)) both
  else swapNext i%2

def turnCode (fast p : Bool) : Cmd :=
  .seq (.op (setup p)) (.seq (draw true (fast && p)) (moves fast p))

private theorem twoSwaps (h : Turn duo s true) (ok : Ready s t)
    {r : ℕ} (hr : r < bound true s.i) (code : codes true s.i r t) :
    ∃ z, Exec both t z ∧ Ready (s.draw true r) z ∧ z.tape = t.tape ∧ z.cursor = t.cursor := by
  change r < (s.i+1)*(s.i+2) at hr
  have x := (Nat.div_lt_iff_lt_mul (by omega : 0 < s.i+2)).mpr hr
  have y := Nat.mod_lt r (by omega : 0 < s.i+2)
  obtain ⟨left,right⟩ := (show t.store.slot[2].toNat = r/(s.i+2) ∧
    t.store.slot[6].toNat = r%(s.i+2) from code)
  obtain ⟨u,first,post,ut,uc,uy⟩ := swapped_ok ok h.fit h.lt i%2 (.inl rfl)
    (Nat.le_of_lt_succ x) left
  obtain ⟨z,second,last,zt,zc,_⟩ := swapped_ok post (by simpa [swapped] using h.fit)
    (by simpa [swapped] using (show s.i+1 < s.a.size from h.second)) i%6 (.inr rfl)
    (Nat.le_of_lt_succ y) (by change u.store.slot[6].toNat = _; rw [uy, right])
  exact ⟨z, .seq first second, last, zt.trans ut, zc.trans uc⟩

private theorem execute_moves (h : Turn duo s p) (ok : Ready s t)
    {r : ℕ} (hr : r < bound p s.i) (code : codes (fast && p) s.i r t) :
    ∃ z, Exec (moves fast p) t z ∧ Ready (s.draw p r) z ∧ z.tape = t.tape ∧
      z.cursor = t.cursor := by
  cases p with
  | false =>
    rw [Bool.and_false] at code
    obtain ⟨u,ex,post,tape,cursor,_⟩ := swapped_ok ok h.fit h.lt i%2 (.inl rfl)
      (Nat.le_of_lt_succ hr) code
    exact ⟨u, ex, post, tape, cursor⟩
  | true =>
    cases fast with
    | true => exact twoSwaps h ok hr code
    | false =>
      let u := t.perform (.divRem i%2 i%6 v%2 b)
      have fit : s.i + 2 < 2 ^ 64 := h.second.trans_lt h.fit
      have div : (b.eval t.store).toNat = s.i+2 := by
        simpa [b, Expr.eval, ok.idx] using fit
      have nz : b.eval t.store ≠ 0#64 := by
        intro e
        rw [e] at div
        simp at div
      change t.store.slot[2].toNat = r at code
      have post : Ready s u ∧ codes true s.i r u ∧ u.tape = t.tape ∧ u.cursor = t.cursor := by
        refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩ <;>
          simp [codes, u, State.perform, State.active, Op.eval, Expr.eval, ok.live,
            Store.put, ok.mem, ok.idx, nz, div, code]
        rfl
      obtain ⟨z,ex,last,zt,zc⟩ := twoSwaps h post.1 hr post.2.1
      exact ⟨z,.seq (.op ..) ex,last,zt.trans post.2.2.1,zc.trans post.2.2.2⟩

/-- Each iteration that does not request a refill makes strict progress on
the unread suffix, even if the sampler saw many rejected words. -/
theorem turn (fast : Bool) (h : Turn duo s p) (ok : Ready s t) :
    ∃ z, Exec (turnCode fast p) t z ∧ ((z.active = false ∧ z.result = target duo s t) ∨
      ∃ r, Ready (s.draw p r) z ∧ z.tape.length < t.tape.length ∧
        target duo (s.draw p r) z = target duo s t) := by
  obtain ⟨range, ut, uc⟩ := prepared h ok
  obtain ⟨v,drawn,out⟩ := ticket h (fast && p) (fun hh => (Bool.and_eq_true _ _ |>.mp hh).2)
    range true (by simp)
  have prefixEq : target duo s (t.perform (setup p)) = target duo s t := by simp [target, ut, uc]
  rcases out with ⟨off,eq⟩ | ⟨r,lt,live,code,short,eq⟩
  · exact ⟨v,.seq (.op ..) (.seq drawn (inert _ off)), .inl ⟨off, eq.trans prefixEq⟩⟩
  · obtain ⟨z,applied,post,zt,zc⟩ := execute_moves h live lt code
    rw [ut] at short
    refine ⟨z, .seq (.op ..) (.seq drawn applied), .inr ⟨r,post,zt ▸ short,?_⟩⟩
    have same : target duo (s.draw p r) z = target duo (s.draw p r) v := by simp [target, zt, zc]
    exact same.trans (eq.trans prefixEq)

end Kuno.Shuffle

/-! ## Execution of a prefix -/

namespace Kuno.Shuffle
open Lang Lang.Programs
open Expr (lit)
open scoped Kuno.Lang.Slots

def entry (fast : Bool) : Entry 64 gccShuffleSig := if fast then Tuned.mulShuffle else gccShuffle

private def more : Test 64 gccShuffleSig := .lt v%0 (.len i%0)
private def even : Test 64 gccShuffleSig :=
  .both (.lt (.len i%0) (lit 4294967296))
    (.eq (.mask (.sub (.len i%0) v%0) (lit 1)) (lit 0))
private def single : Test 64 gccShuffleSig := .both more (.neg even)

private def program (fast : Bool) : Cmd :=
  let finish := done "Complete" [] (g := gccShuffleSig) (w := 64)
  if fast then
    .seq (.loop single (turnCode true false)) (.seq (.loop more (turnCode true true)) finish)
  else
    .seq (.loop more (.branch even (turnCode false true) (turnCode false false))) finish

private theorem program_eq (fast : Bool) : (entry fast).body = program fast := by
  cases fast <;> rfl

variable {s : Stage} {t u z : S}

private theorem guard_more (ok : Ready s t) (fit : s.a.size < M) :
    more.holds t = true ↔ s.i < s.a.size := by
  have row : t.store.mem[0] = s.a := by rw [ok.mem]; rfl
  simp [-Nat.reducePow, more, Test.holds, State.active, ok.live, Test.eval, Expr.eval,
    BitVec.ult_iff_lt,
    BitVec.lt_def, ok.idx, row, Nat.mod_eq_of_lt fit]

private theorem guard_even (ok : Ready s t) (fit : s.a.size < M) (lt : s.i < s.a.size) :
    even.holds t = paired s.i s.a.size := by
  have row : t.store.mem[0] = s.a := by rw [ok.mem]; rfl
  have le : t.store.slot[0] ≤ BitVec.ofNat 64 s.a.size := by
    rw [BitVec.le_def, ok.idx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
    exact lt.le
  apply Bool.eq_iff_iff.mpr
  simp [-Nat.reducePow, even, Test.holds, Test.eval, Expr.eval, State.active, ok.live, row, ok.idx,
    BitVec.ult_iff_lt, BitVec.lt_def, BitVec.toNat_eq, BitVec.toNat_and, BitVec.toNat_sub_of_le le,
    Nat.mod_eq_of_lt fit, paired, Nat.and_one_is_mod]
  norm_num

private theorem single_guard (t : S) :
    single.holds t = (more.holds t && !even.holds t) := by
  simp only [single, Test.holds, Test.eval]
  cases t.active <;> simp

private theorem prepend (fast p : Bool) (lt : more.holds t = true) (hp : even.holds t = p)
    (first : Exec (turnCode fast p) t u) (rest : Exec (program fast) u z)
    (stable : p → single.holds u = false) : Exec (program fast) t z := by
  cases fast with
  | false =>
    change Exec (.seq (.loop more _) _) u z at rest
    cases rest with
    | seq loop last =>
      refine .seq (.step lt ?_ loop) last
      cases p
      · exact .no hp first
      · exact .yes hp first
  | true =>
    change Exec (.seq (.loop single _) (.seq (.loop more _) _)) u z at rest
    cases rest with
    | seq singles pairs =>
      cases p with
      | false => exact .seq (.step (by rw [single_guard,lt,hp]; rfl) first singles) pairs
      | true =>
        have same := singles.deterministic (.stop (stable rfl))
        subst_vars
        cases pairs with
        | seq loop last =>
          exact .seq (.stop (by rw [single_guard,lt,hp]; rfl)) (.seq (.step lt first loop) last)

private theorem leave (fast : Bool) (ok : Ready s t) (fit : s.a.size < M)
    (stop : s.a.size ≤ s.i) :
    ∃ z, Exec (program fast) t z ∧ z.result = target true s t := by
  have off := Bool.eq_false_iff.mpr (mt (guard_more ok fit).mp (not_lt.mpr stop))
  refine ⟨t.perform (.ret "Complete" []), ?_, ?_⟩
  · cases fast
    · exact .seq (.stop off) (.op ..)
    · exact .seq (.stop (by rw [single_guard,off]; rfl)) (.seq (.stop off) (.op ..))
  · simp [State.perform, State.active, State.result, Op.eval, ok.live, ok.mem, target,
      stopped true s _ stop, reply, not_lt.mpr stop]

private theorem loop (fast : Bool) {s : Stage} {t : S} (ok : Ready s t) (fit : s.a.size < M) :
    ∃ z, Exec (program fast) t z ∧ z.result = target true s t := by
  by_cases lt : s.i < s.a.size
  · obtain ⟨u,first,out⟩ := turn (duo := true) (p := paired s.i s.a.size) fast ⟨lt,fit,by simp⟩ ok
    have beginStep {z : S} := prepend (z := z) fast _ ((guard_more ok fit).mpr lt)
      (guard_even ok fit lt) first
    rcases out with ⟨off,eq⟩ | ⟨r,next,short,eq⟩
    · exact ⟨u, beginStep (inert _ off) (fun _ => by simp [Test.holds,off]), eq⟩
    · have good : (s.draw (paired s.i s.a.size) r).a.size < M := by simpa
      obtain ⟨z,run,hz⟩ := loop fast next good
      refine ⟨z,beginStep run ?_,hz.trans eq⟩
      intro yes
      rw [single_guard]
      rw [yes] at next good
      by_cases cont : more.holds u = true
      · rw [guard_even next good ((guard_more next good).mp cont)]
        have hh : paired (s.i+2) s.a.size := by
          simp only [paired, decide_eq_true_eq] at yes ⊢
          omega
        simp [Stage.draw, hh]
      · simp [cont]
  · exact leave fast ok fit (not_lt.mp lt)
termination_by t.tape.length

/-- Both shuffle bodies realize the same total transition on arbitrary tapes.
Only the position and the mutable row buffer are inputs to a resumed call. -/
theorem execute (fast : Bool) (fit : s.a.size < M) (idx : s.i < M) (xs : Tape 64) :
    ∃ z, Exec (entry fast).body { store := input s, tape := xs } z ∧
      z.result = answer s xs := by
  have ok : Ready s {store := input s, tape := xs} := by
    refine ⟨rfl,rfl,?_⟩
    exact Nat.mod_eq_of_lt idx
  obtain ⟨z,run,eq⟩ := loop fast ok fit
  rw [program_eq]
  exact ⟨z,run,by simpa [target,answer,outcome] using eq⟩

/-- Forward Fisher–Yates with one bounded draw per swap and the same
resumable interface as the paired entries. -/
def singleShuffle : Entry 64 gccShuffleSig where
  body := .seq (.loop more (turnCode false false)) (done "Complete" [])
  checked := by rfl

private theorem lone {s : Stage} {t : S} (ok : Ready s t) (fit : s.a.size < M) :
    ∃ z, Exec singleShuffle.body t z ∧ z.result = target false s t := by
  by_cases lt : s.i < s.a.size
  · obtain ⟨u,first,out⟩ := turn (duo := false) (p := false) false ⟨lt,fit,rfl⟩ ok
    have beginStep {z : S} (tail : Exec singleShuffle.body u z) : Exec singleShuffle.body t z := by
      change Exec (.seq (.loop more _) _) u z at tail
      cases tail with
      | seq rest last => exact .seq (.step ((guard_more ok fit).mpr lt) first rest) last
    rcases out with ⟨off,eq⟩ | ⟨r,next,short,eq⟩
    · exact ⟨u,beginStep (inert _ off),eq⟩
    · obtain ⟨z,run,hz⟩ := lone next (by simpa)
      exact ⟨z,beginStep run,hz.trans eq⟩
  · have off := Bool.eq_false_iff.mpr (mt (guard_more ok fit).mp lt)
    refine ⟨t.perform (.ret "Complete" []), .seq (.stop off) (.op ..), ?_⟩
    simp [State.perform, State.active, State.result, Op.eval, ok.live, ok.mem, target,
      stopped false s _ (not_lt.mp lt), reply, lt]
termination_by t.tape.length

def kernel (duo fast : Bool) : Entry 64 gccShuffleSig :=
  if duo then entry fast else singleShuffle

theorem runs (duo fast : Bool) (fit : s.a.size < M) (idx : s.i < M) (xs : Tape 64) :
    ∃ z, Exec (kernel duo fast).body { store := input s, tape := xs } z ∧
      z.result = outcome duo s xs := by
  cases duo
  · have ok : Ready s {store := input s, tape := xs} :=
      ⟨rfl,rfl,Nat.mod_eq_of_lt idx⟩
    obtain ⟨z,run,eq⟩ := lone ok fit
    exact ⟨z,run,by simpa [target,outcome] using eq⟩
  · exact execute fast fit idx xs

end Kuno.Shuffle

/-!
## Uniform permutations

A rank represents two independent choices. A uniform permutation on the
current prefix and one new choice represent a uniform permutation on the
extended prefix. Both bijections act before the common continuation.
-/

namespace Kuno.Shuffle
open RelOL RelOL.Prob Logic Equiv
open scoped ENNReal
noncomputable section

/-- A direct pRelOL derivation of the paired index draw. -/
theorem tickets (a b : ℕ) :
    Draws (finProdFinEquiv.symm : Fin (a * b) ≃ Fin a × Fin b) id :=
  Draws.of_equiv (finProdFinEquiv.symm.trans (Equiv.prodPUnit _).symm) (fun _ => rfl)

private theorem relabel {A B X : Type} [Fintype A] [Fintype B] {e : A → B} (law : Draws e id)
    (f : B → Weight X) :
    Weight.bind (flat A) (fun x => f (e x)) = Weight.bind (flat B) f := by
  have eq := congrArg (fun μ => Weight.bind μ f) law.sound
  simpa only [bind_pushforward, id_eq] using eq

/-- Joint law, valid through any continuation, including overlapping swaps. -/
theorem splitRank {a b : ℕ} {X : Type} (f : ℕ → ℕ → Weight X) :
    Weight.bind (flat (Fin (a*b))) (fun r => f (r.val / b) (r.val % b)) =
    Weight.bind (flat (Fin a)) (fun j => Weight.bind (flat (Fin b)) (fun k => f j k)) := by
  let g : Fin a × Fin b → Weight X := fun z => f z.1 z.2
  exact (relabel (tickets a b) g).trans (flat_product g)

variable {n : ℕ}

private def keep (p : Perm (Fin n)) : Perm (Fin (n + 1)) :=
  finSuccEquivLast.symm.permCongr (optionCongr p)

@[simp] private theorem keep_last (p : Perm (Fin n)) : keep p (Fin.last n) = Fin.last n := by
  simp [keep, permCongr_def]

@[simp] private theorem keep_old (p : Perm (Fin n)) (x : Fin n) :
    keep p x.castSucc = (p x).castSucc := by simp [keep, permCongr_def]

private def extend (z : Perm (Fin n) × Fin (n + 1)) : Perm (Fin (n + 1)) :=
  (Equiv.swap (Fin.last n) z.2).trans (keep z.1)

/-- A permutation of a prefix and the slot chosen by the next swap. -/
def insertEquiv : Perm (Fin n) × Fin (n + 1) ≃ Perm (Fin (n + 1)) :=
  Equiv.ofBijective extend (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp [Fintype.card_perm, Nat.factorial_succ, Nat.mul_comm]⟩
    rintro ⟨p,j⟩ ⟨q,k⟩ h
    have jk : j = k := by
      apply (extend (q,k)).injective
      rw [← show extend (p,j) = extend (q,k) from h]
      have eq := congrArg (fun e : Perm (Fin (n + 1)) => e k) h
      change extend (p,j) k = extend (q,k) k at eq
      rw [eq]
      simp [extend]
    subst k
    suffices p = q by simp [this]
    ext x
    have eq := DFunLike.congr_fun h (Equiv.swap (Fin.last n) j x.castSucc)
    simpa [extend] using congrArg Fin.val eq)

/-- The permutation maps output positions back to input positions. The suffix
is untouched. This definition also permits equal payloads at distinct positions. -/
def arrange (a : Rows) (p : Perm (Fin n)) : Rows :=
  Array.ofFn fun k : Fin a.size =>
    if h : k.val < n then a[(p ⟨k.val,h⟩).val]?.getD 0 else a[k.val]

@[simp] theorem arrange_size (a : Rows) (p : Perm (Fin n)) : (arrange a p).size = a.size := by
  simp [arrange]

private theorem at_old (a : Rows) (p : Perm (Fin n)) (k : Fin n) (le : n ≤ a.size) :
    (arrange a p)[k.val]? = a[(p k).val]? := by
  rw [Array.getElem?_eq_getElem (by simp; omega), Array.getElem?_eq_getElem (i := (p k).val)
    (by omega)]
  simp [arrange, Array.getElem_ofFn, k.isLt, Array.getElem?_eq_getElem
    (show (p k).val < a.size by omega)]

private theorem at_new (a : Rows) (p : Perm (Fin n)) (k : ℕ) (hk : n ≤ k) :
    (arrange a p)[k]? = a[k]? := by
  by_cases lt : k < a.size
  · rw [Array.getElem?_eq_getElem (by simpa), Array.getElem?_eq_getElem lt]
    simp [arrange, Array.getElem_ofFn, Nat.not_lt.mpr hk]
  · simp [Nat.le_of_not_gt lt]

private theorem swap_at (a : Rows) (j k : Fin (n + 1)) (h : n < a.size) :
    (swap a n j)[k.val]? = a[(Equiv.swap (Fin.last n) j k).val]? := by
  have hj : j.val < a.size := by omega
  have hk : k.val < a.size := by omega
  simp only [swap, BitVec.ofNat_eq_ofNat, Array.size_setIfInBounds, hk, getElem?_pos,
    Equiv.swap_apply_def, Fin.ext_iff, Fin.val_last]
  split_ifs <;> simp_all only [getElem?_pos, Option.getD_some, Option.some.injEq,
    Array.getElem_setIfInBounds_self, Fin.val_last]
  · rw [Array.getElem_setIfInBounds (by simpa), Array.getElem_setIfInBounds h]
    split_ifs <;> simp_all
  · rw [Array.getElem_setIfInBounds (by simpa), Array.getElem_setIfInBounds hk]
    split_ifs <;> first | rfl | omega

theorem swap_arrange (a : Rows) (p : Perm (Fin n)) (j : Fin (n + 1)) (h : n < a.size) :
    swap (arrange a p) n j = arrange a (insertEquiv (p,j)) := by
  apply Array.ext_getElem?
  intro i
  by_cases hi : i < n+1
  · let x : Fin (n + 1) := ⟨i,hi⟩
    rw [swap_at (arrange a p) j x (by simpa), at_old a _ x h]
    change (arrange a p)[(Equiv.swap (Fin.last n) j x).val]? =
      a[(keep p (Equiv.swap (Fin.last n) j x)).val]?
    generalize Equiv.swap (Fin.last n) j x = y
    cases y using Fin.lastCases with
    | last => simpa using at_new a p n le_rfl
    | cast y => simpa using at_old a p y h.le
  · rw [at_new a _ i (by omega)]
    have ne : j.val ≠ i := by omega
    simp [swap, ne, show n ≠ i by omega, at_new a p i (by omega)]

/-- Keep exactly the completed arrays. Refill requests carry no mass here. -/
def completed (s : Stage) : Weight Rows :=
  if s.i < s.a.size then 0 else Weight.pure s.a

def segment (d : Bool) (s : Stage) (k : ℕ) : Weight Rows :=
  Weight.bind (iid (uniform M) k) fun xs => completed (feed d s xs).1

def finish (d : Bool) (s : Stage) : Weight Rows := ⨆ k, segment d s k

variable {s : Stage} {d : Bool}

private theorem closed (done : s.a.size ≤ s.i) (k : ℕ) :
    segment d s k = Weight.pure s.a := by
  simp only [segment, stopped d s _ done, completed, ite_eq_right (not_lt.mpr done)]
  exact Weight.bind_const_of_isProbability _ (iid_probability (uniform_prob (by decide)) _) _

private theorem next (lt : s.i < s.a.size) (k : ℕ) :
    segment d s (k+1) = Weight.bind (uniform M) fun x => segment d (s.step d x) k := by
  rw [segment, iid, Weight.bind_assoc]
  simp only [bind_pushforward, feed, ite_eq_left lt, segment]

theorem segment_mono (d : Bool) (s : Stage) : Monotone (segment d s) := by
  apply monotone_nat_of_le_succ
  intro k
  induction k generalizing s with
  | zero =>
    by_cases h : s.i < s.a.size
    · simp [segment, iid, feed, completed, h]
    · rw [closed (not_lt.mp h), closed (not_lt.mp h)]
  | succ k ih =>
    by_cases h : s.i < s.a.size
    · rw [next h, next h]
      exact Weight.bind_mono le_rfl (fun x => ih _)
    · rw [closed (not_lt.mp h), closed (not_lt.mp h)]

/-- Retries do not bias the ticket, even with a state-dependent continuation. -/
theorem finish_draw (d : Bool) (lt : s.i < s.a.size) (fit : s.a.size < M) :
    let p := d && paired s.i s.a.size
    finish d s = Weight.bind (flat (Fin (bound p s.i))) fun r => finish d (s.draw p r) := by
  let p := d && paired s.i s.a.size
  let b := bound p s.i
  have pos : 0 < b := bound_pos p s.i
  have le : b ≤ M := (fits lt fit (p := p) (fun h => (Bool.and_eq_true _ _ |>.mp h).2)).le
  let go := fun x : Option ℕ => x.elim s (s.draw p)
  apply retry_limit pos le (segment d) (segment_mono d) go
  · intro k
    apply (iid_probability (uniform_prob (by decide : 0 < M)) k).isSubprob.bind
    intro xs
    unfold completed
    split
    · exact Weight.isSubprob_zero
    · exact (Weight.isProbability_pure _).isSubprob
  · intro k
    change segment d s (k+1) = _
    rw [next (s := s) lt, first, bind_pushforward]
    congr 1
    funext x
    simp only [Stage.step, go, b, p]
    split <;> rename_i h <;> rw [h] <;> rfl

private theorem singleTicket (d : Bool) (a : Rows) (i : ℕ) (lt : i < a.size) (fit : a.size < M)
    (no : (d && paired i a.size) = false) :
    finish d ⟨i,a⟩ = Weight.bind (flat (Fin (i+1))) fun j => finish d ⟨i+1, swap a i j⟩ := by
  have eq := finish_draw (s := ⟨i,a⟩) d lt fit
  dsimp only at eq
  rw [no] at eq
  exact eq

/-- These are the only two distribution identities needed by the refill
and permutation inductions. Neither continuation has to be deterministic. -/
structure Laws : Prop where
  split : ∀ {a b : ℕ} (f : ℕ → ℕ → Weight Rows),
    Weight.bind (flat (Fin (a*b))) (fun r => f (r.val / b) (r.val % b)) =
    Weight.bind (flat (Fin a)) (fun j => Weight.bind (flat (Fin b)) (fun k => f j k))
  extend : ∀ {i : ℕ} (f : Perm (Fin (i+1)) → Weight Rows),
    Weight.bind (flat (Perm (Fin i) × Fin (i+1))) (fun z => f (insertEquiv z)) =
    Weight.bind (flat (Perm (Fin (i+1)))) f

theorem ticketLaws : Laws where
  split := splitRank
  extend := reindex insertEquiv

/-- Two swaps are executed in sequence. The first swap's writes are visible
to the second, even when the new indices are equal. -/
theorem Laws.one_swap (laws : Laws) (d : Bool) (a : Rows) (i : ℕ)
    (lt : i < a.size) (fit : a.size < M) :
    finish d ⟨i,a⟩ = Weight.bind (flat (Fin (i+1))) fun j => finish d ⟨i+1, swap a i j⟩ := by
  cases h : d && paired i a.size with
  | false => exact singleTicket d a i lt fit h
  | true =>
    have eq := finish_draw (s := ⟨i,a⟩) d lt fit
    dsimp only at eq
    rw [h] at eq
    let f := fun j k => finish d ⟨i+2, swap (swap a i j) (i+1) k⟩
    refine eq.trans ((laws.split (a := i+1) (b := i+2) f).trans ?_)
    apply congrArg (Weight.bind _)
    funext j
    have yes := (Bool.and_eq_true _ _ |>.mp h).2
    have room := (pair_room lt yes).1
    symm
    apply singleTicket d _ _ (by simpa) (by simpa)
    simp only [paired, decide_eq_true_eq] at yes
    have odd : (a.size-(i+1)) % 2 ≠ 0 := by omega
    simp [paired, odd]

/-- The pRelOL ticket proof gives the one-swap recurrence in both modes. -/
theorem one_swap (d : Bool) (a : Rows) (i : ℕ) (lt : i < a.size) (fit : a.size < M) :
    finish d ⟨i,a⟩ = Weight.bind (flat (Fin (i+1))) fun j => finish d ⟨i+1, swap a i j⟩ :=
  ticketLaws.one_swap d a i lt fit

/-- Every permutation of positions has weight 1/n!, before projecting to
the payloads at those positions. -/
def uniformRows (a : Rows) : Weight Rows :=
  pushforward (arrange a) (flat (Perm (Fin a.size)))

private def average (d : Bool) (a : Rows) (i : ℕ) : Weight Rows :=
  Weight.bind (flat (Perm (Fin i))) fun p => finish d ⟨i,arrange a p⟩

private theorem grow (laws : Laws) (d : Bool) (a : Rows) (i : ℕ)
    (lt : i < a.size) (fit : a.size < M) :
    average d a i = average d a (i+1) := by
  unfold average
  rw [← laws.extend (i := i) (fun p => finish d ⟨i+1,arrange a p⟩), flat_product]
  apply congrArg (Weight.bind _)
  funext p
  rw [laws.one_swap _ _ _ (by simpa) (by simpa)]
  simp only [swap_arrange a p _ lt]

private theorem initial (d : Bool) (a : Rows) (n : ℕ) (small : n ≤ 1) :
    average d a n = finish d ⟨n,a⟩ := by
  have same (p : Perm (Fin n)) : arrange a p = a := by
    apply Array.ext (by simp)
    intro k hk hk'
    have one (j : Fin n) : p j = j := Fin.ext (by omega)
    simp [arrange, one]
  simp only [average, same]
  exact Weight.bind_const_of_isProbability _ flat_prob _

private theorem terminal (d : Bool) (done : s.a.size ≤ s.i) :
    finish d s = Weight.pure s.a := by simp [finish, closed done]

/-- Permutations act on positions, so repeated values can merge outcomes.
The completed law still has total mass one. -/
theorem uniformRows_probability (a : Rows) : Weight.IsProbability (uniformRows a) := by
  rw [Weight.IsProbability, uniformRows, mass_pushforward]
  exact flat_prob

theorem Laws.uniform_finish (laws : Laws) (d : Bool) (a : Rows) (fit : a.size < M) :
    finish d ⟨1,a⟩ = uniformRows a := by
  have last : average d a a.size = uniformRows a := by
    unfold average uniformRows pushforward
    apply congrArg (Weight.bind _)
    funext p
    exact terminal d (by simp)
  by_cases pos : 1 ≤ a.size
  · have growTo (i : ℕ) (hi : 1 ≤ i) (le : i ≤ a.size) :
        average d a 1 = average d a i := by
      induction i, hi using Nat.le_induction with
      | base => rfl
      | succ i _ ih => exact (ih (by omega)).trans (grow laws d a i le fit)
    exact (initial d a 1 le_rfl).symm.trans ((growTo a.size pos le_rfl).trans last)
  rw [← last, initial _ _ _ (by omega), terminal _ (s := ⟨1,a⟩) (by dsimp; omega),
    terminal _ (s := ⟨a.size,a⟩) le_rfl]

theorem uniform_finish (d : Bool) (a : Rows) (fit : a.size < M) :
    finish d ⟨1,a⟩ = uniformRows a :=
  ticketLaws.uniform_finish d a fit

theorem pairing (a : Rows) (fit : a.size < M) :
    finish false ⟨1,a⟩ = finish true ⟨1,a⟩ :=
  (uniform_finish false a fit).trans (uniform_finish true a fit).symm

/-- The order delivered to one worker, with no row padding. -/
def worker (a : Rows) {w : ℕ} (rank : Fin w) (j : ℕ) : Option (Lang.Word 64) :=
  a[rank.val + j * w]?

/-- A common permutation partitions all positions, including the uneven
last batch. A worker can have an empty subsequence. -/
theorem partition {w : ℕ} (hw : 0 < w) (i : ℕ) :
    ∃! q : Fin w × ℕ, q.1.val + q.2 * w = i := by
  refine ⟨(⟨i % w, Nat.mod_lt i hw⟩, i / w), ?_, ?_⟩
  · simpa [Nat.mul_comm] using Nat.mod_add_div i w
  rintro ⟨r,j⟩ rfl
  simp [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt, Nat.add_mul_div_right _ _ hw,
    Nat.div_eq_of_lt r.isLt]

/-- Each original position has one worker and ordinal in the common
permutation. Distinct positions can carry equal payloads. -/
theorem exactly_once {w : ℕ} (hw : 0 < w) (a : Rows) (p : Perm (Fin a.size))
    (i : Fin a.size) :
    ∃! q : Fin w × ℕ, q.1.val + q.2 * w = (p.symm i).val ∧
      worker (arrange a p) q.1 q.2 = some a[i.val] := by
  obtain ⟨q,hq,unique⟩ := partition hw (p.symm i).val
  refine ⟨q, ⟨hq, ?_⟩, fun r hr => unique r hr.1⟩
  rw [worker, hq, at_old a p (p.symm i) le_rfl, apply_symm_apply,
    Array.getElem?_eq_getElem i.isLt]

/-- Joint law of the ordered worker streams. One permutation supplies
all ranks in a run, including those with no assigned rows. -/
theorem shared (d : Bool) (a : Rows) (fit : a.size < M) (w : ℕ) :
    pushforward (fun b => worker b (w := w)) (finish d ⟨1,a⟩) =
      pushforward (fun p => worker (arrange a p) (w := w)) (flat (Perm (Fin a.size))) := by
  rw [uniform_finish d a fit, uniformRows, pushforward_pushforward]

/-- Two workers replaying different permutations may both return row 0. -/
theorem independent_not_partition :
    worker #[0,1] (0 : Fin 2) 0 = worker #[1,0] (1 : Fin 2) 0 := by decide

end
end Kuno.Shuffle

/-!
## Compiled shuffle

The permutation law and the finite checkpoint contract of the same
decoded machine answers. Scratch schedules may overwrite private cells.
-/

namespace Kuno.Shuffle
open Lang Lang.Programs RelOL RelOL.Prob Compiler Schedule

variable {s : Stage} {a : Rows}

private theorem tags : TagsFit gccShuffleSig := by unfold TagsFit; decide

/-- Division and paired multiplication agree even on exhausted calls and
arbitrary resume positions. The two compiled layouts can be chosen independently. -/
theorem replay (fit : s.a.size < M) (idx : s.i < M) (xs : Tape 64) :
    Implements gccShuffle { store := input s, tape := xs } (answer s xs) ∧
    Implements Tuned.mulShuffle { store := input s, tape := xs } (answer s xs) := by
  have impl (fast : Bool) :=
    (finite_correct (entry fast) tags (input s) (answer s) (execute fast fit idx)).2 xs
  exact ⟨impl false, impl true⟩

/-- Observe the exit tag and array. The fresh client does not see cursor
values or requests between chunks. -/
def observe (r : Result 64) := (r.control, r.memory)

def complete (a : Rows) : Control 64 × Array Rows := (.done "Complete" [], #[a])

/-- The actual pRelOL interpretation with independent refill has no residual
mass on faults or requests. -/
theorem fresh (duo fast : Bool) (fit : a.size < M) :
    pushforward observe (freshLaw (kernel duo fast).body (input ⟨1,a⟩)) =
      pushforward complete (uniformRows a) := by
  rw [fresh_observed _ rfl observe (fun y => y.1.needs) (fun _ => rfl) 0,
    ← uniform_finish duo a fit, finish, pushforward_iSup _ _ (segment_mono _ _)]
  apply iSup_congr
  intro k
  rw [max_eq_right (Nat.zero_le k), finiteLaw_of_exec _ _ k _
    (runs duo fast (s := ⟨1,a⟩) fit (by change 1 < M; decide)), pushforward_pushforward,
    bind_pushforward, segment, pushforward_bind]
  apply congrArg (Weight.bind _)
  funext xs
  simp only [observe, outcome, reply, completed]
  split <;> simp [Control.needs, complete]

/-- Supply actual decoded returns to the caller. Only the unlimited-refill
limit discards suspended calls, never an individual machine specification. -/
noncomputable def delivered (r : Result 64) : Weight Rows :=
  if r.control.needs then 0 else Weight.pure (r.memory[0]?.getD #[])

/-- The caller sees the exact checkpoint, cursor and memory even on a
partial call. The schedule can change between calls. -/
def Returns {duo fast : Bool} (artifact : Artifact (kernel duo fast)) (s : Stage)
    (xs : Tape 64) : Prop :=
  ∃ t, Exec (kernel duo fast).body { store := input s, tape := xs } t ∧
      t.result = outcome duo s xs ∧
      ∀ (name : String) [Kraken.WellFormedLayout (artifact.scratchCode name)]
        (e : Env gccShuffleSig), Input e (kernel duo fast) { store := input s, tape := xs } →
        CallSpec (artifact.scratchCode name) (some name) e.ra (fun m => m = e.entry)
          (fun _ m => Final e t m true ∧ decode e m = some (outcome duo s xs))
          (by simp [Artifact.scratchCode, compileWith, Kraken.Program.labels, mark])

theorem machine {duo fast : Bool} (artifact : Artifact (kernel duo fast)) (fit : s.a.size < M)
    (idx : s.i < M) (xs : Tape 64) : Returns artifact s xs := by
  obtain ⟨t,run,eq⟩ := runs duo fast fit idx xs
  refine ⟨t,run,eq,?_⟩
  rw [← eq]
  exact fun name _ _ init => artifact.scratch_correct name tags init run

/-- Connecting decoded checkpoints to the refill process is independent
of the argument for the final permutation distribution. -/
theorem limit (duo : Bool) (a : Rows) :
    (⨆ k, Weight.bind (pushforward (outcome duo ⟨1,a⟩) (iid (uniform M) k)) delivered) =
      finish duo ⟨1,a⟩ := by
  apply iSup_congr
  intro k
  rw [bind_pushforward, segment]
  apply congrArg (Weight.bind _)
  funext xs
  simp only [outcome, delivered, reply, completed]
  split <;> simp [Control.needs]

/-- Each decoded return implements the finite-tape specification. The
completed answers on increasingly long independent tapes give a uniform
permutation of the original positions. -/
theorem compiled {duo fast : Bool} (artifact : Artifact (kernel duo fast)) (fit : a.size < M) :
    (∀ xs, Returns artifact ⟨1,a⟩ xs) ∧
    (⨆ k, Weight.bind (pushforward (outcome duo ⟨1,a⟩) (iid (uniform M) k)) delivered) =
      uniformRows a := by
  refine ⟨machine artifact fit (by change 1 < M; decide), ?_⟩
  exact (limit duo a).trans (uniform_finish duo a fit)

end Kuno.Shuffle
