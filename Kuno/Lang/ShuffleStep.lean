import Kuno.Lang.Shuffle
import Kuno.Lang.Pair

/-! A shuffle iteration. The rejection threshold is materialized only on
the slow path. No swap can occur until both indices are available. -/

namespace Kuno.Shuffle
open Lang Lang.Programs
open Expr (lit slot)

local macro:max "i%" n:num : term => `(⟨$n, by decide +revert⟩)
local macro:max "v%" n:num : term => `(Expr.slot i%$n)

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
      simp [setup, State.perform, State.active, Op.eval, Expr.eval, Store.put, ok.live,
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
      simp [codes, advance, State.read, State.fill, State.perform, State.active, Op.eval,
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
        BitVec.toNat_ofFin, Nat.reducePow, a, BitVec.ofNat_eq_ofNat, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, Vector.getElem_set_ne, BitVec.toNat_add,
        ok.idx, BitVec.toNat_ofNat, Nat.one_mod, Nat.mod_eq_of_lt fit₁, Vector.set_set, b,
        Nat.reduceMod, Nat.mod_eq_of_lt fit₂, OfNat.ofNat_ne_one, ok.total, bound,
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
    simp [cutoff, State.perform, State.active, Op.eval, Expr.eval, Store.put, pr.live, nz,
      pr.total, pr.mem, pr.idx, pr.tape, pr.cursor, pr.low, M, cut]
  · rfl
  · simpa [codes] using code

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
