import Kuno.Lang.Subset
import Kuno.Lang.Semantics

/-! The common Algorithm R and Floyd draw. A rejection at population
size i+1 consumes a word and preserves the entire output buffer. -/

namespace Kuno.Subset
open Lang Lang.Programs
open Expr (lit)
local macro:max "i%" n:num : term => `(⟨$n, by decide⟩)
local macro:max "v%" n:num : term => `(Expr.slot i%$n)

structure Ready (n : Nat) (b : Data) (s : Stage) (t : S) : Prop where
  live : t.store.control = .running
  mem : t.store.mem = #v[pack s.a b]
  count : t.store.slot[0].toNat = n
  idx : t.store.slot[1].toNat = s.i

def target (f : Bool) (n : Nat) (b : Data) (s : Stage) (t : S) : Result 64 :=
  let v := feed f n s t.tape
  reply n b v.1 (t.cursor + v.2)

variable {s : Stage} {t u z : S} {n : Nat} {b : Data} {x : Fin M} {xs : Tape 64}

theorem inert (c : Cmd) (off : t.active = false) : Exec c t t := by
  induction c with
  | op a => simpa [State.perform, off] using Exec.op a t
  | read x tag fields => simpa [State.read, off] using Exec.read x tag fields t
  | seq _ _ h k => exact .seq h k
  | branch _ _ _ _ h => exact .no (by simp [Test.holds, off]) h
  | loop => exact .stop (by simp [Test.holds, off])

theorem asWord {w : Word 64} {v : Nat} (h : w.toNat = v) : w = word v := by
  subst v
  simp [word]

private def bound : Expr 64 sig := .add v%1 (lit 1)
private def attempt : Cmd := .seq (.read i%2 "More" [v%1]) (.op (.mulWide i%2 i%3 v%2 bound))
private def advance (t : S) : S :=
  (t.read i%2 "More" [v%1]).perform (.mulWide i%2 i%3 v%2 bound)
private def cutoff : Op 64 sig := .divRem i%4 i%5 (.sub (lit 0) bound) bound
private def slow : Test 64 sig := .lt v%3 bound
private def reject : Test 64 sig := .lt v%3 v%5

private def tail (first : Bool) : Cmd :=
  let loop := Stmt.loop reject attempt
  if first then .branch slow (.seq (.op cutoff) loop) (.op .skip) else loop

private def draw (first : Bool) : Cmd := .seq attempt (tail first)

private structure Product (n : Nat) (b : Data) (s : Stage) (t : S) (x : Fin M)
    (xs : Tape 64) (u : S) : Prop extends Ready n b s u where
  tape : u.tape = xs
  cursor : u.cursor = t.cursor+1
  low : u.store.slot[3].toNat = x.val * (s.i + 1) % M
  rank : u.store.slot[2].toNat = x.val * (s.i + 1) / M

private theorem advanced (fit : s.i + 1 < M) (ok : Ready n b s t) (h : t.tape = x :: xs) :
    Product n b s t x xs (advance t) ∧ (advance t).store.slot[5] = t.store.slot[5] := by
  have hi := (high_lt x.isLt (Nat.succ_pos s.i)).trans fit
  refine ⟨⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_⟩,?_⟩ <;>
    simp [advance, bound, State.read, State.fill, State.perform, State.active, Op.eval,
      Expr.eval, Store.put, ok.live, ok.idx, ok.count, ok.mem, h,
      Nat.mod_eq_of_lt fit, Nat.mod_eq_of_lt hi, M]

private theorem setCut (fit : s.i + 1 < M) (pr : Product n b s t x xs u) :
    Product n b s t x xs (u.perform cutoff) ∧
      (u.perform cutoff).store.slot[5].toNat = M % (s.i + 1) := by
  have nz : u.store.slot[1] + 1#64 ≠ 0#64 := by
    intro eq
    have := congrArg BitVec.toNat eq
    simp [pr.idx, Nat.mod_eq_of_lt fit] at this
  have cut : (M - (s.i + 1)) % M % (s.i + 1) = M % (s.i + 1) := by
    rw [Nat.mod_eq_of_lt (by omega : M - (s.i + 1) < M)]
    have he := Nat.add_mod_right (M - (s.i + 1)) (s.i + 1)
    rw [Nat.sub_add_cancel fit.le] at he
    exact he.symm
  simp [M] at cut
  refine ⟨⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_⟩,?_⟩ <;>
    simp [cutoff, bound, State.perform, State.active, Op.eval, Expr.eval, Store.put,
      pr.live, nz, pr.mem, pr.idx, pr.count, pr.tape, pr.cursor, pr.low, pr.rank,
      Nat.mod_eq_of_lt fit, M, cut]

private def rest (s : Stage) (x : Fin M) (q z : S) : Prop :=
  if x.val * (s.i + 1) % M < M % (s.i + 1) then Exec (draw false) q z else q = z

private theorem loopPath (pr : Product n b s t x xs u)
    (cut : u.store.slot[5].toNat = M % (s.i + 1)) (z : S)
    (exec : rest s x u z) : Exec (.loop reject attempt) u z := by
  have guard : reject.holds u = true ↔ x.val * (s.i + 1) % M < M % (s.i + 1) := by
    simp [reject, Test.holds, State.active, Test.eval, Expr.eval, pr.live, pr.low, cut,
      BitVec.ult_iff_lt, BitVec.lt_def]
  unfold rest at exec
  split at exec
  · cases exec with
    | seq one loop => exact .step (guard.mpr ‹_›) one loop
  · subst z
    exact .stop (Bool.eq_false_iff.mpr (mt guard.mp ‹_›))

private theorem path (fit : s.i + 1 < M) (pr : Product n b s t x xs u) (first : Bool)
    (hc : first = false → u.store.slot[5].toNat = M % (s.i + 1)) :
    ∃ q, Product n b s t x xs q ∧
      (x.val * (s.i + 1) % M < M % (s.i + 1) → q.store.slot[5].toNat = M % (s.i + 1)) ∧
      ∀ z, rest s x q z → Exec (tail first) u z := by
  cases first with
  | false => exact ⟨u, pr, fun _ => hc rfl, loopPath pr (hc rfl)⟩
  | true =>
    have guard : slow.holds u = true ↔ x.val * (s.i + 1) % M < s.i + 1 := by
      simp [slow, bound, Test.holds, State.active, Test.eval, Expr.eval, pr.live, pr.low,
        pr.idx, BitVec.ult_iff_lt, BitVec.lt_def, Nat.mod_eq_of_lt fit]
    by_cases small : x.val * (s.i + 1) % M < s.i + 1
    · obtain ⟨post, cut⟩ := setCut fit pr
      exact ⟨_,post,fun _ => cut,fun z run =>
        .yes (guard.mpr small) (.seq (.op ..) (loopPath post cut z run))⟩
    · have good := not_lt.mpr ((Nat.mod_lt M (Nat.succ_pos s.i)).le.trans (not_lt.mp small))
      refine ⟨u,pr,fun bad => (good bad).elim, fun z run => ?_⟩
      simp only [rest, ite_eq_right good] at run
      subst z
      exact .no (Bool.eq_false_iff.mpr (mt guard.mp small))
        (by simpa [State.perform, Op.eval] using Exec.op .skip u)

def Found (f : Bool) (n : Nat) (b : Data) (s : Stage) (t z : S) : Prop :=
  (z.active = false ∧ z.result = target f n b s t) ∨
    ∃ r, r < s.i + 1 ∧ Ready n b s z ∧ z.store.slot[2].toNat = r ∧
      z.tape.length < t.tape.length ∧ target f n b (update f s r) z = target f n b s t

theorem ticket (f : Bool) (fit : n < M) (lt : s.i < n) (ok : Ready n b s t) :
    ∃ z, Exec Code.ticket t z ∧ Found f n b s t z := by
  suffices ∀ first, (first = false → t.store.slot[5].toNat = M % (s.i + 1)) →
      ∃ z, Exec (draw first) t z ∧ Found f n b s t z from this true (by simp)
  have size := Nat.lt_of_le_of_lt lt fit
  generalize he : t.tape = ws
  induction ws generalizing t with
  | nil =>
    intro first _
    have off : (advance t).active = false := by
      simp [advance, State.read, State.perform, State.active, he, ok.live]
    refine ⟨_, .seq (.seq (.read ..) (.op ..)) (inert _ off), .inl ⟨off, ?_⟩⟩
    simp [State.read, State.perform, State.active, he, ok.live, ok.mem, asWord ok.idx,
      State.result, Expr.eval, target, feed, reply, lt]
  | cons x xs ih =>
    intro first hc
    obtain ⟨prod,keep⟩ := advanced size ok he
    obtain ⟨q,pr,cut,run⟩ := path size prod first (by rw [keep]; exact hc)
    have same : target f n b s t = target f n b (step f s x) q := by
      simp [target, he, feed, lt, pr.cursor, pr.tape, Nat.add_assoc, Nat.add_comm 1]
    simp only [step, trial] at same
    by_cases bad : x.val * (s.i + 1) % M < M % (s.i + 1)
    · rw [ite_eq_left bad] at same
      obtain ⟨z,ex,hz⟩ := ih pr.toReady pr.tape false (fun _ => cut bad)
      refine ⟨z, .seq (.seq (.read ..) (.op ..)) (run z (by simpa [rest,bad] using ex)), ?_⟩
      rcases hz with endp | ⟨r, hr, live, code, short, eq⟩
      · exact .inl ⟨endp.1, endp.2.trans same.symm⟩
      · exact .inr ⟨r,hr,live,code,by rw [he]; rw [pr.tape] at short; simp; omega,
          eq.trans same.symm⟩
    · rw [ite_eq_right bad] at same
      exact ⟨q, .seq (.seq (.read ..) (.op ..)) (run q (by simp [rest,bad])),
        .inr ⟨_,high_lt x.isLt (Nat.succ_pos s.i), pr.toReady, pr.rank,
          by simp [he, pr.tape], same.symm⟩⟩

end Kuno.Subset
