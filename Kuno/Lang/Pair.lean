import Kuno.Lang.Programs
import Kuno.Lang.Observation

/-!
# A source transformation that preserves each tape

Compare a product-rank draw followed by division with the two successive
wide products. The simulation includes every retry, even the attempt that
discovers that the tape is empty.
-/

namespace Kuno.Lang.Programs.Pair

open RelOL RelOL.Prob
open Expr (slot)
local macro:max "i%" n:num : term => `(⟨$n, by decide⟩)
local macro:max "v%" n:num : term => `(Expr.slot i%$n)

private abbrev S (w : ℕ) := State w pairSig

variable {w : ℕ} {a b : ℕ}

private def advance (fast : Bool) (s : S w) : S w :=
  let t := s.read i%3 "PairStart" []
  if fast then (t.perform (.mulWide i%3 i%4 v%3 v%0)).perform (.mulWide i%5 i%4 v%4 v%1)
  else t.perform (.mulWide i%3 i%4 v%3 v%6)

private def emit (fast : Bool) (s : S w) : S w :=
  let t := if fast then s else s.perform (.divRem i%3 i%5 v%3 v%1)
  t.perform (.ret "Pair" [v%3, v%5])

private theorem exec_attempt (fast : Bool) (s : S w) : Exec (attempt fast) s (advance fast s) := by
  cases fast
  · exact .seq (.read ..) (.op ..)
  · exact .seq (.read ..) (.seq (.op ..) (.op ..))

private theorem last (fast : Bool) (s : S w) (h : reject.holds (advance fast s) = false) :
    Exec (retry fast) s (emit fast (advance fast s)) := by
  refine .seq (.seq (exec_attempt fast s) (.stop h)) ?_
  cases fast
  · exact .seq (.op ..) (.op ..)
  · exact .op ..

private theorem more (fast : Bool) (s t : S w) (h : reject.holds (advance fast s) = true)
    (tail : Exec (retry fast) (advance fast s) t) : Exec (retry fast) s t := by
  change Exec (.seq (.seq _ _) _) _ _ at tail
  cases tail with
  | seq first rest =>
    cases first with
    | seq body loop => exact .seq (.seq (exec_attempt fast s) (.step h body loop)) rest

private structure Ready (a b : ℕ) (s : S w) : Prop where
  live : s.store.control = .running
  left : s.store.slot[0].toNat = a
  right : s.store.slot[1].toNat = b
  cut : s.store.slot[2].toNat = 2 ^ w % (a * b)
  product : s.store.slot[6].toNat = a * b

private def decision (fast : Bool) (t : S w) : Option (ℕ × ℕ) :=
  if reject.holds t then none
  else
    let x := t.store.slot[3].toNat
    let y := t.store.slot[5].toNat
    let n := t.store.slot[1].toNat
    if fast then some (x,y) else some (x/n, x%n)

private theorem next (fast : Bool) (s : S w) (hs : Ready a b s)
    (x : Fin (2 ^ w)) (xs : Tape w) (he : s.tape = x :: xs) :
    Ready a b (advance fast s) ∧ (advance fast s).cursor = s.cursor + 1 ∧
      (advance fast s).tape = xs ∧ (advance fast s).store.mem = s.store.mem := by
  cases fast <;> refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp [advance, State.read, State.fill, State.perform, State.active, Op.eval, Store.put,
      he, hs.live, hs.left, hs.right, hs.cut, hs.product]

private theorem advance_decision (fast : Bool) (s : S w) (hs : Ready a b s)
    (ha : 0 < a) (hb : 0 < b) (x : Fin (2 ^ w)) (xs : Tape w) (he : s.tape = x :: xs) :
    decision fast (advance fast s) =
      (trial (2 ^ w) (a * b) x.val).map (fun r => (r / b, r % b)) := by
  have fit : a * b < 2 ^ w := hs.product ▸ s.store.slot[6].isLt
  have lt₁ : a < 2 ^ w := hs.left ▸ s.store.slot[0].isLt
  have lt₂ : b < 2 ^ w := hs.right ▸ s.store.slot[1].isLt
  have hM : 0 < 2 ^ w := by positivity
  have h₁ := Nat.mod_eq_of_lt ((high_lt x.isLt ha).trans lt₁)
  have h₂ := Nat.mod_eq_of_lt ((high_lt (Nat.mod_lt (x.val * a) hM) hb).trans lt₂)
  have h₃ := Nat.mod_eq_of_lt ((high_lt x.isLt (Nat.mul_pos ha hb)).trans fit)
  cases fast with
  | false =>
    simp [decision, advance, State.read, State.fill, State.perform, State.active, Op.eval,
      Store.put, reject, Test.holds, Test.eval, Expr.eval, he, hs.live, hs.cut, hs.product,
      hs.right, BitVec.ult_iff_lt, BitVec.lt_def, h₃, trial]
    split <;> rfl
  | true =>
    rw [← batch_trial hM hb]
    simp [decision, advance, State.read, State.fill, State.perform, State.active, Op.eval,
      Store.put, reject, Test.holds, Test.eval, Expr.eval, he, hs.live, hs.cut, hs.left,
      hs.right, BitVec.ult_iff_lt, BitVec.lt_def, h₁, h₂, batchTrial]

def tag (w : ℕ) : Option (ℕ × ℕ) → Control w
  | none => .need "PairStart" []
  | some (i,j) => .done "Pair" [BitVec.ofNat w i, BitVec.ofNat w j]

private theorem finished (fast : Bool) (s : S w) (hs : Ready a b s) (hb : 0 < b)
    (h : reject.holds s = false) :
    (emit fast s).result = ⟨tag w (decision fast s), s.store.mem.toArray, s.cursor⟩ := by
  have hn : s.store.slot[1] ≠ 0#w := by
    intro he
    have := hs.right
    simp [he] at this
    omega
  have div : ∀ x y : Word w, x / y = BitVec.ofNat w (x.toNat / y.toNat) := by
    intro x y
    rw [BitVec.toNat_eq]
    simp [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)]
  have rem : ∀ x y : Word w, x % y = BitVec.ofNat w (x.toNat % y.toNat) := by
    intro x y
    rw [BitVec.toNat_eq]
    simp [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) x.isLt)]
  cases fast <;> simp [emit, State.perform, State.result, State.active, Op.eval, Expr.eval,
    Store.put, decision, hs.live, hn, h, tag, div, rem]

private def prepare (s : S w) : S w :=
  (s.perform (.mulWide i%3 i%6 v%0 v%1)).perform (.divRem i%3 i%2 (.sub (.lit 0) v%6) v%6)

private theorem prepared (s : S w) (hs : s.store.control = .running)
    (ha : s.store.slot[0].toNat = a) (hb : s.store.slot[1].toNat = b)
    (pos : 0 < a * b) (fit : a * b < 2 ^ w) :
    Ready a b (prepare s) ∧ (prepare s).cursor = s.cursor ∧
      (prepare s).tape = s.tape ∧ (prepare s).store.mem = s.store.mem := by
  have hn : BitVec.ofNat w (a * b) ≠ 0#w := by
    rw [Ne, BitVec.toNat_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
    exact pos.ne'
  have cut : (2 ^ w - a * b) % 2 ^ w % (a * b) = 2 ^ w % (a * b) := by
    rw [Nat.mod_eq_of_lt (show 2 ^ w - a * b < 2 ^ w by omega)]
    have he := Nat.add_mod_right (2 ^ w - a * b) (a * b)
    rw [Nat.sub_add_cancel fit.le] at he
    exact he.symm
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp [prepare, State.perform, State.active, Op.eval, Expr.eval, Store.put, hs, ha, hb, hn,
      Nat.mod_eq_of_lt fit, cut]

/-- Decode an accepted rank and retain the cursor even on exhaustion. -/
def answer (b : ℕ) (s : State w pairSig) (r : Answer) : Result w :=
  ⟨tag w (r.1.map (fun v => (v / b, v % b))), s.store.mem.toArray, r.2⟩

private theorem retries (fast : Bool) (ha : 0 < a) (hb : 0 < b) (s : S w)
    (hs : Ready a b s) : ∃ t, Exec (retry fast) s t ∧
      t.result = answer b s (scan (a * b) s.cursor s.tape) := by
  generalize he : s.tape = xs
  induction xs generalizing s with
  | nil =>
    have hh : reject.holds (advance fast s) = false := by
      cases fast <;>
        simp [advance, State.read, State.perform, State.active, hs.live, he, Test.holds]
    refine ⟨_, last fast s hh, ?_⟩
    cases fast <;> simp [emit, advance, State.read, State.perform, State.active, hs.live, he,
      State.result, answer, scan, tag]
  | cons x xs ih =>
    obtain ⟨hr, hc, ht, hm⟩ := next fast s hs x xs he
    have hd := advance_decision fast s hs ha hb x xs he
    rw [scan]
    cases hg : reject.holds (advance fast s) with
    | true =>
      have miss : trial (2 ^ w) (a * b) x.val = none := by
        cases e : trial (2 ^ w) (a * b) x.val <;> simp [decision, hg, e] at hd ⊢
      obtain ⟨u, hu, eq⟩ := ih _ hr ht
      refine ⟨u, more fast s u hg hu, ?_⟩
      simp only [eq, answer, hm, hc, miss]
    | false =>
      refine ⟨_, last fast s hg, ?_⟩
      rw [finished fast _ hr hb hg, hc, hm, hd]
      cases e : trial (2 ^ w) (a * b) x.val with
      | none =>
        cases fast <;> simp [decision, hg, e] at hd
      | some r => rfl

/-- Input slot 0 holds the first bound and slot 1 the second. -/
structure Valid (s : Store w pairSig) : Prop where
  live : s.control = .running
  left : 0 < s.slot[0].toNat
  right : 0 < s.slot[1].toNat
  fit : s.slot[0].toNat * s.slot[1].toNat < 2 ^ w

/-- Both source entries implement a product-bound scan with the same cursor. -/
theorem scan_spec (fast : Bool) (s : State w pairSig) (h : Valid s.store) :
    ∃ t, Exec (body fast) s t ∧ t.result = answer s.store.slot[1].toNat s
      (scan (s.store.slot[0].toNat * s.store.slot[1].toNat) s.cursor s.tape) := by
  obtain ⟨hr, hc, ht, hm⟩ :=
    prepared s h.live rfl rfl (Nat.mul_pos h.left h.right) h.fit
  obtain ⟨t, he, eq⟩ := retries fast h.left h.right _ hr
  refine ⟨t, .seq (.op ..) (.seq (.op ..) he), ?_⟩
  simp only [eq, answer, hc, ht, hm]

variable [NeZero w]

/-- Division may be eliminated even when the caller observes input exhaustion. -/
theorem rank_fused (s : State w pairSig) (h : Valid s.store) :
    ∃ t u, Exec (rank w).body s t ∧ Exec (fused w).body s u ∧ t.result = u.result := by
  obtain ⟨t, ht, et⟩ := scan_spec false s h
  obtain ⟨u, hu, eu⟩ := scan_spec true s h
  exact ⟨t, u, ht, hu, et.trans eu.symm⟩

/-- All three supply policies preserve the joint result, including the cursor. -/
theorem law_rank_fused (s : Store w pairSig) (h : Valid s) (u : Supply w) :
    u.law (rank w).body s = u.law (fused w).body s := by
  apply u.eq_of_replay (by rw [h.live]; rfl)
  intro xs
  obtain ⟨t, v, ht, hv, eq⟩ := rank_fused { store := s, tape := xs } h
  rw [Supply.law, Supply.law, ht.tape_sem, hv.tape_sem, pushforward_pure, pushforward_pure, eq]

theorem finite_rank_fused (s : Store w pairSig) (h : Valid s) (k : ℕ) :
    finiteLaw (rank w).body s k = finiteLaw (fused w).body s k :=
  law_rank_fused s h (.finite k)

theorem fresh_rank_fused (s : Store w pairSig) (h : Valid s) :
    freshLaw (rank w).body s = freshLaw (fused w).body s :=
  law_rank_fused s h .fresh

end Kuno.Lang.Programs.Pair
