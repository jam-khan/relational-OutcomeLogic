import Kuno.Compiler.Speculative
import Kuno.Lang.UpperBound
import Kuno.Lang.Tuned
import Kuno.Logic.Ranked

/-!
# Ranked recovery down to decoded Kraken answers

The two added arrays are fixed before sampling. The caller observes the
acceptance bit and token. Each implementation also leaves its own read-only
tables unchanged and returns a zero cursor.
-/

namespace Kuno.Speculative
open Lang Lang.Programs Lang.Programs.Tuned Compiler Logic RelOL RelOL.Prob
open scoped ENNReal

local macro:max "i%" n:num : term => `(⟨$n, by decide⟩)
local macro:max "v%" n:num : term => `(Expr.slot i%$n)

private abbrev S := State 64 rankedSig
variable {m : Buffers} {q p : ℕ → ℕ} {n x u v : ℕ}

/-- An inclusive CDF for recovery and the starting rank of each rejected row. -/
def rankedTables (m : Buffers) (q p : ℕ → ℕ) (n : ℕ) :
    Vector (Array (Word 64)) rankedSig.buffers.length :=
  #v[m[0], m[1], Array.ofFn fun i : Fin n => BitVec.ofNat 64 (excess p q (i.val + 1)),
    Array.ofFn fun i : Fin n => BitVec.ofNat 64 (excess q p i.val)]

def rankedInput (m : Buffers) (q p : ℕ → ℕ) (n x u : ℕ) : State 64 rankedSig :=
  { store := { mem := rankedTables m q p n, slot := #v[.ofNat 64 x, .ofNat 64 u, 0, 0, 0, 0, 0] } }

private theorem cdf : (rankedTables m q p n)[2] =
    Array.ofFn (fun i : Fin n => BitVec.ofNat 64 (excess p q (i.val + 1))) := rfl

private theorem starts : (rankedTables m q p n)[3] =
    Array.ofFn (fun i : Fin n => BitVec.ofNat 64 (excess q p i.val)) := rfl

theorem rankedCut (size : n < 2 ^ 64) (fit : excess p q n < 2 ^ 64)
    (hv : v < excess p q n) :
    Cut (rankedTables m q p n)[2] v (select p q n v) := by
  obtain ⟨hy, lo, hi⟩ := select_interval hv
  have length : (rankedTables m q p n)[2].size = n := by simp [cdf]
  refine ⟨length.trans_lt size, hy.le.trans_eq length.symm, ?_⟩
  intro i lt
  rw [length] at lt
  have small := (excess_mono p q (show i + 1 ≤ n from lt)).trans_lt fit
  refine ⟨.ofNat 64 (excess p q (i + 1)), by simp [cdf, lt], ?_⟩
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  constructor
  · intro test
    exact le_of_not_gt fun h => test.not_ge ((excess_mono p q h).trans lo)
  · intro h
    exact hi.trans_le (excess_mono p q (Nat.succ_le_succ h))

private def loaded (s : S) :=
  (s.perform (.load i%4 i%0 v%0)).perform (.load i%5 i%1 v%0)

private structure Ready (m : Buffers) (q p : ℕ → ℕ) (n x u : ℕ) (s : S) : Prop where
  live : s.store.control = .running
  mem : s.store.mem = rankedTables m q p n
  cursor : s.cursor = 0
  proposal : s.store.slot[0].toNat = x
  decision : s.store.slot[1].toNat = u
  draft : s.store.slot[4].toNat = q x
  target : s.store.slot[5].toNat = p x

private theorem load_tables (tables : Tables m n q p) (hx : x < n) (hu : u < q x) :
    Ready m q p n x u (loaded (rankedInput m q p n x u)) := by
  obtain ⟨a, ha, ea⟩ := Option.map_eq_some_iff.mp (tables.draft x hx)
  obtain ⟨b, hb, eb⟩ := Option.map_eq_some_iff.mp (tables.target x hx)
  have ul := hu.trans (ea ▸ a.isLt : q x < 2 ^ 64)
  have qrow : (rankedTables m q p n)[0] = m[0] := rfl
  have prow : (rankedTables m q p n)[1] = m[1] := rfl
  have xi : (rankedInput m q p n x u).store.slot[0].toNat = x :=
    Nat.mod_eq_of_lt (hx.trans tables.fits)
  have ui : (rankedInput m q p n x u).store.slot[1].toNat = u := Nat.mod_eq_of_lt ul
  have live : (rankedInput m q p n x u).store.control = .running := rfl
  have mem : (rankedInput m q p n x u).store.mem = rankedTables m q p n := rfl
  have zero : (rankedInput m q p n x u).cursor = 0 := rfl
  constructor <;> simp [loaded, State.perform, State.active, Op.eval, Expr.eval, Store.put,
    qrow, prow, xi, ui, live, mem, zero, ha, hb, ea, eb]

private theorem recover_ranked {s : S} (ready : Ready m q p n x u s)
    (size : n < 2 ^ 64) (fit : excess p q n < 2 ^ 64) (hx : x < n) (no : ¬u < p x)
    (valid : position q p x u < excess p q n) :
    ∃ t, Exec rankedRecovery s t ∧
      t.result = ⟨.done "Recovered" [.ofNat 64 (select p q n (position q p x u))],
        (rankedTables m q p n).toArray, 0⟩ := by
  let t := (s.perform (.load i%2 i%3 v%0)).perform
    (.set i%2 (.add v%2 (.sub v%1 v%5)))
  have ge : s.store.slot[5] ≤ s.store.slot[1] := by
    rw [BitVec.le_def, ready.decision, ready.target]
    omega
  have setup : t.store.control = .running ∧ t.store.mem = rankedTables m q p n ∧
      t.cursor = 0 ∧ t.store.slot[2].toNat = position q p x u := by
    have small := valid.trans fit
    unfold position at small
    simpa [t, State.perform, State.active, ready.live, ready.mem, ready.cursor,
      Op.eval, Expr.eval, Store.put, starts, ready.proposal, hx, BitVec.toNat_sub_of_le ge,
      ready.decision, ready.target, position] using small
  obtain ⟨live, mem, cursor, ticket⟩ := setup
  have spec : Cut t.store.mem[2] (position q p x u) (select p q n (position q p x u)) := by
    rw [mem]
    exact rankedCut size fit valid
  obtain ⟨z, run, running, same, used, out⟩ :=
    Cut.execute (g := rankedSig) (a := i%2) (s := t) spec live ticket
  have lt : Test.holds (.lt v%3 (.len i%2)) z = true := by
    simpa [Test.holds, State.active, running, Test.eval, Expr.eval, BitVec.ult_iff_lt,
      BitVec.lt_def, out, same, mem, cdf] using
      (select_interval valid).1.trans_eq (Nat.mod_eq_of_lt size).symm
  refine ⟨_, .seq (.op ..) (.seq (.op ..) (.seq run (.yes lt (.op ..)))), ?_⟩
  have word := congrArg (BitVec.ofNat 64) out
  simp [State.perform, State.active, running, State.result, Op.eval, Expr.eval, same, mem,
    used, cursor, ← word]
  rfl

/-- Every legal decision terminates with the specified answer. -/
theorem ranked_exec (tables : Tables m n q p)
    (bal : ∑ i ∈ Finset.range n, q i = ∑ i ∈ Finset.range n, p i)
    (fit : excess p q n < 2 ^ 64) (d : Decision q n) :
    ∃ t, Exec rankedSpec.body (rankedInput m q p n d.1 d.2) t ∧
      t.result = ⟨.done (if d.2.val < p d.1 then "Accepted" else "Recovered")
        [.ofNat 64 (rankedReport bal d)], (rankedTables m q p n).toArray, 0⟩ := by
  let s := loaded (rankedInput m q p n d.1 d.2)
  have h : Ready m q p n d.1 d.2 s := load_tables tables d.1.isLt d.2.isLt
  have valid : Test.holds (.lt v%1 v%4) s = true := by
    simp [Test.holds, State.active, h.live, Test.eval, Expr.eval, BitVec.ult_iff_lt,
      BitVec.lt_def, h.decision, h.draft]
  have ok : Test.holds (.lt v%1 v%5) s = true ↔ d.2.val < p d.1 := by
    simp [Test.holds, State.active, h.live, Test.eval, Expr.eval, BitVec.ult_iff_lt,
      BitVec.lt_def, h.decision, h.target]
  by_cases accept : d.2.val < p d.1
  · refine ⟨_, .seq (.op ..) (.seq (.op ..) (.yes valid (.yes (ok.mpr accept) (.op ..)))), ?_⟩
    change (s.perform (.ret "Accepted" [v%0])).result = _
    have word : BitVec.ofNat 64 d.1 = s.store.slot[0] := by simp [← h.proposal]
    simp [State.perform, State.active, h.live, h.mem, h.cursor, State.result, Op.eval, Expr.eval,
      rankedReport, token, accept, word]
  · obtain ⟨last, run, out⟩ := recover_ranked h tables.fits fit d.1.isLt accept
      ((position_lt d.1.isLt d.2.isLt accept).trans_eq (balance bal))
    refine ⟨last, .seq (.op ..) (.seq (.op ..)
      (.yes valid (.no (Bool.eq_false_iff.mpr (mt ok.mp accept)) run))), ?_⟩
    simpa [rankedReport, token, accept] using out

/-- Convert a public decision and token to their machine representation. -/
def reply (memory : Array (Array (Word 64))) (r : Bool × Fin n) : Result 64 :=
  ⟨.done (if r.1 then "Accepted" else "Recovered") [.ofNat 64 r.2], memory, 0⟩

/-- Exact per-input machine results, independent of the ticket distribution. -/
theorem ranked_implementations (tables : Tables m n q p)
    (bal : ∑ i ∈ Finset.range n, q i = ∑ i ∈ Finset.range n, p i)
    (fit : excess p q n < 2 ^ 64) :
    (∀ t : Ticket q p n, Implements speculative (input m t.1 t.2.1 t.2.2)
      (reply m.toArray (independent bal t))) ∧
    (∀ d : Decision q n, Implements rankedSpec (rankedInput m q p n d.1 d.2)
      (reply (rankedTables m q p n).toArray (ranked bal d))) := by
  constructor
  · intro t
    have fits : width q p n ≤ 2 ^ 64 := by unfold width; omega
    simpa [independent, reply, report, answer] using
      compiled tables bal fits t.1.isLt t.2.1.isLt t.2.2.isLt
  · intro d
    obtain ⟨t, run, out⟩ := ranked_exec tables bal fit d
    have machine := implements_of_exec rankedSpec (by unfold TagsFit; decide) run
    rw [out] at machine
    simpa [ranked, reply] using machine

/-- Two compiled implementations with different ticket interfaces. The
prepared tables and rejected proposals are private. The public results agree
jointly, and the optimized token alone follows the target histogram. -/
theorem ranked_compiled (tables : Tables m n q p)
    (bal : ∑ i ∈ Finset.range n, q i = ∑ i ∈ Finset.range n, p i)
    (fit : excess p q n < 2 ^ 64) :
    (∀ t : Ticket q p n, Implements speculative (input m t.1 t.2.1 t.2.2)
      (reply m.toArray (independent bal t))) ∧
    (∀ d : Decision q n, Implements rankedSpec (rankedInput m q p n d.1 d.2)
      (reply (rankedTables m q p n).toArray (ranked bal d))) ∧
    pushforward (independent bal) (flat (Ticket q p n)) =
      pushforward (ranked bal) (flat (Decision q n)) ∧
    pushforward (rankedReport bal) (flat (Decision q n)) =
      fun y : Fin n => (p y : ℝ≥0∞) / ↑(∑ i ∈ Finset.range n, p i) := by
  obtain ⟨src, dst⟩ := ranked_implementations tables bal fit
  exact ⟨src, dst, (rankedProof bal).sound, rankedLaw bal⟩

end Kuno.Speculative
