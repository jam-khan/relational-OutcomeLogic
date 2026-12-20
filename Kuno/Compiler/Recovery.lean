import Kuno.Compiler.Ranked
import Kuno.Logic.Recovery

/-! The two independent recovery strategies use the same compiled CDF lookup.
On acceptance the caller can put zero in the unused recovery slot. -/

namespace Kuno.Speculative
open Lang Lang.Programs Lang.Programs.Tuned Compiler Logic RelOL RelOL.Prob
local macro:max "i%" n:num : term => `(⟨$n, by decide⟩)
local macro:max "v%" n:num : term => `(Expr.slot i%$n)

variable {m : Buffers} {q p : ℕ → ℕ} {n x u v : ℕ}
private abbrev S := State 64 (preparedSig false)

def cdfTables (m : Buffers) (q p : ℕ → ℕ) (n : ℕ) :
    Vector (Array (Word 64)) (preparedSig false).buffers.length :=
  #v[m[0], m[1], (rankedTables m q p n)[2]]

def cdfInput (m : Buffers) (q p : ℕ → ℕ) (n x u v : ℕ) : S :=
  { store := {
      mem := cdfTables m q p n
      slot := #v[.ofNat 64 x, .ofNat 64 u, .ofNat 64 v, 0, 0, 0, 0] } }

private def loaded (s : S) :=
  (s.perform (.load i%4 i%0 v%0)).perform (.load i%5 i%1 v%0)

private theorem load (tables : Tables m n q p) (hx : x < n) (hu : u < q x)
    (hv : v < 2 ^ 64) :
    let s := loaded (cdfInput m q p n x u v)
    s.store.control = .running ∧ s.store.mem = cdfTables m q p n ∧
    s.cursor = 0 ∧ s.store.slot[0].toNat = x ∧ s.store.slot[1].toNat = u ∧
    s.store.slot[2].toNat = v ∧ s.store.slot[4].toNat = q x ∧ s.store.slot[5].toNat = p x := by
  obtain ⟨a, ha, ea⟩ := Option.map_eq_some_iff.mp (tables.draft x hx)
  obtain ⟨b, hb, eb⟩ := Option.map_eq_some_iff.mp (tables.target x hx)
  have ul := hu.trans (ea ▸ a.isLt : q x < 2 ^ 64)
  have qrow : (cdfTables m q p n)[0] = m[0] := rfl
  have prow : (cdfTables m q p n)[1] = m[1] := rfl
  let s := cdfInput m q p n x u v
  have xi : s.store.slot[0].toNat = x := Nat.mod_eq_of_lt (hx.trans tables.fits)
  have ui : s.store.slot[1].toNat = u := Nat.mod_eq_of_lt ul
  have vi : s.store.slot[2].toNat = v := Nat.mod_eq_of_lt hv
  have live : s.store.control = .running := rfl
  have mem : s.store.mem = cdfTables m q p n := rfl
  have zero : s.cursor = 0 := rfl
  change (loaded s).store.control = _ ∧ _
  simp only [← show s = cdfInput m q p n x u v from rfl]
  simp [loaded, State.perform, State.active, Op.eval, Expr.eval, Store.put,
    qrow, prow, xi, ui, vi, live, mem, zero, ha, hb, ea, eb]

theorem cdf_exec (tables : Tables m n q p)
    (bal : ∑ i ∈ Finset.range n, q i = ∑ i ∈ Finset.range n, p i)
    (fit : excess p q n < 2 ^ 64) (t : Ticket q p n) :
    ∃ z, Exec (prepared false).body (cdfInput m q p n t.1 t.2.1 t.2.2) z ∧
      z.result = reply (cdfTables m q p n).toArray (independent bal t) := by
  have hv : t.2.2.val < 2 ^ 64 := t.2.2.isLt.trans_le (by unfold width; omega)
  let s := loaded (cdfInput m q p n t.1 t.2.1 t.2.2)
  obtain ⟨live, mem, used, x, u, v, a, b⟩ := load tables t.1.isLt t.2.1.isLt hv
  change s.store.control = _ at live
  change s.store.mem = _ at mem
  change s.cursor = _ at used
  change s.store.slot[0].toNat = _ at x
  change s.store.slot[1].toNat = _ at u
  change s.store.slot[2].toNat = _ at v
  change s.store.slot[4].toNat = _ at a
  change s.store.slot[5].toNat = _ at b
  have valid : Test.holds (.lt v%1 v%4) s = true := by
    simp [Test.holds, State.active, live, Test.eval, Expr.eval, BitVec.ult_iff_lt,
      BitVec.lt_def, u, a]
  have ok : Test.holds (.lt v%1 v%5) s = true ↔ t.2.1.val < p t.1 := by
    simp [Test.holds, State.active, live, Test.eval, Expr.eval, BitVec.ult_iff_lt,
      BitVec.lt_def, u, b]
  by_cases accept : t.2.1.val < p t.1
  · refine ⟨_, .seq (.op ..) (.seq (.op ..) (.yes valid (.yes (ok.mpr accept) (.op ..)))), ?_⟩
    change (s.perform (.ret "Accepted" [v%0])).result = _
    have word : BitVec.ofNat 64 t.1 = s.store.slot[0] := by simp [← x]
    simp [State.perform, State.active, live, mem, used, State.result, Op.eval, Expr.eval,
      reply, independent, report, token, accept, word]
  · have inRange : t.2.2.val < excess p q n := by
      rw [← rejected bal t.1.isLt t.2.1.isLt accept]
      exact t.2.2.isLt
    have spec : Cut s.store.mem[2] t.2.2 (select p q n t.2.2) := by
      rw [mem]
      exact rankedCut (m := m) tables.fits fit inRange
    obtain ⟨z, run, running, same, cursor, out⟩ :=
      Cut.execute (g := preparedSig false) (a := i%2) (s := s) spec live v
    have len : (cdfTables m q p n)[2].size = n := by
      change (Array.ofFn (fun i : Fin n => BitVec.ofNat 64 (excess p q (i.val + 1)))).size = _
      simp
    have lt : Test.holds (.lt v%3 (.len i%2)) z = true := by
      simpa [Test.holds, State.active, running, Test.eval, Expr.eval, BitVec.ult_iff_lt,
        BitVec.lt_def, out, same, mem, len] using
        (select_interval inRange).1.trans_eq (Nat.mod_eq_of_lt tables.fits).symm
    refine ⟨_, .seq (.op ..) (.seq (.op ..) (.yes valid
      (.no (Bool.eq_false_iff.mpr (mt ok.mp accept)) (.seq run (.yes lt (.op ..)))))), ?_⟩
    have word := congrArg (BitVec.ofNat 64) out
    simp [State.perform, State.active, running, State.result, Op.eval, Expr.eval, same, mem,
      cursor, used, ← word, reply, independent, report, token, accept]
    rfl

theorem recovery_compiled (tables : Tables m n q p)
    (bal : ∑ i ∈ Finset.range n, q i = ∑ i ∈ Finset.range n, p i)
    (fit : excess p q n < 2 ^ 64) :
    (∀ t : Ticket q p n, Implements (prepared false) (cdfInput m q p n t.1 t.2.1 t.2.2)
      (reply (cdfTables m q p n).toArray (independent bal t))) ∧
    (∀ d : Decision q n, Implements rankedSpec (rankedInput m q p n d.1 d.2)
      (reply (rankedTables m q p n).toArray (ranked bal d))) ∧
    let delayed := Weight.bind (flat (Fin (total q n)))
      (fun r => delayedStep bal (draftRanks q n r))
    delayed = pushforward (independent bal ∘ packedRank q p n) (flat _) ∧
    delayed = pushforward (ranked bal ∘ draftRanks q n) (flat _) := by
  refine ⟨fun t => ?_, (ranked_compiled tables bal fit).2.1, recovery bal⟩
  obtain ⟨z, run, out⟩ := cdf_exec tables bal fit t
  rw [← out]
  exact implements_of_exec (prepared false) (by unfold TagsFit; decide) run

end Kuno.Speculative
