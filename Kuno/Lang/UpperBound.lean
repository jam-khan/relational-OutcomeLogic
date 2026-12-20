import Kuno.Lang.Programs

/-!
# Strict upper bound on a prepared table

Both weighted indexing and speculative recovery use the same seven-slot
search. Its specification also allows repeated prefixes and an omitted
final total. The loop bisects a half-open interval of candidate rows.
-/

namespace Kuno.Lang.Programs
local macro:max "i%" n:num : term => `(⟨$n, by first | (change $n < 7; decide) | decide⟩)
local macro:max "v%" n:num : term => `(Expr.slot i%$n)

/-- All rows before the answer fail the strict test and all later rows pass. -/
structure Cut (table : Array (Word 64)) (ticket answer : Nat) : Prop where
  fits : table.size < 2 ^ 64
  end_le : answer ≤ table.size
  row : ∀ i, i < table.size → ∃ w, table[i]? = some w ∧ (ticket < w.toNat ↔ answer ≤ i)

namespace Cut

abbrev layout (g : Shape) := { g with slots := 7 }
private abbrev S (g : Shape) := State 64 (layout g)
variable {g : Shape} {k y : Nat} {a : Buffer (layout g)} {s : S g}

private def body (a : Buffer (layout g)) : Stmt 64 (layout g) :=
  block [
    .op (.set i%5 (.add v%3 (.shr (.sub v%4 v%3) i%1))),
    .op (.load i%6 a v%5),
    .branch (.lt v%2 v%6) (.op (.set i%4 v%5)) (.op (.set i%3 (.add v%5 (.lit 1))))]

private def loop (a : Buffer (layout g)) : Stmt 64 (layout g) :=
  .loop (.lt v%3 v%4) (body a)

private structure At (s t : S g) (k l h : Nat) : Prop where
  live : t.store.control = .running
  mem : t.store.mem = s.store.mem
  cursor : t.cursor = s.cursor
  ticket : t.store.slot[2].toNat = k
  lo : t.store.slot[3].toNat = l
  hi : t.store.slot[4].toNat = h

private theorem bisect (cut : Cut s.store.mem[a.val] k y)
    {t : S g} {l h : Nat} (inv : At s t k l h) (le : l ≤ y) (ge : y ≤ h) (end_le : h ≤ s.store.mem[a.val].size) :
    ∃ z, Exec (loop a) t z ∧ At s z k y y := by
  have guard : Test.holds (.lt v%3 v%4) t = true ↔ l < h := by
    simp [Test.holds, State.active, inv.live, Test.eval, Expr.eval, inv.lo, inv.hi,
      BitVec.ult_iff_lt, BitVec.lt_def]
  by_cases run : l < h
  · let mid := l + (h - l) / 2
    have low : l ≤ mid := by unfold mid; omega
    have high : mid < h := by unfold mid; omega
    have fits := Nat.lt_of_le_of_lt end_le cut.fits
    obtain ⟨w, get, hit⟩ := cut.row mid (Nat.lt_of_lt_of_le high end_le)
    let u := (t.perform (.set i%5 (.add v%3 (.shr (.sub v%4 v%3) i%1)))).perform
      (.load i%6 a v%5)
    have diff : t.store.slot[3] ≤ t.store.slot[4] := by
      rw [BitVec.le_def, inv.lo, inv.hi]
      omega
    have center :
        (t.store.slot[3] + ((t.store.slot[4] - t.store.slot[3]) >>> (1 : Nat))).toNat = mid := by
      simp only [BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_sub_of_le diff,
        inv.lo, inv.hi, Nat.shiftRight_eq_div_pow]
      exact Nat.mod_eq_of_lt (Nat.lt_trans high fits)
    have hu : At s u k l h ∧ u.store.slot[5].toNat = mid ∧ u.store.slot[6] = w := by
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
        simp [u, State.perform, State.active, inv.live, inv.mem, inv.cursor, inv.ticket,
          Op.eval, Expr.eval, Store.put, center, get, inv.lo, inv.hi]
    obtain ⟨pres, idx, val⟩ := hu
    have take : Test.holds (.lt v%2 v%6) u = true ↔ y ≤ mid := by
      simp [Test.holds, State.active, pres.live, Test.eval, Expr.eval, pres.ticket,
        val, BitVec.ult_iff_lt, BitVec.lt_def, hit]
    by_cases small : y ≤ mid
    · have step : At s (u.perform (.set i%4 v%5)) k l mid := by
        constructor <;> simp [State.perform, State.active, Op.eval, Expr.eval, Store.put,
          pres.live, pres.mem, pres.cursor, pres.ticket, pres.lo, idx]
      obtain ⟨z, tail, post⟩ := bisect cut step le small (Nat.le_trans (Nat.le_of_lt high) end_le)
      exact ⟨z, .step (guard.mpr run) (.seq (.op ..) (.seq (.op ..)
        (.yes (take.mpr small) (.op ..)))) tail, post⟩
    · have step : At s (u.perform (.set i%3 (.add v%5 (.lit 1)))) k (mid + 1) h := by
        constructor <;> simp [State.perform, State.active, Op.eval, Expr.eval, Store.put,
          pres.live, pres.mem, pres.cursor, pres.ticket, pres.hi, idx,
          Nat.mod_eq_of_lt (show mid + 1 < 2^64 by omega)]
      obtain ⟨z, tail, post⟩ := bisect cut step (by omega) ge end_le
      exact ⟨z, .step (guard.mpr run) (.seq (.op ..) (.seq (.op ..)
        (.no (Bool.eq_false_iff.mpr (mt take.mp small)) (.op ..)))) tail, post⟩
  · refine ⟨t, .stop (Bool.eq_false_iff.mpr (mt guard.mp run)), ?_⟩
    obtain rfl : l = y := by omega
    obtain rfl : l = h := by omega
    exact inv
termination_by h - l
decreasing_by all_goals omega

/-- Two initialized bounds suffice. No assumptions on the scratch slots. -/
theorem execute (cut : Cut s.store.mem[a.val] k y) (live : s.store.control = .running)
    (ticket : s.store.slot[2].toNat = k) :
    ∃ z, Exec (upperBound a v%2 i%3 i%4 i%5 i%6) s z ∧
      z.store.control = .running ∧ z.store.mem = s.store.mem ∧
      z.cursor = s.cursor ∧ z.store.slot[3].toNat = y := by
  let t := (s.perform (.set i%3 (.lit 0))).perform (.set i%4 (.len a))
  have start : At s t k 0 s.store.mem[a.val].size := by
    constructor <;> simp [t, State.perform, State.active, live, Op.eval, Expr.eval, Store.put,
      ticket, Nat.mod_eq_of_lt cut.fits]
  obtain ⟨z, tail, h⟩ := bisect cut start (Nat.zero_le _) cut.end_le (Nat.le_refl _)
  exact ⟨z, .seq (.op ..) (.seq (.op ..) tail), h.live, h.mem, h.cursor, h.lo⟩

end Cut
end Kuno.Lang.Programs
