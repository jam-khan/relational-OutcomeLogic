import Kuno.Speculative
import Kuno.Lang.Production
import Kuno.Compiler.Decode

/-!
# Speculative sampling under Kraken

The caller supplies the two integer tables, a proposal and two tickets.
The loop invariant accounts for the positive surplus skipped so far.
-/

namespace Kuno.Speculative

open Lang Lang.Programs Lang.Programs.Speculative Compiler

local macro:max "i%" n:num : term => `(⟨$n, by decide⟩)
local macro:max "v%" n:num : term => `(Expr.slot i%$n)

private abbrev S := State 64 speculativeSig
/-- Read-only draft and target arrays in the generated entry. -/
abbrev Buffers := Vector (Array (Word 64)) speculativeSig.buffers.length

/-- Two aligned tables representing the draft and target masses. -/
structure Tables (m : Buffers) (n : ℕ) (q p : ℕ → ℕ) : Prop where
  size : m[0].size = n
  aligned : m[1].size = n
  fits : n < 2 ^ 64
  draft : ∀ i, i < n → (m[0][i]?.map BitVec.toNat) = some (q i)
  target : ∀ i, i < n → (m[1][i]?.map BitVec.toNat) = some (p i)

variable {m : Buffers} {q p : ℕ → ℕ} {n i x y u v : ℕ} {s : S}

private structure Ready (m : Buffers) (s : S) : Prop where
  live : s.store.control = .running
  mem : s.store.mem = m
  cursor : s.cursor = 0

private def load (j : Slot speculativeSig) (s : S) : S :=
  (s.perform (.load i%4 i%0 (.slot j))).perform (.load i%5 i%1 (.slot j))

private theorem loaded (tables : Tables m n q p) (h : Ready m s)
    (j : Fin 4) (hj : s.store.slot[j.val].toNat = i) (hi : i < n) :
    let t := load (j.castLE (by decide)) s
    Ready m t ∧ (∀ k : Fin 4, t.store.slot[k.val] = s.store.slot[k.val]) ∧
    t.store.slot[4].toNat = q i ∧ t.store.slot[5].toNat = p i := by
  obtain ⟨a, ha, ea⟩ := Option.map_eq_some_iff.mp (tables.draft i hi)
  obtain ⟨b, hb, eb⟩ := Option.map_eq_some_iff.mp (tables.target i hi)
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  all_goals
    simp (disch := omega) [load, Vector.getElem_set_ne, State.perform, State.active,
      Op.eval, Expr.eval, Store.put, h.live, h.mem, h.cursor, hj, ha, hb, ea, eb]

private def step : Stmt 64 speculativeSig :=
  .seq take (.op (.set i%3 (.add v%3 (.lit 1))))

private structure AtRow (m : Buffers) (s : S) (q p : ℕ → ℕ) (i v : ℕ)
    : Prop extends Ready m s where
  index : s.store.slot[3].toNat = i
  ticket : s.store.slot[2].toNat + excess p q i = v

private theorem delta {a b : Word 64} {u w : ℕ}
    (ha : a.toNat = u) (hb : b.toNat = w) (h : u < w) :
    (b - a).toNat = w - u := by
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, ha, hb]; omega), ha, hb]

private theorem miss (r : AtRow m s q p i v) (a : s.store.slot[4].toNat = q i)
    (b : s.store.slot[5].toNat = p i) (fit : i + 1 < 2 ^ 64) (skip : excess p q (i + 1) ≤ v) :
    ∃ t, Exec step s t ∧ AtRow m t q p (i + 1) v := by
  rw [excess_succ] at skip
  have ticket := r.ticket
  by_cases pos : q i < p i
  · have d := delta a b pos
    have le : s.store.slot[5] - s.store.slot[4] ≤ s.store.slot[2] := by
      rw [BitVec.le_def, d]
      omega
    refine ⟨_, .seq (.yes ?_ (.no ?_ (.op ..))) (.op ..), ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩⟩
    · simp [Test.holds, State.active, r.live, Test.eval, Expr.eval, BitVec.ult_iff_lt,
        BitVec.lt_def, a, b, pos]
    · apply Bool.eq_false_iff.mpr
      simp [Test.holds, State.active, r.live, Test.eval, Expr.eval, BitVec.ult_iff_lt, le]
    all_goals simp [State.perform, State.active, Op.eval, Expr.eval, Store.put, r.live,
      r.mem, r.cursor, r.index, BitVec.toNat_sub_of_le le, d, excess_succ]
    all_goals omega
  · refine ⟨_, .seq (.no ?_ (.op ..)) (.op ..), ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩⟩
    · apply Bool.eq_false_iff.mpr
      simp [Test.holds, State.active, r.live, Test.eval, Expr.eval, BitVec.ult_iff_lt,
        BitVec.lt_def, a, b, pos]
    all_goals simp [State.perform, State.active, Op.eval, Expr.eval, Store.put, r.live,
      r.mem, r.cursor, r.index, excess_succ]
    all_goals omega

private theorem hit (r : AtRow m s q p i v) (a : s.store.slot[4].toNat = q i)
    (b : s.store.slot[5].toNat = p i) (hi : v < excess p q (i + 1)) :
    ∃ t, Exec step s t ∧ t.result = ⟨.done "Recovered" [.ofNat 64 i], m.toArray, 0⟩ := by
  rw [excess_succ] at hi
  have ticket := r.ticket
  have pos : q i < p i := by omega
  have d := delta a b pos
  refine ⟨_, .seq (.yes ?_ (.yes ?_ (.op ..))) (.op ..), ?_⟩
  · simp [Test.holds, State.active, r.live, Test.eval, Expr.eval, BitVec.ult_iff_lt,
      BitVec.lt_def, a, b, pos]
  · simp [Test.holds, State.active, r.live, Test.eval, Expr.eval, BitVec.ult_iff_lt,
      BitVec.lt_def, d]
    omega
  · simp [State.perform, State.active, State.result, Op.eval, Expr.eval, r.live, r.mem,
      r.cursor, ← r.index]

private theorem scan_to (tables : Tables m n q p) (hy : y < n)
    (lo : excess p q y ≤ v) (hi : v < excess p q (y + 1)) {i : ℕ} {s : S} (le : i ≤ y)
    (r : AtRow m s q p i v) :
    ∃ t, Exec Programs.Speculative.scan s t ∧
      t.result = ⟨.done "Recovered" [.ofNat 64 y], m.toArray, 0⟩ := by
  have lt := le.trans_lt hy
  have test : Test.holds (.lt v%3 (.len i%0)) s = true := by
    have small : i < n % 2 ^ 64 := (Nat.mod_eq_of_lt tables.fits).symm ▸ lt
    simpa [Test.holds, State.active, Test.eval, Expr.eval, r.live, r.mem, r.index,
      BitVec.ult_iff_lt, BitVec.lt_def, tables.size] using small
  obtain ⟨h, same, a, b⟩ := loaded tables r.toReady i%3 r.index lt
  have atNext : AtRow m (load i%3 s) q p i v :=
    ⟨h, (congrArg BitVec.toNat (same i%3)).trans r.index,
      (congrArg (fun w : Word 64 => w.toNat + excess p q i) (same i%2)).trans r.ticket⟩
  by_cases eq : i = y
  · subst i
    obtain ⟨t, hstep, out⟩ := hit atNext a b hi
    refine ⟨t, .step test (.seq (.op ..) (.seq (.op ..) hstep)) (.stop ?_), out⟩
    have hc := congrArg Result.control out
    simp only [State.result] at hc
    simp [Test.holds, State.active, hc]
  · have next : i + 1 ≤ y := by omega
    obtain ⟨t, hstep, ht⟩ := miss atNext a b ((next.trans_lt hy).trans tables.fits)
      ((excess_mono p q next).trans lo)
    obtain ⟨z, tail, hz⟩ := scan_to tables hy lo hi next ht
    exact ⟨z, .step test (.seq (.op ..) (.seq (.op ..) hstep)) tail, hz⟩
termination_by y - i


private theorem recover_exec (tables : Tables m n q p) (h : Ready m s)
    (ticket : s.store.slot[2].toNat = v) (hv : v < excess p q n) :
    ∃ t, Exec Programs.Speculative.recover s t ∧
      t.result = ⟨.done "Recovered" [.ofNat 64 (select p q n v)], m.toArray, 0⟩ := by
  obtain ⟨hy, lo, hi⟩ := select_interval hv
  have r : AtRow m (s.perform (.set i%3 (.lit 0))) q p 0 v := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;>
      simp [State.perform, State.active, Op.eval, Expr.eval, Store.put, h.live, h.mem,
        h.cursor, ticket, excess]
  obtain ⟨t, run, out⟩ := scan_to tables hy lo hi (Nat.zero_le _) r
  refine ⟨_, .seq (.op ..) (.seq run (.op ..)), ?_⟩
  have hc := congrArg Result.control out
  simp only [State.result] at hc
  simpa [State.perform, State.active, hc] using out

/-- Full result, including acceptance status, unchanged tables and cursor zero. -/
def answer (m : Buffers) (q p : ℕ → ℕ) (n x u v : ℕ) : Result 64 :=
  ⟨.done (if u < p x then "Accepted" else "Recovered") [.ofNat 64 (token q p n x u v)],
    m.toArray, 0⟩

private theorem execute (tables : Tables m n q p) (h : Ready m s)
    (same : ∑ i ∈ Finset.range n, q i = ∑ i ∈ Finset.range n, p i)
    (id : s.store.slot[0].toNat = x) (decision : s.store.slot[1].toNat = u)
    (ticket : s.store.slot[2].toNat = v) (hx : x < n) (hu : u < q x)
    (hv : v < width q p n) :
    ∃ t, Exec speculative.body s t ∧ t.result = answer m q p n x u v := by
  obtain ⟨ht, slots, a, b⟩ := loaded tables h i%0 id hx
  let t := load i%0 s
  change Ready m t at ht
  have tx : t.store.slot[0].toNat = x := (congrArg BitVec.toNat (slots i%0)).trans id
  have tu : t.store.slot[1].toNat = u := (congrArg BitVec.toNat (slots i%1)).trans decision
  have tv : t.store.slot[2].toNat = v := (congrArg BitVec.toNat (slots i%2)).trans ticket
  have valid : Test.holds (.lt v%1 v%4) t = true := by
    change t.store.slot[4].toNat = q x at a
    simp [Test.holds, State.active, ht.live, Test.eval, Expr.eval, BitVec.ult_iff_lt,
      BitVec.lt_def, tu, a, hu]
  have accept : Test.holds (.lt v%1 v%5) t = true ↔ u < p x := by
    change t.store.slot[5].toNat = p x at b
    simp [Test.holds, State.active, ht.live, Test.eval, Expr.eval, BitVec.ult_iff_lt,
      BitVec.lt_def, tu, b]
  by_cases ok : u < p x
  · refine ⟨_, .seq (.op ..) (.seq (.op ..) (.yes valid (.yes (accept.mpr ok) (.op ..)))), ?_⟩
    change (t.perform (.ret "Accepted" [v%0])).result = _
    have word : BitVec.ofNat 64 x = t.store.slot[0] := by simp [← tx]
    simp [State.perform, State.active, ht.live, State.result, Op.eval, Expr.eval, ht.mem,
      ht.cursor, answer, token, ok, word]
  · rw [rejected same hx hu ok] at hv
    obtain ⟨last, recov, out⟩ := recover_exec tables ht tv hv
    refine ⟨last, .seq (.op ..) (.seq (.op ..)
      (.yes valid (.no (Bool.eq_false_iff.mpr (mt accept.mp ok)) recov))), ?_⟩
    simpa [answer, token, ok] using out


/-- The caller passes a token, a decision ticket and a recovery ticket in the
first three slots. No tape word is read by this kernel. -/
def input (m : Buffers) (x u v : ℕ) : State 64 speculativeSig :=
  { store := { mem := m, slot := #v[.ofNat 64 x, .ofNat 64 u, .ofNat 64 v, 0, 0, 0] } }

/-- Every ticket triple counted in `token_count` yields the specified token
under Kraken's call semantics when the recovery ticket range fits one word. -/
theorem compiled (tables : Tables m n q p)
    (same : ∑ i ∈ Finset.range n, q i = ∑ i ∈ Finset.range n, p i)
    (fits : width q p n ≤ 2 ^ 64) (hx : x < n) (hu : u < q x) (hv : v < width q p n) :
    Implements speculative (input m x u v) (answer m q p n x u v) := by
  obtain ⟨a, _, ha⟩ := Option.map_eq_some_iff.mp (tables.draft x hx)
  have xFits := hx.trans tables.fits
  have uFits := hu.trans (ha ▸ a.isLt : q x < 2 ^ 64)
  have vFits := hv.trans_le fits
  have init : Ready m (input m x u v) := ⟨rfl, rfl, rfl⟩
  obtain ⟨last, run, out⟩ := execute tables init same
    (Nat.mod_eq_of_lt xFits) (Nat.mod_eq_of_lt uFits) (Nat.mod_eq_of_lt vFits) hx hu hv
  rw [← out]
  exact implements_of_exec speculative (by unfold TagsFit; decide) run

open RelOL RelOL.Prob
open scoped ENNReal

/-- On uniform triples the token returned by the compiled procedure follows
the target law. The decision tag is visible to the caller but projected out
when comparing distributions. -/
theorem compiled_law (tables : Tables m n q p)
    (same : ∑ i ∈ Finset.range n, q i = ∑ i ∈ Finset.range n, p i)
    (fits : width q p n ≤ 2 ^ 64) :
    ∃ out : Ticket q p n → Fin n,
      (∀ t, Implements speculative (input m t.1 t.2.1 t.2.2)
        ⟨.done (if t.2.1.val < p t.1 then "Accepted" else "Recovered")
          [.ofNat 64 (out t)], m.toArray, 0⟩) ∧
      pushforward out (fun _ => (Fintype.card (Ticket q p n) : ℝ≥0∞)⁻¹) =
        fun y : Fin n => (p y : ℝ≥0∞) / ↑(∑ i ∈ Finset.range n, p i) := by
  exact ⟨report same, fun t => compiled tables same fits t.1.isLt t.2.1.isLt t.2.2.isLt, law same⟩

end Kuno.Speculative
