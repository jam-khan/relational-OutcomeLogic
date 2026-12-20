import Kuno.Logic.Alias
import Kuno.Lang.Weighted

/-! Exact alias sampling with a single bounded draw. The header stores the
column count. Each triple stores the cutoff and its two output labels. -/
namespace Kuno.Alias
open Lang Lang.Programs Lang.Programs.Weighted Logic

local macro:max "i%" n:num : term => `(⟨$n, by decide⟩)
local macro:max "v%" n:num : term => `(Expr.slot i%$n)

private abbrev S := State 64 weightedSig

def admissible (ws : List ℕ) :=
  0 < ws.sum * ws.length ∧ ws.sum * ws.length < 2 ^ 64 ∧ 3 * ws.length + 1 < 2 ^ 64

instance (ws : List ℕ) : Decidable (admissible ws) := by unfold admissible; infer_instance

def encode {n : ℕ} (cs : List (Column n)) : Table :=
  let a := cs.toArray
  Array.ofFn fun j : Fin (3 * cs.length + 1) =>
    if j.val = 0 then .ofNat 64 cs.length else
    let field := (j.val - 1) % 3
    let row := a[(j.val - 1) / 3]?
    .ofNat 64 ((row.map fun c =>
      if field = 0 then c.cut else if field = 1 then c.lo.val else c.hi.val).getD 0)

def store (ws : List ℕ) := input (encode (build ws)) (ws.sum * ws.length)

/-- Fail before allocating a table or converting any input to a machine word. -/
def prepare (ws : List ℕ) : Option (Store 64 weightedSig) :=
  if admissible ws then some (store ws) else none

theorem prepare_ok (ws : List ℕ) : prepare ws = some (store ws) ↔ admissible ws := by
  simp [prepare]

theorem prepare_invalid (ws : List ℕ) : prepare ws = none ↔ ¬admissible ws := by
  simp [prepare]

private def readLabel (d : Word 64) : Stmt 64 weightedSig :=
  .seq (.op (.load i%6 i%0 (.add v%5 (.lit d)))) (done "Index" [v%6])

private def lookup : Stmt 64 weightedSig :=
  block [.op (.load i%3 i%0 (.lit 0)), .op (.divRem i%4 i%5 v%2 v%3),
    .op (.set i%5 (.add (.add v%5 v%5) v%5)), .op (.load i%6 i%0 (.add v%5 (.lit 1))),
    .branch (.lt v%4 v%6) (readLabel 2) (readLabel 3)]

def kernel : Entry 64 weightedSig where
  body := withTicket lookup
  checked := by rfl

variable {ws : List ℕ}

private theorem cells {n j : ℕ} {cs : List (Column n)} {c : Column n}
    (h : cs[j]? = some c) :
    (encode cs)[3*j+1]? = some (.ofNat 64 c.cut) ∧
    (encode cs)[3*j+2]? = some (.ofNat 64 c.lo.val) ∧
    (encode cs)[3*j+3]? = some (.ofNat 64 c.hi.val) := by
  have lt := (List.getElem?_eq_some_iff.mp h).choose
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [encode, show 3*j+1 < 3*cs.length+1 by omega, show 3*j+2 < 3*cs.length+1 by omega,
      show 3*j+3 < 3*cs.length+1 by omega, h, Nat.mul_add_div]

private theorem hit (ok : admissible ws) {z : S} {i : ℕ} (_hi : i < ws.sum * ws.length)
    (live : z.store.control = .running) (mem : z.store.mem = #v[encode (build ws)])
    (ticket : z.store.slot[2].toNat = i) :
    ∃ t, Exec lookup z t ∧ t.result =
      reply (encode (build ws)) (some (pick (build ws) i), z.cursor) := by
  have pos := Nat.pos_of_mul_pos_right ok.1
  have nn := Nat.pos_of_mul_pos_left ok.1
  have nf := (Nat.le_mul_of_pos_left ws.length pos).trans_lt ok.2.1
  have wf := (Nat.le_mul_of_pos_right ws.sum nn).trans_lt ok.2.1
  let j := i % ws.length
  have jl : j < ws.length := Nat.mod_lt _ nn
  have jl' : j < (build ws).length := by rwa [length]
  let c := (build ws)[j]
  have get : (build ws)[j]? = some c := List.getElem?_eq_getElem jl'
  have cf := (fits ws c (List.getElem_mem jl')).trans_lt wf
  have table : z.store.mem[0] = encode (build ws) := by rw [mem]; rfl
  have head : z.store.mem[0][0]? = some (.ofNat 64 ws.length) := by
    rw [table]
    simp [encode, length]
  have nf' : ws.length < 18446744073709551616 := nf
  have cf' : c.cut < 18446744073709551616 := cf
  have nz : (BitVec.ofNat 64 ws.length) ≠ 0#64 := by
    intro e
    have := congrArg BitVec.toNat e
    simp [Nat.mod_eq_of_lt nf', nn.ne'] at this
  let u := (z.perform (.load i%3 i%0 (.lit 0))).perform (.divRem i%4 i%5 v%2 v%3)
  have first : u.store.control = .running ∧ u.store.mem = z.store.mem ∧
      u.cursor = z.cursor ∧ u.store.slot[4].toNat = i / ws.length ∧
      u.store.slot[5].toNat = j := by
    simp [u, State.perform, State.active, Op.eval, Expr.eval, Store.put, live, head, nz,
      ticket, Nat.mod_eq_of_lt nf', j]
  obtain ⟨ul, um, used, r, col⟩ := first
  obtain ⟨cut, lo, high⟩ := cells get
  have bound := ok.2.2
  have idx : (u.store.slot[5] + u.store.slot[5] + u.store.slot[5]).toNat = 3*j := by
    simp only [BitVec.toNat_add, col]
    omega
  let v := (u.perform (.set i%5 (.add (.add v%5 v%5) v%5))).perform
    (.load i%6 i%0 (.add v%5 (.lit 1)))
  have second : v.store.control = .running ∧ v.store.mem = z.store.mem ∧
      v.cursor = z.cursor ∧ v.store.slot[4].toNat = i / ws.length ∧
      v.store.slot[5].toNat = 3*j ∧ v.store.slot[6].toNat = c.cut := by
    simp [v, State.perform, State.active, Op.eval, Expr.eval, Store.put, ul, um, table, used,
      idx, cut, r, Nat.mod_eq_of_lt cf',
      Nat.mod_eq_of_lt (show 3*j+1 < 18446744073709551616 by omega)]
  obtain ⟨vl, vm, vu, vr, vj, vc⟩ := second
  have guard : Test.holds (.lt v%4 v%6) v = true ↔ i / ws.length < c.cut := by
    simp [Test.holds, State.active, vl, Test.eval, Expr.eval,
      BitVec.ult_iff_lt, BitVec.lt_def, vr, vc]
  have ans : pick (build ws) i = c.choose (i / ws.length) := by
    simp only [pick, length, ← show j = i % ws.length from rfl, get]; rfl
  have arr : z.store.mem.toArray = #[encode (build ws)] := by rw [mem]
  rw [ans, Column.choose]
  split
  · rename_i h
    refine ⟨_, .seq (.op ..) (.seq (.op ..) (.seq (.op ..) (.seq (.op ..)
      (.yes (guard.mpr h) (.seq (.op ..) (.op ..)))))), ?_⟩
    change ((v.perform (.load i%6 i%0 (.add v%5 (.lit 2)))).perform
      (.ret "Index" [v%6])).result = _
    simp [State.perform, State.active, State.result, Op.eval, Expr.eval, Store.put,
      vl, vm, vu, vj, table, arr, lo, reply, tag,
      Nat.mod_eq_of_lt (show 3*j+2 < 18446744073709551616 by omega)]
  · rename_i h
    refine ⟨_, .seq (.op ..) (.seq (.op ..) (.seq (.op ..) (.seq (.op ..)
      (.no (Bool.eq_false_iff.mpr (mt guard.mp h)) (.seq (.op ..) (.op ..)))))), ?_⟩
    change ((v.perform (.load i%6 i%0 (.add v%5 (.lit 3)))).perform
      (.ret "Index" [v%6])).result = _
    simp [State.perform, State.active, State.result, Op.eval, Expr.eval, Store.put,
      vl, vm, vu, vj, table, arr, high, reply, tag,
      Nat.mod_eq_of_lt (show 3*j+3 < 18446744073709551616 by omega)]

theorem execute (ok : admissible ws) (xs : Tape 64) :
    ∃ t, Exec kernel.body { store := store ws, tape := xs } t ∧
      t.result = reply (encode (build ws))
        (scanned (ws.sum * ws.length) (pick (build ws)) 0 xs) :=
  runLookup (s := { store := store ws, tape := xs }) lookup ok.1 ok.2.1
    (fun h => hit ok h) ⟨rfl, rfl, Nat.mod_eq_of_lt ok.2.1,
      Nat.mod_eq_of_lt ((Nat.mod_lt _ ok.1).trans ok.2.1)⟩

end Kuno.Alias
