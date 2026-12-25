import Kuno.Samplers.Weighted.Tables
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! # Integer alias sampling -/

/-!
## Exact alias tables

Each row starts with n times its original weight. Closing one column removes
exactly one total from the work lists while preserving each label's budget.
All arithmetic in the construction is on natural numbers.
-/

namespace Kuno.Alias
open Logic RelOL RelOL.Prob
open scoped ENNReal

structure Column (n : ℕ) where
  cut : ℕ
  lo : Fin n
  hi : Fin n
  deriving Repr, DecidableEq

variable {n w : ℕ}
private abbrev Item (n : ℕ) := Fin n × ℕ
private def full (x : Item n) : Column n := ⟨x.2, x.1, x.1⟩
private def rest (w : ℕ) (x y : Item n) : Item n := (y.1, y.2 - (w - x.2))

private def fill (w : ℕ) : ℕ → List (Item n) → List (Item n) → List (Column n)
  | 0, _, _ => []
  | _+1, [], ys => ys.map full
  | _+1, xs, [] => xs.map full
  | fuel+1, x::xs, y::ys =>
    let z := rest w x y
    ⟨x.2, x.1, y.1⟩ :: (if z.2 < w then fill w fuel (z::xs) ys else fill w fuel xs (z::ys))

private def initial (ws : List ℕ) : List (Item ws.length) :=
  let a := ws.toArray
  let n := ws.length
  List.ofFn fun i => (i, a[i.val]'(by simp [a]) * n)

def build (ws : List ℕ) : List (Column ws.length) :=
  let xs := initial ws
  let w := ws.sum
  fill w (ws.length + 1) (xs.filter fun x => x.2 < w)
    (xs.filter fun x => !(decide (x.2 < w)))

private def mass (i : ℕ) (x : Item n) := if x.1.val = i then x.2 else 0
def portion (w i : ℕ) (c : Column n) :=
  (if c.lo.val = i then c.cut else 0) + (if c.hi.val = i then w - c.cut else 0)

private theorem tight {α : Type} {f g : α → ℕ} {xs : List α}
    (le : ∀ x ∈ xs, f x ≤ g x) (eq : (xs.map f).sum = (xs.map g).sum) :
    ∀ x ∈ xs, f x = g x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.forall_mem_cons, List.map_cons, List.sum_cons] at *
    have := List.sum_le_sum le.2
    exact ⟨by omega, ih le.2 (by omega)⟩

private structure Valid (w : ℕ) (xs ys : List (Item n)) (cs : List (Column n)) : Prop where
  size : cs.length = xs.length + ys.length
  fits : ∀ c ∈ cs, c.cut ≤ w
  counts : ∀ i, (cs.map (portion w i)).sum =
    (xs.map (mass i)).sum + (ys.map (mass i)).sum

private theorem close (xs : List (Item n)) (all : ∀ x ∈ xs, x.2 = w) :
    Valid w xs [] (xs.map full) ∧ Valid w [] xs (xs.map full) := by
  have fits : ∀ c ∈ xs.map full, c.cut ≤ w := by
    simpa [full] using fun x hx => (all x hx).le
  have counts (i : ℕ) : ((xs.map full).map (portion w i)).sum = (xs.map (mass i)).sum := by
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro x hx
    simp [portion, full, mass, all x hx]
  constructor <;> exact ⟨by simp, fits, by simpa using counts⟩

private theorem valid (fuel : ℕ) (xs ys : List (Item n))
    (room : xs.length + ys.length < fuel)
    (small : ∀ x ∈ xs, x.2 ≤ w) (big : ∀ x ∈ ys, w ≤ x.2)
    (total : (xs.map Prod.snd).sum + (ys.map Prod.snd).sum = (xs.length + ys.length) * w) :
    Valid w xs ys (fill w fuel xs ys) := by
  induction fuel generalizing xs ys with
  | zero => omega
  | succ k ih =>
    cases xs with
    | nil =>
      simp only [fill]
      exact (close ys (fun y hy => (tight (f := fun _ => w) (g := Prod.snd) big
        (by simpa using total.symm) y hy).symm)).2
    | cons x xs =>
      cases ys with
      | nil =>
        simp only [fill]
        exact (close _ (tight (g := fun _ => w) (f := Prod.snd) small
          (by simpa [Nat.add_mul, Nat.add_comm] using total))).1
      | cons y ys =>
        simp only [List.forall_mem_cons, List.length_cons, List.map_cons, List.sum_cons] at *
        let z := rest w x y
        have loss : z.2 + (w - x.2) = y.2 :=
          Nat.sub_add_cancel ((Nat.sub_le _ _).trans big.1)
        have eq : z.2 + (xs.map Prod.snd).sum + (ys.map Prod.snd).sum =
            (xs.length + ys.length + 1) * w := by
          simp only [Nat.add_mul, one_mul] at total ⊢
          omega
        have step {as bs : List (Item n)} {cs : List (Column n)} (tail : Valid w as bs cs)
            (len : as.length + bs.length = xs.length + ys.length + 1)
            (cnt : ∀ i, (as.map (mass i)).sum + (bs.map (mass i)).sum =
              mass i z + (xs.map (mass i)).sum + (ys.map (mass i)).sum) :
            Valid w (x::xs) (y::ys) (⟨x.2, x.1, y.1⟩ :: cs) := by
          refine ⟨by simp only [List.length_cons, tail.size, len]; omega,
            List.forall_mem_cons.mpr ⟨small.1, tail.fits⟩, fun i => ?_⟩
          simp only [List.map_cons, List.sum_cons, tail.counts, cnt, portion, mass]
          have same : z.1 = y.1 := rfl
          rw [same]
          split_ifs <;> omega
        rw [fill]
        change Valid _ _ _ (_ :: (if z.2 < w then _ else _))
        split
        · rename_i h
          apply step (ih (z::xs) ys (by simp; omega)
            (List.forall_mem_cons.mpr ⟨h.le, small.2⟩) big.2
            (by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using eq))
          · simp; omega
          · simp
        · rename_i h
          apply step (ih xs (z::ys) (by simp; omega) small.2
            (List.forall_mem_cons.mpr ⟨le_of_not_gt h, big.2⟩)
            (by simp only [List.map_cons, List.sum_cons, List.length_cons, ← Nat.add_assoc]; omega))
          · simp [Nat.add_assoc]
          · intro i; simp only [List.map_cons, List.sum_cons]; omega

private theorem built (ws : List ℕ) :
    (build ws).length = ws.length ∧ (∀ c ∈ build ws, c.cut ≤ ws.sum) ∧
    ∀ i, ((build ws).map (portion ws.sum i)).sum = (ws[i]?.getD 0) * ws.length := by
  let small (x : Item ws.length) := decide (x.2 < ws.sum)
  let xs := (initial ws).filter small
  let ys := (initial ws).filter fun x => !(small x)
  have perm : (xs ++ ys).Perm (initial ws) := List.filter_append_perm small _
  have len : xs.length + ys.length = ws.length := by
    simpa only [List.length_append, initial, List.length_ofFn] using perm.length_eq
  have total : (xs.map Prod.snd).sum + (ys.map Prod.snd).sum =
      (xs.length + ys.length) * ws.sum := by
    rw [← List.sum_append, ← List.map_append, (perm.map Prod.snd).sum_eq, len]
    simp only [initial, List.getElem_toArray, List.map_ofFn, Function.comp_def,
      List.sum_ofFn, ← Finset.sum_mul]
    rw [← List.sum_ofFn, List.ofFn_getElem, Nat.mul_comm]
  have ok : Valid ws.sum xs ys (build ws) := valid _ _ _ (by omega)
    (fun x hx => (of_decide_eq_true (List.mem_filter.mp hx).2).le)
    (fun x hx => by simpa [small] using (List.mem_filter.mp hx).2) total
  refine ⟨ok.size.trans len, ok.fits, fun i => ?_⟩
  rw [ok.counts, ← List.sum_append, ← List.map_append, (perm.map (mass i)).sum_eq]
  simp only [initial, List.getElem_toArray, List.map_ofFn, List.sum_ofFn, Function.comp_apply, mass]
  by_cases h : i < ws.length
  · have eq (j : Fin ws.length) : j.val = i ↔ j = ⟨i,h⟩ := by simp [Fin.ext_iff]
    simp [eq, h]
  · have ne (j : Fin ws.length) : j.val ≠ i := fun e => h (e ▸ j.isLt)
    simp [ne, List.getElem?_eq_none (le_of_not_gt h)]

theorem length (ws : List ℕ) : (build ws).length = ws.length := (built ws).1
theorem fits (ws : List ℕ) : ∀ c ∈ build ws, c.cut ≤ ws.sum := (built ws).2.1

def Column.choose (c : Column n) (r : ℕ) := if r < c.cut then c.lo.val else c.hi.val

def pick (cs : List (Column n)) (ticket : ℕ) : ℕ :=
  (cs[ticket % cs.length]?.map fun c => c.choose (ticket / cs.length)).getD 0

private theorem count (c : Column n) (i : ℕ) (h : c.cut ≤ w) :
    (∑ r : Fin w, if c.choose r.val = i then 1 else 0 : ℕ) = portion w i c := by
  rw [Fin.sum_univ_eq_sum_range (fun r => if c.choose r = i then 1 else 0)]
  conv_lhs => arg 1; arg 1; rw [← Nat.add_sub_of_le h]
  rw [Finset.sum_range_add]
  have first : (∑ r ∈ Finset.range c.cut, if c.choose r = i then 1 else 0 : ℕ) =
      ∑ _ ∈ Finset.range c.cut, (if c.lo.val = i then 1 else 0 : ℕ) :=
    Finset.sum_congr rfl fun r hr => by simp [Column.choose, Finset.mem_range.mp hr]
  rw [first]
  simp [Column.choose, portion]

theorem point {A : Type} [Fintype A] (f : A → ℕ) (i : ℕ) :
    pushforward f (flat A) i =
      (↑(∑ a, if f a = i then 1 else 0 : ℕ) : ℝ≥0∞) / Fintype.card A := by
  rw [pushforward, Weight.bind_apply, tsum_fintype, div_eq_mul_inv, Nat.cast_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : f a = i <;> simp [flat, Weight.pure_apply, h, Ne.symm]

theorem law (ws : List ℕ) (pos : 0 < ws.length) (i : ℕ) :
    pushforward (fun r : Fin (ws.sum * ws.length) => pick (build ws) r) (flat _) i =
      (↑(ws[i]?.getD 0) : ℝ≥0∞) / ws.sum := by
  let f (z : Fin ws.sum × Fin ws.length) :=
    ((build ws).get ⟨z.2, by rw [length]; exact z.2.isLt⟩).choose z.1
  have split : Draws (fun r : Fin (ws.sum * ws.length) => pick (build ws) r) f := by
    refine Draws.of_equiv (finProdFinEquiv.symm.trans (Equiv.prodPUnit _).symm) (fun r => ?_)
    have lt := Nat.mod_lt r.val pos
    simp [pick, length, lt]
    rfl
  rw [split.sound, point, Fintype.sum_prod_type, Finset.sum_comm]
  have counts (cs : List (Column ws.length)) (len : cs.length = ws.length)
      (ok : ∀ c ∈ cs, c.cut ≤ ws.sum) :
      (∑ j : Fin ws.length, ∑ r : Fin ws.sum,
        if (cs.get ⟨j, by omega⟩).choose r = i then 1 else 0 : ℕ) =
        (cs.map (portion ws.sum i)).sum := by
    conv_rhs => rw [← List.ofFn_get cs, List.map_ofFn, List.sum_ofFn]
    refine Fintype.sum_equiv (finCongr len.symm) _ _ fun j => ?_
    exact count _ i (ok _ (List.get_mem ..))
  rw [counts (build ws) (length ws) (fits ws), (built ws).2.2 i, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Nat.cast_mul, Nat.cast_mul]
  exact ENNReal.mul_div_mul_right _ _ (by exact_mod_cast pos.ne') (by simp)

end Kuno.Alias

/-!
## Executing the lookup

Exact alias sampling with a single bounded draw. The header stores the
column count. Each triple stores the cutoff and its two output labels.
-/

namespace Kuno.Alias
open Lang Lang.Programs Lang.Programs.Weighted Logic

open scoped Kuno.Lang.Slots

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

/-!
## Compiled sampler and alternative tables

A checked alias table supports per-tape machine replay. With independent
refill the returned index has precisely the requested normalized law.
-/

namespace Kuno.Alias
open Lang Lang.Programs Lang.Programs.Weighted Logic RelOL RelOL.Prob Compiler Schedule
open scoped ENNReal

noncomputable def target (ws : List ℕ) : Weight ℕ :=
  fun i => (↑(ws[i]?.getD 0) : ℝ≥0∞) / ws.sum

theorem fresh (ws : List ℕ) (ok : admissible ws) :
    pushforward Result.control (freshLaw kernel.body (store ws)) =
      pushforward (fun i => tag (some i)) (target ws) := by
  have h : target ws = pushforward (fun r : Fin (ws.sum * ws.length) =>
      pick (build ws) r) (flat _) := (funext (law ws (Nat.pos_of_mul_pos_left ok.1))).symm
  rw [h, pushforward_pushforward]
  exact fresh_lookup ok.1 ok.2.1 (execute ok)

/-- The same prepared table and compiled schedule realize the finite scan
and the fresh index law. The fresh client hides the cursor. -/
theorem compiled {ws : List ℕ} (a : Artifact kernel) (ok : admissible ws) :
    (∀ xs : Tape 64, ∃ t, Exec kernel.body { store := store ws, tape := xs } t ∧
      t.result = answer (encode (build ws)) (ws.sum * ws.length) (pick (build ws)) xs ∧
      ∀ (name : String) [Kraken.WellFormedLayout (a.scratchCode name)]
        (e : Env weightedSig), Input e kernel { store := store ws, tape := xs } →
        CallSpec (a.scratchCode name) (some name) e.ra (fun m => m = e.entry)
          (fun _ m => Final e t m true ∧ decode e m = some t.result)
          (by simp [Artifact.scratchCode, compileWith, Kraken.Program.labels, mark])) ∧
    pushforward Result.control (freshLaw kernel.body (store ws)) =
      pushforward (fun i => tag (some i)) (target ws) := by
  refine ⟨fun xs => ?_, fresh ws ok⟩
  obtain ⟨t,run,eq⟩ := execute ok xs
  exact ⟨t, run, eq, fun name _ _ init =>
    a.scratch_correct name (by unfold TagsFit; decide) init run⟩

open Speculative

/-- Prefix mass for the first k labels. Zero-weight rows give equal boundaries. -/
def prefixMass (ws : List ℕ) := excess (fun i => ws[i]?.getD 0) (fun _ => 0)

private theorem sum_eq (ws : List ℕ) : prefixMass ws ws.length = ws.sum := by
  simp only [prefixMass, Speculative.excess, Nat.sub_zero]
  rw [← Fin.sum_univ_eq_sum_range, ← List.sum_ofFn]
  simp [List.ofFn_getElem]

/-- Search, compact inverse and alias tables all have the same fresh index
law when the caller supplies the corresponding CDF and a checked factor.
Only the prefix array omits its final boundary. -/
theorem alternatives {ws : List ℕ} (ok : admissible ws) {a : Table} {m d : ℕ}
    (h : Blocks a m d) (prod : ws.sum = m * d) (size : a.size + 1 = ws.length)
    (prefixes : ∀ i (hi : i < a.size), a[i].toNat = prefixMass ws (i + 1)) :
    let result := pushforward Result.control (freshLaw kernel.body (store ws))
    pushforward Result.control (freshLaw weighted.body (input a (m * d))) = result ∧
    pushforward Result.control (freshLaw Tuned.inverse.body (input (compact a m d) m)) =
      result := by
  let q := fun i : ℕ => ws[i]?.getD 0
  let f := select q (fun _ => 0) ws.length
  have sum : excess q (fun _ => 0) ws.length = m * d := (sum_eq ws).trans prod
  have valid : Weighted.Valid false a (m * d) f := by
    refine ⟨h.source.pos, h.fits, h.size, fun j hj => ?_⟩
    obtain ⟨lt, lo, hi⟩ := select_interval (hj.trans_eq sum.symm)
    change Cut a j (f j)
    refine ⟨h.size, ?_, ?_⟩
    · change f j < ws.length at lt
      omega
    intro k hk
    refine ⟨a[k], Array.getElem?_eq_getElem hk, ?_⟩
    rw [prefixes k hk]
    constructor
    · intro before
      exact le_of_not_gt fun after =>
        before.not_ge ((excess_mono q (fun _ => 0) after).trans lo)
    · intro le
      exact hi.trans_le (excess_mono q (fun _ => 0) (Nat.succ_le_succ le))
  have eq : pushforward (fun j : Fin (m * d) => f j) (flat _) = target ws := by
    funext i
    rw [point, Fintype.card_fin, target, prod]
    congr 2
    rw [Fin.sum_univ_eq_sum_range (fun j => if f j = i then 1 else 0)]
    by_cases inside : i < ws.length
    · have counts := select_count (p := q) (q := fun _ => 0) inside
      rw [sum, Nat.sub_zero] at counts
      exact counts
    · have miss (j) (hj : j ∈ Finset.range (m * d)) : f j ≠ i := by
        have lt : f j < ws.length :=
          (select_interval ((Finset.mem_range.mp hj).trans_eq sum.symm)).1
        omega
      rw [Finset.sum_eq_zero (fun j hj => ite_eq_right (miss j hj))]
      simp [List.getElem?_eq_none (le_of_not_gt inside)]
  have base := congrArg (pushforward (fun i => tag (some i))) eq
  rw [pushforward_pushforward] at base
  have left := (Weighted.fresh valid).trans (base.trans (fresh ws ok).symm)
  exact ⟨left, h.fresh.1.symm.trans left⟩

/-- Strict upper bound search omits the last boundary. -/
def cumulative (ws : List ℕ) : Table :=
  Array.ofFn fun i : Fin (ws.length - 1) => BitVec.ofNat 64 (prefixMass ws (i.val + 1))

theorem cumulative_law {ws : List ℕ} (ok : admissible ws) :
    pushforward Result.control (freshLaw weighted.body (input (cumulative ws) ws.sum)) =
      pushforward (fun i => tag (some i)) (target ws) := by
  have n := Nat.pos_of_mul_pos_left ok.1
  have fit := (Nat.le_mul_of_pos_right ws.sum n).trans_lt ok.2.1
  have size : (cumulative ws).size + 1 = ws.length := by
    simp [cumulative, Nat.sub_add_cancel n]
  have small := ok.2.2
  have le (i) (hi : i < (cumulative ws).size) : prefixMass ws (i + 1) ≤ ws.sum :=
    (excess_mono _ _ (by omega : i + 1 ≤ ws.length)).trans_eq (sum_eq ws)
  have row (i) (hi : i < (cumulative ws).size) :
      (cumulative ws)[i].toNat = prefixMass ws (i + 1) := by
    simp only [cumulative, Array.getElem_ofFn, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ((le i hi).trans_lt fit)]
  have blocks : Blocks (cumulative ws) ws.sum 1 := by
    refine ⟨Nat.pos_of_mul_pos_right ok.1, by decide, by simpa, by omega, ?_, ?_⟩
    · intro i j hi hj h
      rw [row i hi, row j hj]
      exact excess_mono _ _ (Nat.succ_le_succ h)
    · intro i hi
      rw [row i hi, Nat.mul_one]
      exact ⟨one_dvd _, le i hi⟩
  simpa only [Nat.mul_one, fresh ws ok] using
    (alternatives ok blocks (Nat.mul_one _).symm size row).1

/-- Adjust the boundary between two adjacent rows of unchanged combined mass. -/
def patch (a : Table) (i x : ℕ) : Table :=
  let before := if i = 0 then 0 else a[i - 1]?.getD 0
  a.setIfInBounds i (before + .ofNat 64 x)

private theorem next (ws : List ℕ) (j : ℕ) :
    prefixMass ws (j + 1) = prefixMass ws j + ws[j]?.getD 0 := by
  simp only [prefixMass, excess_succ, Nat.sub_zero]

/-- A local redistribution, including swapping the two weights, gives exactly
the rebuilt CDF and leaves the bounded draw arguments unchanged. -/
theorem patch_eq {xs ys : List ℕ} {i : ℕ}
    (size : xs.length = ys.length) (inside : i + 1 < xs.length)
    (same : ∀ j, j ≠ i → j ≠ i + 1 → xs[j]?.getD 0 = ys[j]?.getD 0)
    (pair : xs[i]?.getD 0 + xs[i + 1]?.getD 0 = ys[i]?.getD 0 + ys[i + 1]?.getD 0) :
    patch (cumulative xs) i (ys[i]?.getD 0) = cumulative ys ∧ xs.sum = ys.sum := by
  have stable (j : ℕ) (h : j ≠ i + 1) : prefixMass xs j = prefixMass ys j := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      cases j with
      | zero => simp [prefixMass, Speculative.excess]
      | succ j =>
        by_cases hit : j = i + 1
        · subst j
          rw [next, next xs, next ys, next ys, ih i (by omega) (by omega),
            Nat.add_assoc, Nat.add_assoc, pair]
        · rw [next, next, ih j (by omega) hit, same j (by omega) hit]
  have prior : (if i = 0 then 0 else (cumulative xs)[i - 1]?.getD 0) =
      BitVec.ofNat 64 (prefixMass ys i) := by
    cases i with
    | zero => simp [prefixMass, Speculative.excess]
    | succ k =>
      simp [cumulative, show k < xs.length - 1 by omega, stable (k + 1) (by omega)]
  constructor
  · apply Array.ext (by simp [patch, cumulative, size])
    intro j h _
    have hj : j < (cumulative xs).size := by simpa [patch] using h
    simp only [patch, prior]
    rw [Array.getElem_setIfInBounds hj]
    split
    · subst j
      simp only [cumulative, Array.getElem_ofFn, next ys, BitVec.ofNat_add]
    · rename_i ne
      simp only [cumulative, Array.getElem_ofFn, stable (j + 1) (by omega)]
  · rw [← sum_eq, ← sum_eq ys, ← size]
    exact stable _ (by omega)

end Kuno.Alias
