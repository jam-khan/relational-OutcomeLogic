import Kuno.Lang.UpperBound
import Kuno.Lang.Tuned
import Kuno.Logic.Bounded

/-!
# WeightedIndex and inverse tables

A single scan specification covers both executable entries. The prepared
tables can have different lengths and represent different ticket ranges.
-/

namespace Kuno.Lang.Programs.Weighted
open Logic RelOL RelOL.Prob
local macro:max "i%" n:num : term => `(⟨$n, by decide⟩)
local macro:max "v%" n:num : term => `(Expr.slot i%$n)

private abbrev S := State 64 weightedSig
private abbrev M := 2 ^ 64
abbrev Table := Array (Word 64)

def entry (fast : Bool) : Entry 64 weightedSig := if fast then Tuned.inverse else weighted

/-- The CDF and inverse must represent the specified labels on every
in-range ticket, including boundaries adjacent to zero-mass rows. -/
structure Valid (fast : Bool) (a : Table) (n : ℕ) (f : ℕ → ℕ) : Prop where
  pos : 0 < n
  fit : n < 2 ^ 64
  size : a.size < 2 ^ 64
  row : ∀ i < n, if fast then a[i]? = some (.ofNat 64 (f i)) ∧ f i < 2 ^ 64
    else Cut a i (f i)

def input (a : Table) (n : ℕ) : Store 64 weightedSig :=
  { slot := #v[.ofNat 64 n, .ofNat 64 (M % n), 0, 0, 0, 0, 0], mem := #v[a] }

def tag : Option ℕ → Control 64
  | none => .need "Restart" []
  | some i => .done "Index" [.ofNat 64 i]

def reply (a : Table) (r : Answer) : Result 64 := ⟨tag r.1, #[a], r.2⟩

/-- A common factor divides the total m*d and every stored prefix. The
CDF omits its final total. Repeated entries represent zero-weight rows. -/
structure Blocks (a : Table) (m d : ℕ) : Prop where
  positive : 0 < m
  factor : 0 < d
  fits : m * d < 2 ^ 64
  size : a.size < 2 ^ 64
  sorted : ∀ i j (hi : i < a.size) (hj : j < a.size), i ≤ j → a[i].toNat ≤ a[j].toNat
  boundary : ∀ i (hi : i < a.size), d ∣ a[i].toNat ∧ a[i].toNat ≤ m * d

/-- Label of reduced ticket j. The end index is a valid result. -/
def label (a : Table) (d j : ℕ) := a.findIdx (fun v => decide (j < v.toNat / d))

/-- The compact inverse array contains m words instead of m*d. -/
def compact (a : Table) (m d : ℕ) : Table :=
  Array.ofFn fun j : Fin m => BitVec.ofNat 64 (label a d j)

variable {m d : ℕ} {a : Table}

theorem Blocks.source (h : Blocks a m d) :
    Valid false a (m * d) (fun i => label a d (i / d)) := by
  refine ⟨Nat.mul_pos h.positive h.factor, h.fits, h.size, fun i _ => ?_⟩
  change Cut a i (label a d (i / d))
  refine ⟨h.size, Array.findIdx_le_size, fun j hj => ⟨a[j], Array.getElem?_eq_getElem hj, ?_⟩⟩
  have test (r : ℕ) (hr : r < a.size) :
      i / d < a[r].toNat / d ↔ i < a[r].toNat := by
    rw [Nat.div_lt_iff_lt_mul h.factor, Nat.div_mul_cancel (h.boundary r hr).1]
  constructor
  · intro lt
    apply le_of_not_gt
    intro before
    exact (Bool.eq_false_iff.mp (Array.not_of_lt_findIdx before))
      (decide_eq_true ((test j hj).mpr lt))
  · intro le
    have inRange := le.trans_lt hj
    have yes := Array.findIdx_getElem (w := inRange)
    exact ((test _ inRange).mp (of_decide_eq_true yes)).trans_le (h.sorted _ j inRange hj le)

theorem Blocks.target (h : Blocks a m d) : Valid true (compact a m d) m (label a d) := by
  have fit := (Nat.le_mul_of_pos_right m h.factor).trans_lt h.fits
  refine ⟨h.positive, fit, by simpa [compact], fun i hi => ?_⟩
  exact And.intro (by simp [compact, hi]) (Array.findIdx_le_size.trans_lt h.size)

theorem Blocks.tickets (h : Blocks a m d) :
    Draws (fun i : Fin (m * d) => label a d (i.val / d)) (fun j : Fin m => label a d j) :=
  Draws.divide (f := fun i => label a d (i / d)) (g := label a d) h.factor (fun _ _ => rfl)

private def lookup (fast : Bool) : Stmt 64 weightedSig :=
  if fast then .seq (.op (.load i%4 i%0 v%2)) (done "Index" [v%4])
  else .seq (upperBound i%0 v%2 i%3 i%4 i%5 i%6) (done "Index" [v%3])

variable {fast : Bool} {n i : ℕ} {f : ℕ → ℕ} {s : S}

private theorem found (ok : Valid fast a n f) (hi : i < n)
    (live : s.store.control = .running) (mem : s.store.mem = #v[a])
    (ticket : s.store.slot[2].toNat = i) :
    ∃ t, Exec (lookup fast) s t ∧ t.result = reply a (some (f i), s.cursor) := by
  have row := ok.row i hi
  cases fast with
  | true =>
    simp only [ite_true] at row
    have get : s.store.mem[0][i]? = some (.ofNat 64 (f i)) := by rw [mem]; exact row.1
    refine ⟨_, .seq (.op ..) (.op ..), ?_⟩
    have saved : s.store.mem.toArray = #[a] := by rw [mem]
    simp [State.perform, State.active, live, State.result, Op.eval, Expr.eval, Store.put,
      ticket, get, reply, tag, saved]
  | false =>
    have cut : Cut s.store.mem[0] i (f i) := by rw [mem]; exact row
    obtain ⟨z, run, running, same, used, out⟩ :=
      Cut.execute (g := weightedSig) (a := i%0) (s := s) cut live ticket
    refine ⟨_, .seq run (.op ..), ?_⟩
    have word := congrArg (BitVec.ofNat 64) out
    simp [State.perform, State.active, running, State.result, Op.eval, Expr.eval,
      reply, tag, used, same, mem, ← word]
    rfl

private def step : Stmt 64 weightedSig :=
  .seq (.read i%2 "Restart" []) (.op (.mulWide i%2 i%3 v%2 v%0))

private def reject : Test 64 weightedSig := .lt v%3 v%1
private def advance (s : S) :=
  (s.read i%2 "Restart" []).perform (.mulWide i%2 i%3 v%2 v%0)

/-- Draw a bounded ticket into slot 2 and interpret it using a prepared table. -/
def withTicket (post : Stmt 64 weightedSig) :=
  Stmt.seq (.seq step (.loop reject step)) post

private theorem more {post : Stmt 64 weightedSig} {t : S} (again : reject.holds (advance s) = true)
    (tail : Exec (withTicket post) (advance s) t) : Exec (withTicket post) s t := by
  cases tail with
  | seq first rest =>
    cases first with
    | seq one loop =>
      exact .seq (.seq (.seq (.read ..) (.op ..)) (.step again one loop)) rest

structure Ready (a : Table) (n : ℕ) (s : S) : Prop where
  live : s.store.control = .running
  mem : s.store.mem = #v[a]
  total : s.store.slot[0].toNat = n
  cut : s.store.slot[1].toNat = M % n

theorem runLookup (post : Stmt 64 weightedSig) (pos : 0 < n) (fit : n < M)
    (hit : ∀ {i} {z : S}, i < n → z.store.control = .running → z.store.mem = #v[a] →
      z.store.slot[2].toNat = i →
      ∃ t, Exec post z t ∧ t.result = reply a (some (f i), z.cursor))
    (r : Ready a n s) :
    ∃ t, Exec (withTicket post) s t ∧ t.result = reply a (scanned n f s.cursor s.tape) := by
  generalize he : s.tape = xs
  induction xs generalizing s with
  | nil =>
    have stop : (advance s).active = false := by
      simp [advance, State.read, State.active, r.live, he, State.perform]
    have tail : Exec post (advance s) (advance s) := by
      apply exec_of_tape_sem
      rw [sem_stopped .tape _ _ stop]
      simp
    refine ⟨_, .seq (.seq (.seq (.read ..) (.op ..)) (.stop ?_)) tail, ?_⟩
    · exact congrArg (fun b => b && reject.eval (advance s).store) stop
    · simp [advance, State.read, State.active, r.live, he, State.perform, State.result,
        r.mem, reply, tag, scanned, scan]
  | cons x xs ih =>
    have ready : Ready a n (advance s) ∧ (advance s).tape = xs ∧
        (advance s).cursor = s.cursor + 1 := by
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
        simp [advance, State.read, State.active, State.fill, State.perform, Op.eval,
          Store.put, r.live, r.mem, r.total, r.cut, he]
      rfl
    obtain ⟨next, tape, used⟩ := ready
    have guard : reject.holds (advance s) = true ↔ x.val * n % M < M % n := by
      simp [reject, Test.holds, Test.eval, Expr.eval, BitVec.ult_iff_lt, BitVec.lt_def,
        advance, State.read, State.fill, State.perform, State.active, r.live, r.total,
        r.cut, he, Op.eval, Store.put, M]
    by_cases retry : x.val * n % M < M % n
    · obtain ⟨z, tail, eq⟩ := ih next tape
      refine ⟨z, more (guard.mpr retry) tail, ?_⟩
      simp only [eq, used, scanned, scan, trial, ite_eq_left retry]
    · have lt := high_lt x.isLt pos
      have ticket : (advance s).store.slot[2].toNat = x.val * n / M := by
        simpa [advance, State.read, State.fill, State.perform, State.active, r.live, r.total,
          he, Op.eval, Expr.eval, Store.put, M] using lt.trans fit
      obtain ⟨z, tail, eq⟩ := hit lt next.live next.mem ticket
      refine ⟨z, .seq (.seq (.seq (.read ..) (.op ..))
        (.stop (Bool.eq_false_iff.mpr (mt guard.mp retry)))) tail, ?_⟩
      simp only [eq, used, scanned, scan, trial, ite_eq_right retry, Option.map]

/-- Every finite call, including an exhausted one, implements the same scan
followed by its own table interpretation. -/
theorem execute (ok : Valid fast a n f) (xs : Tape 64) :
    ∃ t, Exec (entry fast).body { store := input a n, tape := xs } t ∧
      t.result = reply a (scanned n f 0 xs) := by
  have eq : (entry fast).body = withTicket (lookup fast) := by cases fast <;> rfl
  rw [eq]
  exact runLookup (s := { store := input a n, tape := xs }) (lookup fast) ok.pos ok.fit
    (fun h => found ok h)
    ⟨rfl, rfl, Nat.mod_eq_of_lt ok.fit, Nat.mod_eq_of_lt ((Nat.mod_lt _ ok.pos).trans ok.fit)⟩

end Kuno.Lang.Programs.Weighted
