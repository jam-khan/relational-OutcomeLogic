import Kuno.Samplers.Weighted.Cumulative
import Kuno.Scheduling.Word

/-! # Weighted sampling with cumulative and inverse tables -/

/-!
## Lookup and execution

A single scan specification covers both executable entries. The prepared
tables can have different lengths and represent different ticket ranges.
-/

namespace Kuno.Lang.Programs.Weighted
open Logic RelOL RelOL.Prob
open scoped Kuno.Lang.Slots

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

/-!
## Table compression and compiled laws

A finite call exposes the index, refill request and exact cursor. A fresh
call here exposes only the index. The tables are private implementation data.
-/

namespace Kuno.Lang.Programs.Weighted
open Logic Compiler RelOL RelOL.Prob
open scoped ENNReal

variable {fast : Bool} {a b : Table} {n m d : ℕ} {f g : ℕ → ℕ}

def observe (r : Result 64) := (r.control, r.cursor)

def answer (a : Table) (n : ℕ) (f : ℕ → ℕ) (xs : Tape 64) :=
  reply a (scanned n f 0 xs)

/-- Behavior of each backend on every tape, independently of the size of
the source table or the number of retries. -/
theorem implementation (ok : Valid fast a n f) (xs : Tape 64) :
    Implements (entry fast) { store := input a n, tape := xs } (answer a n f xs) := by
  obtain ⟨t, run, eq⟩ := execute ok xs
  rw [answer, ← eq]
  exact implements_of_exec (entry fast) (by unfold TagsFit; decide) run

/-- Apply any ticket rewrite that keeps the rejection mass. Ordered inverse
tables, compressed runs and permutations are all special cases. -/
theorem compiled_of_law (src : Valid false a n f) (dst : Valid true b m g)
    (law : pushforward (fun i : Fin n => f i) (flat _) =
      pushforward (fun j : Fin m => g j) (flat _))
    (sync : 2 ^ 64 % n = 2 ^ 64 % m) :
    (∀ xs, Implements weighted { store := input a n, tape := xs } (answer a n f xs) ∧
      Implements Tuned.inverse { store := input b m, tape := xs } (answer b m g xs)) ∧
    ∀ k, pushforward (observe ∘ answer a n f) (iid (uniform (2 ^ 64)) k) =
      pushforward (observe ∘ answer b m g) (iid (uniform (2 ^ 64)) k) := by
  refine ⟨fun xs => ⟨implementation src xs, implementation dst xs⟩, fun k => ?_⟩
  have eq := congrArg (pushforward (fun r : Answer => (tag r.1, r.2)))
    (bounded_of_law law src.pos dst.pos src.fit.le dst.fit.le sync 0 k)
  rw [pushforward_pushforward, pushforward_pushforward] at eq
  exact eq

/-- Specialization to a pRelOL certificate for the accepted tickets. -/
theorem compiled (src : Valid false a n f) (dst : Valid true b m g)
    (tickets : Draws (fun i : Fin n => f i) (fun j : Fin m => g j))
    (sync : 2 ^ 64 % n = 2 ^ 64 % m) :
    (∀ xs, Implements weighted { store := input a n, tape := xs } (answer a n f xs) ∧
      Implements Tuned.inverse { store := input b m, tape := xs } (answer b m g xs)) ∧
    ∀ k, pushforward (observe ∘ answer a n f) (iid (uniform (2 ^ 64)) k) =
      pushforward (observe ∘ answer b m g) (iid (uniform (2 ^ 64)) k) :=
  compiled_of_law src dst tickets.sound sync

private theorem need_one (hn : 0 < n) (a : Table) (f : ℕ → ℕ) :
    pushforward (fun r => r.1.needs)
      (pushforward (observe ∘ answer a n f) (iid (uniform (2 ^ 64)) 1)) true =
      (↑(2 ^ 64 % n : ℕ) : ℝ≥0∞) / ↑(2 ^ 64 : ℕ) := by
  have pos : 0 < 2 ^ 64 := by decide
  have rate := tape_exhaustion pos hn 0 1
  rw [pow_one, retry_rate pos] at rate
  rw [← rate, pushforward_pushforward, tapeLaw, pushforward_apply, pushforward_apply]
  apply congrArg Weight.mass
  funext xs
  have miss (r : Option ℕ) : (tag (r.map f)).needs = true ↔ r = none := by
    cases r <;> simp [tag, Control.needs]
  simp only [Weight.restrict, Function.comp_apply, observe, answer, reply, scanned, miss]
  split_ifs <;> rfl

/-- Exposing exhaustion makes threshold equality necessary. A client
with just one word distinguishes every change in rejection mass. -/
theorem finite_iff (src : Valid false a n f) (dst : Valid true b m g)
    (tickets : Draws (fun i : Fin n => f i) (fun j : Fin m => g j)) :
    (∀ k, pushforward (observe ∘ answer a n f) (iid (uniform (2 ^ 64)) k) =
      pushforward (observe ∘ answer b m g) (iid (uniform (2 ^ 64)) k)) ↔
      2 ^ 64 % n = 2 ^ 64 % m := by
  refine ⟨?_, fun sync => (compiled src dst tickets sync).2⟩
  intro laws
  have eq := need_one src.pos a f
  rw [laws 1, need_one dst.pos] at eq
  have e := congrArg (fun x : ℝ≥0∞ => x * ↑(2 ^ 64 : ℕ)) eq
  simp only [ENNReal.div_mul_cancel (by norm_num : (↑(2 ^ 64 : ℕ) : ℝ≥0∞) ≠ 0) (by simp)] at e
  exact_mod_cast e.symm

/-- Lift a finite scan specification through independent refill. -/
theorem fresh_lookup {code : Stmt 64 weightedSig} (pos : 0 < n) (fit : n < 2 ^ 64)
    (run : ∀ xs, ∃ t, Exec code { store := input a n, tape := xs } t ∧
      t.result = reply a (scanned n f 0 xs)) :
    pushforward Result.control (freshLaw code (input a n)) =
      pushforward (fun i : Fin n => tag (some (f i))) (flat (Fin n)) := by
  rw [fresh_observed _ rfl Result.control Control.needs (fun _ => rfl) 0,
    ← bounded_limit pos fit.le (fun i => tag (some (f i))) 0]
  apply iSup_congr
  intro k
  rw [max_eq_right (Nat.zero_le k), finiteLaw_of_exec _ _ k _ run,
    pushforward_pushforward, bind_pushforward, tapeLaw, bind_pushforward]
  apply congrArg (Weight.bind _)
  funext xs
  simp only [scanned, reply]
  have filter (r : Option ℕ) :
      (if (tag (r.map f)).needs then 0 else Weight.pure (tag (r.map f))) =
        onHit (fun i => tag (some (f i))) r := by cases r <;> rfl
  exact filter _

/-- The actual Kuno entry with unlimited independent draws returns a
uniform ticket interpreted by its table. -/
theorem fresh (ok : Valid fast a n f) :
    pushforward Result.control (freshLaw (entry fast).body (input a n)) =
      pushforward (fun i : Fin n => tag (some (f i))) (flat (Fin n)) :=
  fresh_lookup ok.pos ok.fit (execute ok)

/-- No equality of rejection rates is needed when both the cursor and the
private table are hidden and independent refill is available. -/
theorem fresh_equivalent_of_law (src : Valid false a n f) (dst : Valid true b m g)
    (law : pushforward (fun i : Fin n => f i) (flat _) =
      pushforward (fun j : Fin m => g j) (flat _)) :
    pushforward Result.control (freshLaw weighted.body (input a n)) =
      pushforward Result.control (freshLaw Tuned.inverse.body (input b m)) := by
  have eq := congrArg (pushforward (fun i => tag (some i))) law
  rw [pushforward_pushforward, pushforward_pushforward] at eq
  exact (fresh src).trans (eq.trans (fresh dst).symm)

/-- Specialization to a pRelOL certificate for the accepted tickets. -/
theorem fresh_equivalent (src : Valid false a n f) (dst : Valid true b m g)
    (tickets : Draws (fun i : Fin n => f i) (fun j : Fin m => g j)) :
    pushforward Result.control (freshLaw weighted.body (input a n)) =
      pushforward Result.control (freshLaw Tuned.inverse.body (input b m)) :=
  fresh_equivalent_of_law src dst tickets.sound

/-- The expected number of words is exact for the source program. Normalization
is a separate conclusion so no divergence can masquerade as an improvement. -/
theorem fresh_cost (ok : Valid fast a n f) :
    Weight.IsProbability (freshLaw (entry fast).body (input a n)) ∧
    exitWords (freshLaw (entry fast).body (input a n)) =
      ((2 ^ 64 : ℕ) : ℝ≥0∞) / ↑(2 ^ 64 - 2 ^ 64 % n : ℕ) := by
  constructor
  · have : Nonempty (Fin n) := ⟨⟨0, ok.pos⟩⟩
    rw [Weight.IsProbability, ← mass_pushforward Result.control, fresh ok, mass_pushforward]
    exact flat_prob
  rw [exitWords, fresh_eq_iSup _ _ rfl, Weight.expectation_iSup _ (completed_mono _ _),
    ← cursor_limit ok.pos ok.fit.le]
  apply iSup_congr
  intro k
  have restrict (μ : Weight (Result 64)) :
      Weight.expectation (Weight.restrict μ fun r => r.control.needs = false)
        (fun r => (r.cursor : ℝ≥0∞)) =
      Weight.expectation μ (fun r => if r.control.needs then 0 else (r.cursor : ℝ≥0∞)) := by
    unfold Weight.expectation
    apply tsum_congr
    intro r
    cases h : r.control.needs <;> simp [Weight.restrict, h]
  rw [restrict, finiteLaw_of_exec _ _ k _ (execute ok), Weight.expectation_pushforward]
  apply congrArg (Weight.expectation _)
  funext xs
  have charges (r : Answer) :
      (if (tag (r.1.map f)).needs then (0 : ℝ≥0∞) else ↑r.2) = completedCursor r := by
    rcases r with ⟨_|i,j⟩ <;> rfl
  exact charges _

/-- A common multiplicity can be factored out for unlimited refill.
The cursor decreases strictly when the discarded interval shrinks. -/
theorem divide (src : Valid false a (m * d) f) (dst : Valid true b m g)
    (hd : 0 < d) (same : ∀ i < m * d, f i = g (i / d)) :
    pushforward Result.control (freshLaw weighted.body (input a (m * d))) =
      pushforward Result.control (freshLaw Tuned.inverse.body (input b m)) ∧
    exitWords (freshLaw Tuned.inverse.body (input b m)) ≤
      exitWords (freshLaw weighted.body (input a (m * d))) ∧
    (2 ^ 64 % m < 2 ^ 64 % (m * d) →
      exitWords (freshLaw Tuned.inverse.body (input b m)) <
        exitWords (freshLaw weighted.body (input a (m * d)))) := by
  refine ⟨fresh_equivalent src dst (Draws.divide hd same), ?_⟩
  change exitWords (freshLaw (entry true).body _) ≤ exitWords (freshLaw (entry false).body _) ∧
    (_ → exitWords (freshLaw (entry true).body _) < exitWords (freshLaw (entry false).body _))
  rw [(fresh_cost src).2, (fresh_cost dst).2]
  constructor
  · apply ENNReal.div_le_div_left
    apply Nat.cast_le.mpr
    have le : 2 ^ 64 % m ≤ 2 ^ 64 % (m * d) := by
      have e := Nat.mod_mod_of_dvd (2 ^ 64) (dvd_mul_right m d)
      exact e ▸ Nat.mod_le _ _
    omega
  · intro lt
    apply ENNReal.div_lt_div_left (by simp) (by simp)
    apply Nat.cast_lt.mpr
    have := (Nat.mod_lt (2 ^ 64) src.pos).trans src.fit
    omega

/-- A source CDF and a common factor suffice to certify a compact
replacement for fresh calls. Strict cost reduction needs a smaller threshold. -/
theorem Blocks.fresh (h : Blocks a m d) :
    pushforward Result.control (freshLaw weighted.body (input a (m * d))) =
      pushforward Result.control (freshLaw Tuned.inverse.body (input (compact a m d) m)) ∧
    exitWords (freshLaw Tuned.inverse.body (input (compact a m d) m)) ≤
      exitWords (freshLaw weighted.body (input a (m * d))) ∧
    (2 ^ 64 % m < 2 ^ 64 % (m * d) →
      exitWords (freshLaw Tuned.inverse.body (input (compact a m d) m)) <
        exitWords (freshLaw weighted.body (input a (m * d)))) :=
  divide h.source h.target h.factor (fun _ _ => rfl)

/-- With matching thresholds this same construction works for any finite
capacity and preserves both the status and the number of words consumed. -/
theorem Blocks.compiled (h : Blocks a m d) (sync : 2 ^ 64 % (m * d) = 2 ^ 64 % m) :
    let b := compact a m d
    let src := answer a (m * d) (fun i => label a d (i / d))
    let dst := answer b m (label a d)
    (∀ xs, Implements weighted { store := input a (m * d), tape := xs } (src xs) ∧
      Implements Tuned.inverse { store := input b m, tape := xs } (dst xs)) ∧
    ∀ k, pushforward (observe ∘ src) (iid (uniform (2 ^ 64)) k) =
      pushforward (observe ∘ dst) (iid (uniform (2 ^ 64)) k) :=
  Weighted.compiled h.source h.target h.tickets sync

end Kuno.Lang.Programs.Weighted

/-!
## Checking a compression schedule

Check a proposed table compression before constructing an inverse array.
The caller picks the factor and the number of array entries it can afford.
-/

namespace Kuno.Schedule.Weighted
open Lang Lang.Programs Lang.Programs.Weighted Compiler Logic

/-- Finite calls expose both the cursor and requests. A fresh call exposes
the final index and uses independent refill. Neither mode promises replay. -/
inductive Mode where
  | buffered | freshIndex
  deriving DecidableEq

structure Selection (a : Table) (total : ℕ) (mode : Mode) where
  count : ℕ
  factor : ℕ
  product : count * factor = total
  blocks : Blocks a count factor
  sync : mode = .buffered → 2 ^ 64 % total = 2 ^ 64 % count
  artifact : Artifact Tuned.inverse

private def Ordered (a : Table) :=
  ∀ i : Fin (a.size - 1), a[i.val].toNat ≤ a[i.val + 1].toNat

private theorem sorted {a : Table} (ok : Ordered a) (i j : ℕ)
    (hi : i < a.size) (hj : j < a.size) (le : i ≤ j) : a[i].toNat ≤ a[j].toNat := by
  induction j, le using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (ok ⟨j, by omega⟩)

/-- A convenient candidate. A smaller divisor may retain the retry rate
when the greatest common divisor changes it. -/
def common (a : Table) (total : ℕ) := a.foldl (fun g v => Nat.gcd g v.toNat) total

private def check (p : Prop) [Decidable p] (message : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error message

/-- Check the table in a linear pass. Build no inverse array on failure. -/
def select (a : Table) (total d limit : ℕ) (mode : Mode) (script : Script) :
    Except String (Selection a total mode) := do
  let m := total / d
  let ⟨valid⟩ ← check (0 < m ∧ 0 < d ∧ m * d = total ∧ total < 2 ^ 64 ∧ a.size < 2 ^ 64)
    "invalid total, factor or table size"
  if m > limit then throw "inverse table exceeds the entry limit"
  let ⟨sync⟩ ← check (mode = .buffered → 2 ^ 64 % total = 2 ^ 64 % m)
    "one-word buffers can distinguish these thresholds"
  let ⟨order⟩ ← check (∀ i : Fin (a.size - 1), a[i.val].toNat ≤ a[i.val + 1].toNat)
    "decreasing CDF"
  let ⟨rows⟩ ← check (∀ i : Fin a.size, d ∣ a[i.val].toNat ∧ a[i.val].toNat ≤ m * d)
    "prefix exceeds total or breaks the common factor"
  have blocks : Blocks a m d :=
    ⟨valid.1, valid.2.1, valid.2.2.1.trans_lt valid.2.2.2.1,
      valid.2.2.2.2, sorted order, fun i h => rows ⟨i,h⟩⟩
  return ⟨m, d, valid.2.2.1, blocks, sync, ← run Tuned.inverse script⟩

variable {a : Table} {n : ℕ} {mode : Mode}

/-- The prepared arguments and table for the selected implementation. -/
def Selection.store (p : Selection a n mode) := input (compact a p.count p.factor) p.count

/-- The selected schedule realizes the certified compact result on every tape. -/
theorem Selection.machine (p : Selection a n mode) (xs : Tape 64) :
    Implements p.artifact.entry { store := p.store, tape := xs }
      (answer (compact a p.count p.factor) p.count (label a p.factor) xs) := by
  obtain ⟨t, run, eq⟩ := execute p.blocks.target xs
  rw [answer, ← eq]
  exact implements_of_exec p.artifact.entry (by unfold TagsFit; decide)
    ((p.artifact.same _ _).mp run)

open RelOL RelOL.Prob

/-- Finite calls retain the status, output and cursor. -/
theorem Selection.buffered (p : Selection a n .buffered) (k : ℕ) :
    pushforward observe (finiteLaw weighted.body (input a n) k) =
      pushforward observe (finiteLaw p.artifact.entry.body p.store k) := by
  have sync : 2 ^ 64 % (p.count * p.factor) = 2 ^ 64 % p.count := by
    rw [p.product]
    exact p.sync rfl
  have eq := (p.blocks.compiled sync).2 k
  have left := finiteLaw_of_exec _ _ k _ (execute p.blocks.source)
  rw [p.product] at left
  rw [← p.artifact.same.finite]
  unfold Selection.store
  change pushforward observe (finiteLaw (entry false).body _ _) =
    pushforward observe (finiteLaw (entry true).body _ _)
  rw [left, finiteLaw_of_exec _ _ k _ (execute p.blocks.target),
    pushforward_pushforward, pushforward_pushforward]
  simpa only [Function.comp_def, answer, p.product] using eq

/-- Every selection is also safe for fresh draws with a private cursor.
A smaller threshold certifies a strict expected word reduction. -/
theorem Selection.fresh (p : Selection a n mode) :
    let src := freshLaw weighted.body (input a n)
    let dst := freshLaw p.artifact.entry.body p.store
    pushforward Result.control src = pushforward Result.control dst ∧
    exitWords dst ≤ exitWords src ∧
    (2 ^ 64 % p.count < 2 ^ 64 % n → exitWords dst < exitWords src) := by
  have kept : freshLaw Tuned.inverse.body p.store =
      freshLaw p.artifact.entry.body p.store := p.artifact.same.supply p.store .fresh
  dsimp only
  rw [← kept]
  simpa only [p.product, Selection.store] using p.blocks.fresh

end Kuno.Schedule.Weighted
