import Kuno.Samplers.Programs
import Kuno.Schedule
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Fintype

/-! # Reservoir sampling and Floyd’s algorithm -/

/-!
## Population, workspace and entry points

Known population size, one caller-owned output array. Floyd searches
only the initialized prefix. A collision uses the newly eligible position.
-/

namespace Kuno.Subset
open Lang Lang.Programs
open Expr (lit)
open scoped Kuno.Lang.Slots

abbrev sig : Shape :=
  { args := 1, slots := 6, buffers := [.rw], results := [("Sample", 1), ("Invalid", 0)],
    requests := [("More", 1)] }
abbrev Cmd := Stmt 64 sig
abbrev S := State 64 sig
abbrev M := 2 ^ 64
abbrev Data := List (Word 64)

namespace Code
def search : Cmd :=
  .loop (.lt (lit 0) v%4) (block [
    .op (.set i%4 (.sub v%4 (lit 1))),
    .op (.load i%5 i%0 v%4),
    .branch (.eq v%2 v%5)
      (.seq (.op (.set i%2 v%1)) (.op (.set i%4 (lit 0)))) (.op .skip)])

def pos : Expr 64 sig := .sub (.len i%0) (.sub v%0 v%1)
def commit (f : Bool) : Cmd :=
  if f then
    block [.op (.set i%3 pos), .op (.set i%4 v%3), search, .op (.store i%0 v%3 v%2)]
  else .branch (.lt v%2 (.len i%0)) (.op (.store i%0 v%2 v%1)) (.op .skip)

def ticket : Cmd := downscale (.add v%1 (lit 1)) i%2 i%3 i%4 i%5 "More" [v%1]
def inc : Cmd := .op (.set i%1 (.add v%1 (lit 1)))
def more : Test 64 sig := .lt v%1 v%0
def loop (f : Bool) : Cmd := .loop more (block [ticket, commit f, inc])
def start : Cmd := .op (.set i%1 (.sub v%0 (.len i%0)))
def init : Cmd := .loop (.lt v%1 (.len i%0)) (.seq (.op (.store i%0 v%1 v%1)) inc)
end Code

/-- Output length determines the sample size. No population-sized allocation. -/
def floyd : Entry 64 sig where
  body := .branch (.lt v%0 (.len i%0)) (done "Invalid" [])
    (block [Code.start, Code.loop true, done "Sample" [v%1]])
  checked := by rfl

def kernel (f : Bool) : Entry 64 sig := if f then floyd else Transfer.reservoir

structure Stage where
  i : Nat
  a : List Nat
  deriving Repr, DecidableEq

def initial (f : Bool) (n k : Nat) : Stage :=
  if f then ⟨n-k, []⟩ else ⟨k, List.range k⟩

def update (f : Bool) (s : Stage) (x : Nat) : Stage :=
  ⟨s.i+1, if f then s.a ++ [if x ∈ s.a then s.i else x] else s.a.set x s.i⟩

def step (f : Bool) (s : Stage) (w : Fin M) : Stage :=
  match trial M (s.i+1) w.val with
  | none => s
  | some x => update f s x

def feed (f : Bool) (n : Nat) (s : Stage) : Tape 64 → Stage × Nat
  | [] => (s,0)
  | w :: xs =>
    if s.i < n then
      let z := feed f n (step f s w) xs
      (z.1,z.2+1)
    else (s,0)

def word (x : Nat) := BitVec.ofNat 64 x

/-- Pending elements of the output still have their original caller values. -/
def pack (a : List Nat) (b : Data) := (a.map word ++ b.drop a.length).toArray

def input (n : Nat) (b : Data) : Store 64 sig :=
  { slot := #v[word n,0,0,0,0,0], mem := #v[b.toArray] }

def reply (n : Nat) (b : Data) (s : Stage) (c : Nat) : Result 64 :=
  ⟨if s.i < n then .need "More" [word s.i] else .done "Sample" [word s.i], #[pack s.a b], c⟩

def answer (f : Bool) (n : Nat) (b : Data) (xs : Tape 64) : Result 64 :=
  let z := feed f n (initial f n b.length) xs
  reply n b z.1 z.2

/-- Only low-product rejections cost extra words. A Floyd collision
uses its original draw. -/
def rejections (f : Bool) (n : Nat) (s : Stage) : Tape 64 → Nat
  | [] => 0
  | w :: xs =>
    if s.i < n then
      (if (trial M (s.i+1) w.val).isNone then 1 else 0) +
        rejections f n (step f s w) xs
    else 0

private theorem spent (f : Bool) {n : Nat} {s : Stage} (le : s.i ≤ n) (xs : Tape 64) :
    let z := feed f n s xs
    z.1.i ≤ n ∧ s.i + z.2 = z.1.i + rejections f n s xs := by
  induction xs generalizing s with
  | nil => simp [feed, rejections, le]
  | cons w xs ih =>
    by_cases h : s.i < n
    · simp only [feed, rejections, h, ite_true]
      have next : (step f s w).i ≤ n := by
        unfold step
        split
        · exact le
        · exact h
      obtain ⟨bound, eq⟩ := ih next
      refine ⟨bound, ?_⟩
      cases ht : trial M (s.i+1) w.val <;>
        simp [step, update, ht] at eq ⊢ <;> omega
    · simp [feed, rejections, h, le]

/-- Word cost of each completed call, including retries. -/
theorem cursor (f : Bool) {n : Nat} {b : Data} (le : b.length ≤ n) (xs : Tape 64)
    (done : (answer f n b xs).control = .done "Sample" [word n]) :
    (answer f n b xs).cursor = (if f then b.length else n - b.length) +
      rejections f n (initial f n b.length) xs := by
  have start : (initial f n b.length).i ≤ n := by cases f <;> simp [initial, le]
  obtain ⟨bound,eq⟩ := spent f start xs
  simp only [answer, reply] at done ⊢
  split at done
  · contradiction
  · have cost : (initial f n b.length).i + (if f then b.length else n - b.length) = n := by
      cases f <;> simp [initial, le, Nat.sub_add_cancel]
    omega

theorem stopped (f : Bool) (n : Nat) (s : Stage) (xs : Tape 64) (h : n ≤ s.i) :
    feed f n s xs = (s,0) := by cases xs <;> simp [feed, Nat.not_lt.mpr h]

/-- With n = 3 and k = 2, Floyd can emit [1,2], whereas replacing slot 0
of [0,1] emits [2,1]. Both arrays represent the same subset. -/
theorem order_example :
    (feed true 3 (initial true 3 2) [2^63,2^63]).1.a = [1,2] ∧
    (feed false 3 (initial false 3 2) [1]).1.a = [2,1] := by decide

/-- The same tape can give the same ordered rows with different cursors.
On its one-word prefix only the reservoir has finished. -/
theorem cursor_example :
    let x : Fin M := 2^63 - 1
    let b : Data := [0,0]
    answer false 3 b [x,1] = ⟨.done "Sample" [3], #[#[0,2]], 1⟩ ∧
    answer true 3 b [x,1] = ⟨.done "Sample" [3], #[#[0,2]], 2⟩ ∧
    (answer true 3 b [x]).control = .need "More" [2] := by decide

/-- The selected prefix fits the caller's output. Algorithm R fills it
initially. Floyd fills one additional slot at each accepted word. -/
structure Sized (f : Bool) (n k : Nat) (s : Stage) : Prop where
  le : s.i ≤ n
  quota : (if f then s.a.length + (n-s.i) else s.a.length) = k

theorem init_sized {n k : Nat} (f : Bool) (le : k ≤ n) : Sized f n k (initial f n k) := by
  cases f <;> constructor <;> simp [initial, le, Nat.sub_sub_self le]

theorem Sized.next {n k : Nat} {s : Stage} {f : Bool} (h : Sized f n k s)
    (lt : s.i < n) (x : Nat) : Sized f n k (update f s x) := by
  refine ⟨lt, ?_⟩
  rw [← h.quota]
  cases f <;> simp [update]
  omega

/-!
## A shared bounded draw

The common Algorithm R and Floyd draw. A rejection at population
size i+1 consumes a word and preserves the entire output buffer.
-/

structure Ready (n : Nat) (b : Data) (s : Stage) (t : S) : Prop where
  live : t.store.control = .running
  mem : t.store.mem = #v[pack s.a b]
  count : t.store.slot[0].toNat = n
  idx : t.store.slot[1].toNat = s.i

def target (f : Bool) (n : Nat) (b : Data) (s : Stage) (t : S) : Result 64 :=
  let v := feed f n s t.tape
  reply n b v.1 (t.cursor + v.2)

variable {s : Stage} {t u z : S} {n r j : ℕ} {b : Data} {f : Bool} {x : Fin M} {xs : Tape 64}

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
    simp [-Nat.reducePow, advance, bound, State.read, State.fill, State.perform, State.active,
      Op.eval,
      Expr.eval, Store.put, ok.live, ok.idx, ok.count, ok.mem, h,
      Nat.mod_eq_of_lt fit, Nat.mod_eq_of_lt hi, M]

private theorem setCut (fit : s.i + 1 < M) (pr : Product n b s t x xs u) :
    Product n b s t x xs (u.perform cutoff) ∧
      (u.perform cutoff).store.slot[5].toNat = M % (s.i + 1) := by
  have nz : u.store.slot[1] + 1#64 ≠ 0#64 := by
    intro eq
    have := congrArg BitVec.toNat eq
    simp [-Nat.reducePow, pr.idx, Nat.mod_eq_of_lt fit] at this
  have cut : (M - (s.i + 1)) % M % (s.i + 1) = M % (s.i + 1) := by
    rw [Nat.mod_eq_of_lt (by omega : M - (s.i + 1) < M)]
    have he := Nat.add_mod_right (M - (s.i + 1)) (s.i + 1)
    rw [Nat.sub_add_cancel fit.le] at he
    exact he.symm
  simp [-Nat.reducePow, M] at cut
  refine ⟨⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_⟩,?_⟩ <;>
    simp [-Nat.reducePow, cutoff, bound, State.perform, State.active, Op.eval, Expr.eval, Store.put,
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
      simp [-Nat.reducePow, slow, bound, Test.holds, State.active, Test.eval, Expr.eval,
        pr.live, pr.low,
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
  (z.active = false ∧ z.store.mem = #v[pack s.a b] ∧ z.result = target f n b s t) ∨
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
    refine ⟨_, .seq (.seq (.read ..) (.op ..)) (inert _ off), .inl ⟨off, ?_, ?_⟩⟩ <;>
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
      · exact .inl ⟨endp.1, endp.2.1, endp.2.2.trans same.symm⟩
      · exact .inr ⟨r,hr,live,code,by rw [he]; rw [pr.tape] at short; simp; omega,
          eq.trans same.symm⟩
    · rw [ite_eq_right bad] at same
      exact ⟨q, .seq (.seq (.read ..) (.op ..)) (run q (by simp [rest,bad])),
        .inr ⟨_,high_lt x.isLt (Nat.succ_pos s.i), pr.toReady, pr.rank,
          by simp [he, pr.tape], same.symm⟩⟩

/-!
## Detecting collisions

The search stops at the first collision, scanning the initialized
prefix backwards. Contents of the rest of the caller buffer are immaterial.
-/

theorem pack_size {a : List ℕ} (h : a.length ≤ b.length) : (pack a b).size = b.length := by
  simp [pack]
  omega

theorem pack_push {a : List ℕ} (h : a.length < b.length) (x : ℕ) :
    (pack a b).setIfInBounds a.length (word x) = pack (a ++ [x]) b := by
  apply Array.ext'
  simp only [Array.toList_setIfInBounds, pack, List.toList_toArray, List.map_append,
    List.length_append, List.length_cons, List.length_nil]
  rw [List.set_append_right _ _ (by simp)]
  rw [List.drop_eq_getElem_cons h]
  simp only [List.length_map, Nat.sub_self, List.set_cons_zero, List.map_singleton,
    List.append_assoc, List.singleton_append]

theorem pack_set {a : List ℕ} (h : j < a.length) (b : Data) (x : ℕ) :
    (pack a b).setIfInBounds j (word x) = pack (a.set j x) b := by
  apply Array.ext'
  simp only [Array.toList_setIfInBounds, pack, List.toList_toArray, List.map_set, List.length_set]
  rw [List.set_append_left _ _ (by simpa)]

theorem pack_get {a : List ℕ} (h : j < a.length) (b : Data) :
    (pack a b)[j]? = some (word a[j]) := by
  simp [pack, List.getElem?_append_left (show j < (a.map word).length by simpa), h]

theorem Ready.row (ok : Ready n b s t) : t.store.mem[0] = pack s.a b := by
  rw [ok.mem]
  rfl

def Fits (s : Stage) : Prop := ∀ x ∈ s.a, x < M

private structure Window (n : ℕ) (b : Data) (s : Stage) (r j : ℕ) (t : S) : Prop
    extends Ready n b s t where
  rank : t.store.slot[2].toNat = r
  out : t.store.slot[3].toNat = s.a.length
  left : t.store.slot[4].toNat = j

private def dec : Op 64 sig := .set i%4 (.sub v%4 (lit 1))
private def load : Op 64 sig := .load i%5 i%0 v%4
private def found : Test 64 sig := .eq v%2 v%5
private def look (t : S) := (t.perform dec).perform load
private def pick (t : S) := (t.perform (.set i%2 v%1)).perform (.set i%4 (lit 0))
private def remaining : Test 64 sig := .lt (lit 0) v%4

private theorem readBack (ok : Window n b s r (j + 1) t) (h : j < s.a.length) (fit : Fits s) :
    Window n b s r j (look t) ∧ (look t).store.slot[5].toNat = s.a[j] ∧
    (look t).tape = t.tape ∧ (look t).cursor = t.cursor := by
  have pos : 1#64 ≤ t.store.slot[4] := by simp [BitVec.le_def, ok.left]
  have lt := fit _ (List.getElem_mem h)
  refine ⟨⟨⟨?_,?_,?_,?_⟩,?_,?_,?_⟩,?_,?_,?_⟩ <;>
    simp only [look, State.perform, State.active, ok.live, BEq.rfl, ↓reduceIte, Op.eval, dec,
      Fin.reduceFinMk, Fin.isValue, BitVec.ofNat_eq_ofNat, Store.put, Fin.coe_ofNat_eq_mod,
      Nat.reduceMod, Expr.eval, load, List.length_cons, List.length_nil, Nat.reduceAdd,
      Fin.zero_eta, ok.row, Vector.getElem_set_self, BitVec.toNat_sub_of_le
      pos, ok.left, BitVec.toNat_ofNat, Nat.one_mod, add_tsub_cancel_right,
      pack_get h, word, Nat.mod_succ, Vector.eq_mk, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, Vector.getElem_set_ne, ok.count, OfNat.ofNat_ne_one, ok.idx,
      OfNat.ofNat_eq_ofNat, Nat.reduceEqDiff, ok.rank, Nat.succ_ne_self, ok.out,
      Nat.mod_eq_of_lt lt]
  rw [ok.mem]

private theorem remaining_iff (ok : Window n b s r j t) :
    remaining.holds t = true ↔ 0 < j := by
  simp [remaining, Test.holds, Test.eval, Expr.eval, State.active, ok.live,
    BitVec.ult_iff_lt, BitVec.lt_def, ok.left]

private theorem selected (ok : Window n b s r j t) :
    Window n b s s.i 0 (pick t) ∧ (pick t).tape = t.tape ∧ (pick t).cursor = t.cursor := by
  refine ⟨⟨⟨?_,?_,?_,?_⟩,?_,?_,?_⟩,?_,?_⟩ <;>
    simp [pick, State.perform, State.active, Op.eval, Expr.eval, Store.put, ok.live,
      ok.count, ok.idx, ok.out, ok.mem]

private theorem scanBack (fit : Fits s) (h : j ≤ s.a.length) (ok : Window n b s r j t) :
    ∃ z, Exec Code.search t z ∧
      Window n b s (if r ∈ s.a.take j then s.i else r) 0 z ∧
      z.tape = t.tape ∧ z.cursor = t.cursor := by
  induction j generalizing t with
  | zero =>
    exact ⟨t,.stop (Bool.eq_false_iff.mpr (mt (remaining_iff ok).mp (by simp))), by simpa, rfl,rfl⟩
  | succ j ih =>
    obtain ⟨next,value,ht,hc⟩ := readBack ok h fit
    have test : found.holds (look t) = true ↔ r = s.a[j] := by
      simp [found, Test.holds, State.active, next.live, Test.eval, Expr.eval, BitVec.toNat_eq,
        next.rank, value]
    have more := (remaining_iff ok).mpr (Nat.succ_pos j)
    rw [List.take_succ_eq_append_getElem h]
    by_cases hit : r = s.a[j]
    · obtain ⟨win,wt,wc⟩ := selected next
      have off := Bool.eq_false_iff.mpr (mt (remaining_iff win).mp (by simp))
      refine ⟨pick (look t), .step more (.seq (.op ..) (.seq (.op ..)
        (.yes (test.mpr hit) (.seq (.op ..) (.op ..))))) (.stop off), ?_,wt.trans ht,wc.trans hc⟩
      simpa only [List.mem_append, List.mem_singleton, hit, eq_self, or_true, or_false,
        ite_true, not_false_eq_true] using win
    · obtain ⟨z,run,win,wt,wc⟩ := ih (by omega) next
      have skip : Exec (.op .skip) (look t) (look t) := by
        simpa [State.perform, Op.eval] using Exec.op .skip (look t)
      refine ⟨z, .step more (.seq (.op ..) (.seq (.op ..)
        (.no (Bool.eq_false_iff.mpr (mt test.mp hit)) skip))) run, ?_,wt.trans ht,wc.trans hc⟩
      simpa only [List.mem_append, List.mem_singleton, hit, eq_self, or_true, or_false,
        ite_true, not_false_eq_true] using win
private def prepare (t : S) :=
  (t.perform (.set i%3 Code.pos)).perform (.set i%4 v%3)

private theorem prepared (ok : Ready n b s t) (h : Sized true n b.length s)
    (len : b.length < M) (rank : t.store.slot[2].toNat = r) :
    Window n b s r s.a.length (prepare t) ∧ (prepare t).tape = t.tape ∧
      (prepare t).cursor = t.cursor := by
  have cap : s.a.length + (n-s.i) = b.length := h.quota
  have size := pack_size (b := b) (a := s.a) (by omega)
  have le : t.store.slot[1] ≤ t.store.slot[0] := by
    rw [BitVec.le_def, ok.idx, ok.count]
    exact h.le
  have ge : t.store.slot[0] - t.store.slot[1] ≤ BitVec.ofNat 64 b.length := by
    simp [-Nat.reducePow, BitVec.le_def, BitVec.toNat_sub_of_le le, ok.idx, ok.count,
      Nat.mod_eq_of_lt len]
    omega
  have eq : (Code.pos.eval t.store).toNat = s.a.length := by
    simp [-Nat.reducePow, Code.pos, Expr.eval, ok.row, size, BitVec.toNat_sub_of_le ge,
      BitVec.toNat_sub_of_le le,
      ok.idx, ok.count, Nat.mod_eq_of_lt len]
    omega
  refine ⟨⟨⟨?_,?_,?_,?_⟩,?_,?_,?_⟩,?_,?_⟩ <;>
    simp [prepare, State.perform, State.active, Op.eval, Expr.eval, Store.put, ok.live,
      ok.idx, ok.count, ok.mem, rank, eq]

private def write (t : S) : S := t.perform (.store i%0 v%3 v%2)

private theorem written (ok : Window n b s r 0 t) (room : s.a.length < b.length) :
    Ready n b ⟨s.i,s.a ++ [r]⟩ (write t) ∧
      (write t).tape = t.tape ∧ (write t).cursor = t.cursor := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩ <;>
    simp only [write, State.perform, State.active, ok.live, BEq.rfl, ↓reduceIte, Op.eval,
      List.length_cons, List.length_nil, Nat.reduceAdd, Fin.zero_eta, Fin.isValue,
      List.get_eq_getElem, Fin.val_eq_zero, List.getElem_cons_zero, beq_iff_eq, reduceCtorEq,
      Expr.eval, ok.out, ok.row, pack_size room.le, room, asWord ok.rank, pack_push room,
      Vector.eq_mk, Vector.toArray_set, ok.count, ok.idx]
  rw [ok.mem]
  rfl

theorem floyd_commit (ok : Ready n b s t) (h : Sized true n b.length s)
    (len : b.length < M) (lt : s.i < n) (fit : Fits s) (rank : t.store.slot[2].toNat = r) :
    ∃ z, Exec (Code.commit true) t z ∧ Ready n b ⟨s.i,(update true s r).a⟩ z ∧
      z.tape = t.tape ∧ z.cursor = t.cursor := by
  have cap : s.a.length + (n-s.i) = b.length := h.quota
  obtain ⟨w,wt,wc⟩ := prepared ok h len rank
  obtain ⟨u,run,win,ut,uc⟩ := scanBack fit le_rfl w
  rw [List.take_length] at win
  obtain ⟨post,ht,hc⟩ := written win (by omega)
  exact ⟨_, .seq (.op ..) (.seq (.op ..) (.seq run (.op ..))), post,
    ht.trans (ut.trans wt), hc.trans (uc.trans wc)⟩

/-! ## Finite-tape execution -/

theorem writeAt (ok : Ready n b s t) (e : Expr 64 sig) (idx : (e.eval t.store).toNat = j)
    (lt : j < (pack s.a b).size) {a : List ℕ}
    (mem : (pack s.a b).setIfInBounds j (word s.i) = pack a b) :
    ∃ z, Exec (.op (.store i%0 e v%1)) t z ∧ Ready n b ⟨s.i,a⟩ z ∧
      z.tape = t.tape ∧ z.cursor = t.cursor := by
  refine ⟨_, .op .., ⟨?_,?_,?_,?_⟩,?_,?_⟩ <;>
    simp only [State.perform, State.active, ok.live, BEq.rfl, ↓reduceIte, Op.eval,
      List.length_cons, List.length_nil, Nat.reduceAdd, Fin.zero_eta, Fin.isValue,
      List.get_eq_getElem, Fin.val_eq_zero, List.getElem_cons_zero, beq_iff_eq, reduceCtorEq,
      idx, ok.row, lt, Expr.eval, asWord ok.idx, mem, Vector.eq_mk, Vector.toArray_set,
      ok.count]
  · rw [ok.mem]
    rfl
  · exact Nat.mod_eq_of_lt (by rw [← ok.idx]; exact t.store.slot[1].isLt)

private theorem reservoir_commit (ok : Ready n b s t) (h : Sized false n b.length s)
    (len : b.length < M) (rank : t.store.slot[2].toNat = r) :
    ∃ z, Exec (Code.commit false) t z ∧ Ready n b ⟨s.i,(update false s r).a⟩ z ∧
      z.tape = t.tape ∧ z.cursor = t.cursor := by
  have cap : s.a.length = b.length := h.quota
  have guard : (Test.lt v%2 (.len i%0) : Test 64 sig).holds t = true ↔ r < s.a.length := by
    simp [-Nat.reducePow, Test.holds, Test.eval, Expr.eval, State.active, ok.live, ok.row, rank,
      cap,
      pack_size cap.le, BitVec.ult_iff_lt, BitVec.lt_def, Nat.mod_eq_of_lt len]
  by_cases lt : r < s.a.length
  · obtain ⟨z,run,post,ht,hc⟩ := writeAt ok v%2 rank (by rw [pack_size cap.le, ← cap]; exact lt)
      (pack_set lt b s.i)
    exact ⟨z,.yes (guard.mpr lt) run,post,ht,hc⟩
  · refine ⟨t,.no (Bool.eq_false_iff.mpr (mt guard.mp lt)) ?_,?_,rfl,rfl⟩
    · simpa [State.perform, Op.eval] using Exec.op .skip t
    · simpa [update, List.set_eq_of_length_le (not_lt.mp lt)] using ok

theorem inc (ok : Ready n b s t) (fit : s.i + 1 < M) :
    ∃ z, Exec Code.inc t z ∧ Ready n b ⟨s.i + 1,s.a⟩ z ∧
      z.tape = t.tape ∧ z.cursor = t.cursor := by
  refine ⟨_, .op .., ⟨?_,?_,?_,?_⟩,?_,?_⟩ <;>
    simp [-Nat.reducePow, State.perform, State.active, Op.eval, Expr.eval, Store.put, ok.live,
      ok.mem, ok.count,
      ok.idx, Nat.mod_eq_of_lt fit]

private theorem init (len : b.length < M) {j : ℕ} {t : S} (le : j ≤ b.length)
    (ok : Ready n b ⟨j, List.range j⟩ t) :
    ∃ z, Exec Code.init t z ∧ Ready n b (initial false n b.length) z ∧
      z.tape = t.tape ∧ z.cursor = t.cursor := by
  have cap : (List.range j).length ≤ b.length := by simpa
  have guard : (Test.lt v%1 (.len i%0) : Test 64 sig).holds t = true ↔ j < b.length := by
    simp [-Nat.reducePow, Test.holds, Test.eval, State.active, Expr.eval, ok.live, ok.idx, ok.row,
      pack_size cap, BitVec.ult_iff_lt, BitVec.lt_def, Nat.mod_eq_of_lt len]
  by_cases lt : j < b.length
  · have push := pack_push (a := List.range j) (b := b) (by simpa) j
    rw [List.length_range, ← List.range_succ] at push
    obtain ⟨u,first,post,ut,uc⟩ := writeAt ok v%1 (j := j) ok.idx
      (by rw [pack_size cap]; exact lt) push
    obtain ⟨v,second,ready,vt,vc⟩ := inc post (by dsimp; omega)
    obtain ⟨z,rest,out,zt,zc⟩ := init len lt ready
    exact ⟨z,.step (guard.mpr lt) (.seq first second) rest, out,
      zt.trans (vt.trans ut), zc.trans (vc.trans uc)⟩
  · have eq := le_antisymm le (not_lt.mp lt)
    subst j
    exact ⟨t,.stop (Bool.eq_false_iff.mpr (mt guard.mp lt)),ok,rfl,rfl⟩
termination_by b.length - j

theorem fits_next (ok : Fits s) (f : Bool) (fit : s.i < M) (h : r < s.i + 1) :
    Fits (update f s r) := by
  intro x hx
  cases f
  · rcases List.mem_or_eq_of_mem_set hx with mem | eq
    · exact ok _ mem
    · exact eq ▸ fit
  · simp only [update, ite_true, List.mem_append, List.mem_singleton] at hx
    rcases hx with mem | eq
    · exact ok _ mem
    · split at eq <;> omega

private def program (f : Bool) : Cmd :=
  .seq (Code.loop f) (done "Sample" [v%1])

private theorem loop (le : b.length ≤ n) (fit : n < M) {s : Stage} {t : S}
    (ok : Ready n b s t) (sz : Sized f n b.length s) (good : Fits s) :
    ∃ z, Exec (program f) t z ∧ z.result = target f n b s t := by
  have guard : Code.more.holds t = true ↔ s.i < n := by
    simp [Code.more, Test.holds, Test.eval, State.active, Expr.eval, ok.live, ok.count,
      ok.idx, BitVec.ult_iff_lt, BitVec.lt_def]
  by_cases lt : s.i < n
  · obtain ⟨u,read,out⟩ := ticket f fit lt ok
    rcases out with ⟨off,_,eq⟩ | ⟨r,hr,post,rank,short,eq⟩
    · have off' : Code.more.holds u = false := by simp [Test.holds,off]
      exact ⟨u, .seq (.step (guard.mpr lt) (.seq read (inert _ off)) (.stop off'))
        (inert _ off), eq⟩
    · have commit : ∃ v, Exec (Code.commit f) u v ∧ Ready n b ⟨s.i,(update f s r).a⟩ v ∧
          v.tape = u.tape ∧ v.cursor = u.cursor := by
        cases f
        · exact reservoir_commit post sz (le.trans_lt fit) rank
        · exact floyd_commit post sz (le.trans_lt fit) lt good rank
      obtain ⟨v,write,p,vt,vc⟩ := commit
      obtain ⟨w,add,ready,wt,wc⟩ := inc p (by dsimp; omega)
      have tape := wt.trans vt
      have cursor := wc.trans vc
      obtain ⟨z,run,res⟩ := loop le fit (s := update f s r) ready (sz.next lt r)
        (fits_next good f (lt.trans fit) hr)
      cases run with
      | seq rest last =>
        refine ⟨z, .seq (.step (guard.mpr lt) (.seq read (.seq write add)) rest) last, ?_⟩
        exact res.trans ((show target f n b (update f s r) w = target f n b (update f s r) u
          by simp [target,tape,cursor]).trans eq)
  · refine ⟨_,.seq (.stop (Bool.eq_false_iff.mpr (mt guard.mp lt))) (.op ..),?_⟩
    simp [State.perform, State.result, State.active, Op.eval, Expr.eval, ok.live, ok.mem,
      asWord ok.idx, target, stopped _ _ _ _ (not_lt.mp lt), reply, lt]
termination_by t.tape.length
decreasing_by rw [tape]; exact short
private def prep (f : Bool) : Cmd :=
  if f then Code.start else .seq (.op (.set i%1 (lit 0))) Code.init

private theorem run_init (f : Bool) (fit : n < M) (le : b.length ≤ n) (xs : Tape 64) :
    ∃ z, Exec (prep f) {store := input n b, tape := xs} z ∧
      Ready n b (initial f n b.length) z ∧ z.tape = xs ∧ z.cursor = 0 := by
  have len := le.trans_lt fit
  cases f
  · have ok : Ready n b ⟨0, List.range 0⟩
        (({store := input n b, tape := xs} : S).perform (.set i%1 (lit 0))) := by
      exact ⟨rfl,rfl,Nat.mod_eq_of_lt fit,rfl⟩
    obtain ⟨z,run,ready,ht,hc⟩ := init len (Nat.zero_le _) ok
    exact ⟨z,.seq (.op ..) run,ready,ht,hc⟩
  · have h : BitVec.ofNat 64 b.length ≤ word n := by
      simpa [-Nat.reducePow, word, BitVec.le_def, Nat.mod_eq_of_lt len, Nat.mod_eq_of_lt fit]
    refine ⟨_, .op .., ⟨rfl,rfl,Nat.mod_eq_of_lt fit,?_⟩,rfl,rfl⟩
    change (word n - BitVec.ofNat 64 b.length).toNat = n - b.length
    rw [BitVec.toNat_sub_of_le h]
    simp [-Nat.reducePow, word, Nat.mod_eq_of_lt fit, Nat.mod_eq_of_lt len]

private def check : Test 64 sig := .lt v%0 (.len i%0)

private theorem join (no : check.holds t = false) (start : Exec (prep f) t u)
    (run : Exec (program f) u z) : Exec (kernel f).body t z := by
  cases f
  · change Exec (.seq _ _) t u at start
    cases start with
    | seq one two => exact .no no (.seq one (.seq two run))
  · exact .no no (.seq start run)

private theorem test_size (fit : n < M) (len : b.length < M) (xs : Tape 64) :
    check.holds {store := input n b, tape := xs} = true ↔ n < b.length := by
  simp [-Nat.reducePow, check, Test.holds, Test.eval, Expr.eval, State.active, input,
    BitVec.ult_iff_lt,
    BitVec.lt_def, word, Nat.mod_eq_of_lt fit, Nat.mod_eq_of_lt len]

theorem execute (f : Bool) (fit : n < M) (le : b.length ≤ n) (xs : Tape 64) :
    ∃ z, Exec (kernel f).body {store := input n b, tape := xs} z ∧
      z.result = answer f n b xs := by
  obtain ⟨t,start,ok,ht,hc⟩ := run_init f fit le xs
  have good : Fits (initial f n b.length) := by
    intro x hx
    cases f <;> simp [initial] at hx
    omega
  obtain ⟨z,run,res⟩ := loop le fit ok (init_sized f le) good
  have no := Bool.eq_false_iff.mpr (mt (test_size fit (le.trans_lt fit) xs).mp (not_lt.mpr le))
  exact ⟨z,join no start run,by simpa [target,ht,hc,answer] using res⟩

/-- Both reject k > n before consuming any tape or changing the buffer. -/
theorem invalid (f : Bool) (fit : n < M) (len : b.length < M) (lt : n < b.length)
    (xs : Tape 64) :
    ∃ z, Exec (kernel f).body {store := input n b, tape := xs} z ∧
      z.result = ⟨.done "Invalid" [], #[b.toArray], 0⟩ := by
  have yes := (test_size fit len xs).mpr lt
  cases f <;> exact ⟨_, .yes yes (.op ..), rfl⟩

end Kuno.Subset

/-!
## Uniform sets

A Floyd step adds a position and forgets which ticket produced it.
The inverse remembers a member of the answer. Algorithm R is the same
construction on the positions omitted by the reservoir.
-/

namespace Kuno.Subset
open RelOL RelOL.Prob Logic Finset
open scoped ENNReal
noncomputable section

abbrev Space (n k : ℕ) := ↥((range n).powersetCard k)

/-- Each size-k subset of the first n positions gets one equally weighted ticket. -/
def uniformSet (n k : ℕ) := pushforward (fun s : Space n k => s.val) (flat (Space n k))

variable {i n k : ℕ}

theorem probability (le : k ≤ n) : Weight.IsProbability (uniformSet n k) := by
  let : Nonempty (Space n k) :=
    ⟨⟨range k, mem_powersetCard.mpr ⟨range_mono le, card_range _⟩⟩⟩
  rw [Weight.IsProbability, uniformSet, mass_pushforward]
  exact flat_prob

/-- Every in-range k-set has mass one over n choose k. -/
theorem point (n k : ℕ) (s : Finset ℕ) :
    uniformSet n k s = if s ⊆ range n ∧ s.card = k then (n.choose k : ℝ≥0∞)⁻¹ else 0 := by
  classical
  rw [uniformSet, pushforward, Weight.bind_apply]
  split
  · rename_i h
    let a : Space n k := ⟨s, mem_powersetCard.mpr h⟩
    rw [tsum_eq_single a]
    · simp [a, flat, Space, Fintype.card_coe]
    · intro t ne
      have diff : s ≠ t.val := fun eq => ne (Subtype.ext eq.symm)
      simp [diff]
  · rename_i h
    have diff (t : Space n k) : s ≠ t.val := by
      rintro rfl
      exact h (mem_powersetCard.mp t.property)
    simp [diff]

def addOne (i : ℕ) (s : Finset ℕ) (x : ℕ) :=
  insert (if x ∈ s then i else x) s

def replaceOne (i : ℕ) (s : Finset ℕ) (x : ℕ) :=
  if x ∈ s then insert i (s.erase x) else s

private theorem valid (s : Space i k) : s.val ⊆ range i ∧ s.val.card = k :=
  mem_powersetCard.mp s.property

private theorem outside (s : Space i k) : i ∉ s.val :=
  fun h => (Nat.lt_irrefl _) (mem_range.mp ((valid s).1 h))

private abbrev Marked (i k : ℕ) := Σ t : Space (i+1) (k+1), ↥t.val

private def mark (z : Space i k × Fin (i + 1)) : Marked i k := by
  obtain ⟨s,x⟩ := z
  have fresh : (if x.val ∈ s.val then i else x.val) ∉ s.val := by
    split
    · exact outside s
    · assumption
  refine ⟨⟨addOne i s x, mem_powersetCard.mpr ⟨?_, ?_⟩⟩, ⟨x.val, ?_⟩⟩
  · apply insert_subset
    · split <;> simp [x.isLt]
    · exact (valid s).1.trans (range_mono (Nat.le_succ i))
  · rw [addOne, card_insert_of_notMem fresh, (valid s).2]
  · simp only [addOne, mem_insert]
    split <;> simp_all

private def unmark (z : Marked i k) : Space i k × Fin (i + 1) := by
  obtain ⟨t,x⟩ := z
  let j := if i ∈ t.val then i else x.val
  have hj : j ∈ t.val := by unfold j; split <;> first | assumption | exact x.property
  refine ⟨⟨t.val.erase j, mem_powersetCard.mpr ⟨?_, ?_⟩⟩,
    ⟨x.val, mem_range.mp ((valid t).1 x.property)⟩⟩
  · intro a ha
    obtain ⟨ne,mem⟩ := mem_erase.mp ha
    have := mem_range.mp ((valid t).1 mem)
    apply mem_range.mpr
    unfold j at ne
    split at ne
    · omega
    · have : a ≠ i := by rintro rfl; contradiction
      omega
  · rw [card_erase_of_mem hj, (valid t).2, Nat.add_sub_cancel]

private theorem marked_ext (u v : Marked i k) (h : u.1.val = v.1.val)
    (e : u.2.val = v.2.val) : u = v := by
  obtain ⟨t,x⟩ := u
  obtain ⟨s,y⟩ := v
  obtain rfl : t = s := Subtype.ext h
  obtain rfl : x = y := Subtype.ext e
  rfl

private def markEquiv (i k : ℕ) : Space i k × Fin (i + 1) ≃ Marked i k where
  toFun := mark
  invFun := unmark
  left_inv := by
    rintro ⟨s,x⟩
    refine Prod.ext (Subtype.ext ?_) rfl
    change (addOne i s x).erase (if i ∈ addOne i s x then i else x.val) = s.val
    by_cases h : x.val ∈ s.val
    · simp [addOne, h, outside s]
    · by_cases eq : i = x.val <;> simp [addOne, h, outside s, eq]
  right_inv := by
    rintro ⟨t,x⟩
    refine marked_ext _ _ ?_ rfl
    change addOne i (t.val.erase (if i ∈ t.val then i else x.val)) x.val = t.val
    by_cases h : i ∈ t.val
    · by_cases eq : x.val = i <;> simp [addOne, h, eq, x.property]
    · simp [addOne, h, x.property]

/-- Keep the marked member as a finite coordinate of fixed size. -/
def floydEquiv (i k : ℕ) : Space i k × Fin (i + 1) ≃ Space (i+1) (k+1) × Fin (k+1) :=
  (markEquiv i k).trans
    ((Equiv.sigmaCongrRight (β₁ := fun t : Space (i+1) (k+1) => ↥t.val)
      (fun t => (t.val.orderIsoOfFin (valid t).2).toEquiv.symm)).trans
        (Equiv.sigmaEquivProd _ _))

/-- Floyd's joint input is a uniform subset and an independent ticket.
The discarded coordinate picks a member of the new subset. -/
theorem floydTickets (i k : ℕ) :
    Draws (fun z : Space i k × Fin (i + 1) => addOne i z.1 z.2)
      (fun t : Space (i+1) (k+1) => t.val) := by
  exact Draws.of_equiv (floydEquiv i k) (fun _ => rfl)

def excluded (i : ℕ) (s : Finset ℕ) := range i \ s

theorem excluded_twice {s : Finset ℕ} (h : s ⊆ range i) : excluded i (excluded i s) = s := by
  ext x
  simp only [excluded, mem_sdiff]
  have : x ∈ s → x ∈ range i := fun hx => h hx
  tauto

private def flip {m : ℕ} (h : i - k = m) (s : Space i k) : Space i m :=
  ⟨excluded i s, mem_powersetCard.mpr ⟨sdiff_subset,
    by rw [excluded, card_sdiff_of_subset (valid s).1, card_range, (valid s).2, h]⟩⟩

/-- Complementing is a bijection even at either endpoint. -/
def complementEquiv (le : k ≤ i) : Space i k ≃ Space i (i-k) :=
  ⟨flip rfl, flip (by omega), fun s => Subtype.ext (excluded_twice (valid s).1),
    fun t => Subtype.ext (excluded_twice (valid t).1)⟩

/-- Complementing the uniform ticket preserves the distribution on the dual space. -/
theorem complementTickets (le : k ≤ i) :
    Draws (fun s : Space i k => excluded i s.val)
      (fun t : Space i (i-k) => t.val) := by
  exact Draws.of_equiv ((complementEquiv le).trans (Equiv.prodPUnit _).symm) (fun _ => rfl)

theorem complementLaw (le : k ≤ i) :
    pushforward (excluded i) (uniformSet i k) = uniformSet i (i-k) := by
  rw [uniformSet, pushforward_pushforward]
  exact (complementTickets le).sound

private theorem complementary (s : Space i k) (x : Fin (i + 1)) :
    replaceOne i (excluded i s.val) x = excluded (i+1) (addOne i s.val x) := by
  have hn := outside s
  have lt := x.isLt
  ext y
  simp only [replaceOne, addOne, excluded, mem_sdiff, mem_range, mem_insert]
  split_ifs <;> simp only [mem_insert, mem_erase, mem_sdiff, mem_range] <;> grind

variable {X : Type}

/-- One step, including collisions, through any continuation on sets. -/
theorem grow (i k : ℕ) (f : Finset ℕ → Weight X) :
    Weight.bind (uniformSet i k) (fun s =>
      Weight.bind (flat (Fin (i + 1))) fun x => f (addOne i s x)) =
    Weight.bind (uniformSet (i+1) (k+1)) f := by
  have h := congrArg (fun μ => Weight.bind μ f) (floydTickets i k).sound
  simpa only [uniformSet, bind_pushforward, flat_product] using h

/-- Distribution identities used by both recurrences. -/
structure SetLaws (X : Type) : Prop where
  grow : ∀ (i k : ℕ) (f : Finset ℕ → Weight X),
    Weight.bind (uniformSet i k) (fun s =>
      Weight.bind (flat (Fin (i + 1))) fun x => f (addOne i s x)) =
    Weight.bind (uniformSet (i+1) (k+1)) f
  complement : ∀ {i k : ℕ}, k ≤ i →
    pushforward (excluded i) (uniformSet i k) = uniformSet i (i-k)

theorem setLaws : SetLaws X := ⟨grow, complementLaw⟩

/-- A reservoir replaces a chosen member precisely when the dual Floyd
step adds that member to the omitted set. -/
theorem SetLaws.retain (laws : SetLaws X) (le : k ≤ i) (f : Finset ℕ → Weight X) :
    Weight.bind (uniformSet i k) (fun s =>
      Weight.bind (flat (Fin (i + 1))) fun x => f (replaceOne i s x)) =
    Weight.bind (uniformSet (i+1) k) f := by
  have before := laws.complement (show i-k ≤ i by omega)
  have after := laws.complement (show i-k+1 ≤ i+1 by omega)
  rw [show i - (i-k) = k by omega] at before
  rw [show i+1 - (i-k+1) = k by omega] at after
  rw [← before, ← after, bind_pushforward, bind_pushforward,
    ← laws.grow i (i-k) (fun t => f (excluded (i+1) t)), uniformSet, bind_pushforward,
    bind_pushforward]
  apply congrArg (Weight.bind _)
  funext s
  simp only [complementary]

/-- One reservoir step preserves uniformity under a continuation on sets. -/
theorem retain (le : k ≤ i) (f : Finset ℕ → Weight X) :
    Weight.bind (uniformSet i k) (fun s =>
      Weight.bind (flat (Fin (i + 1))) fun x => f (replaceOne i s x)) =
    Weight.bind (uniformSet (i+1) k) f :=
  setLaws.retain le f

end
end Kuno.Subset

/-!
## Reservoir slots and selected positions

Relabel the reservoir's physical slots by the positions they contain.
The continuation observes only the selected set.
-/

namespace Kuno.Subset
open RelOL RelOL.Prob Logic Finset
noncomputable section

structure Valid (s : Stage) : Prop where
  unique : s.a.Nodup
  small : ∀ x ∈ s.a, x < s.i

variable {s : Stage} {f : Bool} {j : ℕ}

theorem init_valid (f : Bool) (n k : ℕ) : Valid (initial f n k) := by
  cases f <;> constructor <;> simp [initial, List.nodup_range]

private theorem overwritten (ok : Valid s) (h : j < s.a.length) :
    (s.a.set j s.i).toFinset = insert s.i (s.a.toFinset.erase s.a[j]) := by
  ext x
  simp only [mem_insert, mem_erase, List.mem_toFinset, List.mem_iff_getElem]
  constructor
  · rintro ⟨i,hi,rfl⟩
    by_cases e : j = i
    · subst i; exact .inl (List.getElem_set_self hi)
    · rw [List.getElem_set_ne e hi]
      refine .inr ⟨?_,i,by simpa using hi,rfl⟩
      intro eq
      exact e (congrArg Fin.val (ok.unique.get_inj_iff.mp
        (show s.a.get ⟨j,h⟩ = s.a.get ⟨i,by simpa using hi⟩ from eq.symm)))
  · rintro (rfl | ⟨ne,i,hi,rfl⟩)
    · exact ⟨j,by simpa,List.getElem_set_self _⟩
    have e : j ≠ i := by rintro rfl; exact ne rfl
    exact ⟨i,by simpa,List.getElem_set_ne e _⟩

theorem Valid.next (ok : Valid s) (f : Bool) {x : ℕ} (h : x < s.i + 1) :
    Valid (update f s x) := by
  have fresh : s.i ∉ s.a := fun e => (Nat.lt_irrefl _) (ok.small _ e)
  cases f with
  | false =>
    constructor
    · change (s.a.set x s.i).Nodup
      by_cases lt : x < s.a.length
      · have card : (s.a.set x s.i).toFinset.card = (s.a.set x s.i).length := by
          rw [overwritten ok lt, card_insert_of_notMem (by simp [fresh]),
            card_erase_of_mem (by simp),
            List.toFinset_card_of_nodup ok.unique, List.length_set]
          omega
        exact (Multiset.toFinset_card_eq_card_iff_nodup
          (m := Multiset.ofList (s.a.set x s.i))).mp card
      · rw [List.set_eq_of_length_le (not_lt.mp lt)]
        exact ok.unique
    · intro y hy
      rcases List.mem_or_eq_of_mem_set hy with e | e
      · exact Nat.lt_succ_of_lt (ok.small y e)
      · exact e ▸ Nat.lt_succ_self _
  | true =>
    constructor
    · rw [update, ite_eq_left rfl, List.nodup_append]
      refine ⟨ok.unique, by simp, ?_⟩
      rintro y hy z mem rfl
      rw [List.mem_singleton] at mem
      split at mem <;> subst y <;> contradiction
    · intro y hy
      simp only [update, ite_eq_left, List.mem_append, List.mem_singleton] at hy
      change y < s.i + 1
      rcases hy with e | e
      · exact Nat.lt_succ_of_lt (ok.small _ e)
      · split at e <;> omega

/-- Slot j can be coupled to its current label. An out-of-range slot
corresponds to an unselected label and leaves the reservoir alone. -/
theorem slotRelabel (ok : Valid s) :
    ∃ p : Equiv.Perm (Fin (s.i + 1)), ∀ x : Fin (s.i + 1),
      (update false s x).a.toFinset = replaceOne s.i s.a.toFinset (p x) := by
  have sub : s.a.toFinset ⊆ range s.i := by
    intro x h
    exact mem_range.mpr (ok.small x (List.mem_toFinset.mp h))
  have le : s.a.length ≤ s.i := by
    simpa [List.toFinset_card_of_nodup ok.unique] using card_le_card sub
  let slot : Fin s.a.length → Fin (s.i + 1) := fun j => ⟨j,by omega⟩
  let label : Fin s.a.length → Fin (s.i + 1) := fun j =>
    ⟨s.a.get j, Nat.lt_succ_of_lt (ok.small _ (List.get_mem ..))⟩
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair slot label
    (fun _ _ h => Fin.ext (congrArg (@Fin.val (s.i+1)) h))
    (fun _ _ h => ok.unique.get_inj_iff.mp (congrArg Fin.val h))
  refine ⟨p, ?_⟩
  intro x
  change (s.a.set x s.i).toFinset = replaceOne s.i s.a.toFinset (p x)
  by_cases lt : x.val < s.a.length
  · have hx : (p x).val = s.a[x.val] := congrArg Fin.val (hp ⟨x,lt⟩)
    rw [overwritten ok lt, hx, replaceOne,
      ite_eq_left (List.mem_toFinset.mpr (List.getElem_mem lt))]
  · have miss : (p x).val ∉ s.a := by
      intro mem
      obtain ⟨j,hj⟩ := List.mem_iff_get.mp mem
      have eq := p.injective ((hp j).trans (Fin.ext hj))
      exact lt (eq ▸ j.isLt : x.val < s.a.length)
    rw [List.set_eq_of_length_le (not_lt.mp lt), replaceOne, ite_eq_right (by simpa)]

/-- Couple a physical slot with a label before observing the new set. -/
theorem slotTickets (ok : Valid s) :
    Draws (fun x : Fin (s.i + 1) => (update false s x).a.toFinset)
      (fun x : Fin (s.i + 1) => replaceOne s.i s.a.toFinset x) := by
  obtain ⟨p, hp⟩ := slotRelabel ok
  exact Draws.of_equiv (p.trans (Equiv.prodPUnit _).symm) hp

theorem append_set (s : Stage) (x : Fin (s.i + 1)) :
    (update true s x).a.toFinset = addOne s.i s.a.toFinset x := by
  change (s.a ++ [_]).toFinset = addOne s.i s.a.toFinset x
  ext y
  simp [addOne, or_comm]

def choose (f : Bool) := if f then addOne else replaceOne

theorem updateTickets (ok : Valid s) (f : Bool) :
    Draws (fun x : Fin (s.i + 1) => (update f s x).a.toFinset)
      (fun x : Fin (s.i + 1) => choose f s.i s.a.toFinset x) := by
  cases f
  · exact slotTickets ok
  · apply Draws.of_equiv (Equiv.prodPUnit (Fin (s.i + 1))).symm
    exact append_set s

/-- Connect the list implementation to the two set recurrences. -/
structure Laws : Prop extends SetLaws (Finset ℕ) where
  rows : ∀ {s : Stage}, Valid s → ∀ f : Bool,
    pushforward (fun x : Fin (s.i + 1) => (update f s x).a.toFinset) (flat _) =
    pushforward (fun x : Fin (s.i + 1) => choose f s.i s.a.toFinset x) (flat _)

theorem ticketLaws : Laws := ⟨setLaws, fun ok f => (updateTickets ok f).sound⟩

/-- Remaining steps on the set observation. The argument i is the number
of positions eligible before the next draw. -/
def ideal (f : Bool) : ℕ → ℕ → Finset ℕ → Weight (Finset ℕ)
  | _, 0, t => Weight.pure t
  | i, r+1, t => Weight.bind (flat (Fin (i+1))) fun x => ideal f (i+1) r (choose f i t x)

theorem SetLaws.propagate (laws : SetLaws (Finset ℕ)) (f : Bool) (i k r : ℕ) (le : k ≤ i) :
    Weight.bind (uniformSet i k) (ideal f i r) =
      uniformSet (i+r) (if f then k+r else k) := by
  induction r generalizing i k with
  | zero =>
    simp only [show ideal f i 0 = Weight.pure from rfl, Weight.bind_pure, Nat.add_zero, ite_self]
  | succ r ih =>
    cases f
    · simp only [ideal, choose, Bool.false_eq_true, ite_false, laws.retain le,
        ih (i+1) k (by omega)]
      rw [show i+1+r = i+(r+1) by omega]
    · simp only [ideal, choose, ite_true, laws.grow, ih (i+1) (k+1) (by omega)]
      rw [show i+1+r = i+(r+1) by omega, show k+1+r = k+(r+1) by omega]

theorem propagate (f : Bool) (i k r : ℕ) (le : k ≤ i) :
    Weight.bind (uniformSet i k) (ideal f i r) =
      uniformSet (i+r) (if f then k+r else k) :=
  setLaws.propagate f i k r le

theorem empty (n : ℕ) : uniformSet n 0 = Weight.pure ∅ := by
  let : Nonempty (Space n 0) := ⟨⟨∅, by simp⟩⟩
  have eq (s : Space n 0) : s.val = ∅ := card_eq_zero.mp (mem_powersetCard.mp s.property).2
  simp only [uniformSet, pushforward, eq]
  exact Weight.bind_const_of_isProbability _ flat_prob _

theorem SetLaws.full (laws : SetLaws (Finset ℕ)) (n : ℕ) :
    uniformSet n n = Weight.pure (range n) := by
  have h := laws.complement (Nat.zero_le n)
  rw [empty, pushforward_pure, Nat.sub_zero, excluded, sdiff_empty] at h
  exact h.symm

theorem full (n : ℕ) : uniformSet n n = Weight.pure (range n) :=
  (setLaws (X := Finset ℕ)).full n

/-- Different numbers of draws and different initial arrays yield the
same law for every valid sample size. -/
theorem SetLaws.ideal_uniform (laws : SetLaws (Finset ℕ)) (f : Bool) {n k : ℕ} (le : k ≤ n) :
    let s := initial f n k
    ideal f s.i (n-s.i) s.a.toFinset = uniformSet n k := by
  cases f
  · have h := laws.propagate false k k (n-k) le_rfl
    rw [laws.full, Weight.pure_bind, Nat.add_sub_of_le le] at h
    have hr : (List.range k).toFinset = range k := by ext; simp
    simpa [initial, hr] using h
  · have h := laws.propagate true (n-k) 0 k (Nat.zero_le _)
    rw [empty, Weight.pure_bind, Nat.sub_add_cancel le] at h
    simpa [initial, Nat.sub_sub_self le] using h

/-- Both initializations and loop lengths yield the same uniform set. -/
theorem ideal_uniform (f : Bool) {n k : ℕ} (le : k ≤ n) :
    let s := initial f n k
    ideal f s.i (n-s.i) s.a.toFinset = uniformSet n k :=
  setLaws.ideal_uniform f le

/-- Order is observable. A reservoir can output [2,1] with probability
one third. Neither of the two Floyd tickets can put 2 in the first slot. -/
theorem order_distinguishes :
    (update false (initial false 3 2) 0).a = [2,1] ∧
    ∀ (x : Fin 2) (y : Fin 3),
      (update true (update true (initial true 3 2) x) y).a ≠ [2,1] := by decide

end
end Kuno.Subset

/-!
## Unlimited refill

Lift the set laws to unbounded independent 64-bit refill. The
observation retains status and projects only the order of the array away.
-/

namespace Kuno.Subset
open RelOL RelOL.Prob Logic Lang
noncomputable section

abbrev Exit := Control 64 × Finset ℕ

/-- Keep the status, cursor and first k words of the data array. -/
def takeRows (k : ℕ) (out : Result 64) : Result 64 :=
  { out with memory := #[((out.memory[0]?.getD #[]).toList.take k).toArray] }

def observe (r : Result 64) : Exit :=
  (r.control, ((r.memory[0]?.getD #[]).toList.map BitVec.toNat).toFinset)

def complete (n : ℕ) (a : Finset ℕ) : Exit := (.done "Sample" [word n], a)

def delivered (y : Exit) : Weight Exit :=
  if y.1.needs then 0 else Weight.pure y

private def completed (n : ℕ) (b : Data) (s : Stage) : Weight Exit :=
  if s.i < n then 0 else Weight.pure (observe (reply n b s 0))

def segment (f : Bool) (n : ℕ) (b : Data) (s : Stage) (k : ℕ) : Weight Exit :=
  Weight.bind (iid (uniform M) k) fun xs => completed n b (feed f n s xs).1

def finish (f : Bool) (n : ℕ) (b : Data) (s : Stage) := ⨆ k, segment f n b s k

variable {s : Stage} {f : Bool} {n : ℕ} {b : Data}

private theorem closed (done : n ≤ s.i) (k : ℕ) :
    segment f n b s k = completed n b s := by
  simp only [segment, stopped f n s _ done]
  exact Weight.bind_const_of_isProbability _ (iid_probability (uniform_prob (by decide)) _) _

private theorem next (lt : s.i < n) (k : ℕ) :
    segment f n b s (k+1) = Weight.bind (uniform M) fun x => segment f n b (step f s x) k := by
  rw [segment, iid, Weight.bind_assoc]
  simp only [bind_pushforward, feed, ite_eq_left lt, segment]

private theorem mono (f : Bool) (n : ℕ) (b : Data) (s : Stage) : Monotone (segment f n b s) := by
  apply monotone_nat_of_le_succ
  intro k
  induction k generalizing s with
  | zero =>
    by_cases h : s.i < n
    · simp [segment, iid, feed, completed, h]
    · rw [closed (not_lt.mp h), closed (not_lt.mp h)]
  | succ k ih =>
    by_cases h : s.i < n
    · rw [next h, next h]
      exact Weight.bind_mono le_rfl (fun x => ih _)
    · rw [closed (not_lt.mp h), closed (not_lt.mp h)]

private theorem drawLaw (fit : n < M) (lt : s.i < n) :
    finish f n b s = Weight.bind (flat (Fin (s.i + 1))) fun j =>
      finish f n b (update f s j) := by
  let go := fun x : Option ℕ => x.elim s (update f s)
  apply retry_limit (Nat.succ_pos s.i) (lt.trans fit) (segment f n b) (mono f n b) go
  · intro k
    apply (iid_probability (uniform_prob (by decide : 0 < M)) k).isSubprob.bind
    intro xs
    unfold completed
    split
    · exact Weight.isSubprob_zero
    · exact (Weight.isProbability_pure _).isSubprob
  · intro k
    change segment f n b s (k+1) = _
    rw [next (s := s) lt, first, bind_pushforward]
    congr 1
    funext x
    simp only [step, go]
    split <;> rename_i h <;> rw [h] <;> rfl

private theorem final (fit : n < M) (ok : Valid s) (sz : Sized f n b.length s) (eq : s.i = n) :
    finish f n b s = Weight.pure (complete n s.a.toFinset) := by
  have len : s.a.length = b.length := by simpa [eq] using sz.quota
  have same : (s.a.map word).map BitVec.toNat = s.a := by
    rw [List.map_map]
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro x hx
    exact Nat.mod_eq_of_lt ((ok.small x hx).trans (eq ▸ fit : s.i < M))
  simp [finish, closed (le_of_eq eq.symm), completed, eq, complete, observe, reply, pack,
    len, same]

private theorem realize (laws : Laws) {s : Stage} (fit : n < M) (ok : Valid s)
    (sz : Sized f n b.length s) :
    finish f n b s = pushforward (complete n) (ideal f s.i (n-s.i) s.a.toFinset) := by
  by_cases lt : s.i < n
  · have rem : n - s.i = n - (s.i+1) + 1 := by omega
    rw [drawLaw fit lt, rem, ideal, pushforward_bind]
    let h := fun a => pushforward (complete n) (ideal f (s.i+1) (n-(s.i+1)) a)
    have matchRow := congrArg (fun μ => Weight.bind μ h) (laws.rows ok f)
    simp only [bind_pushforward] at matchRow
    refine Eq.trans ?_ matchRow
    apply congrArg (Weight.bind _)
    funext j
    exact realize laws fit (ok.next f j.isLt) (sz.next lt j)
  · have eq := le_antisymm sz.le (not_lt.mp lt)
    rw [final fit ok sz eq, eq, Nat.sub_self, ideal, pushforward_pure]
termination_by n - s.i
decreasing_by simp [update]; omega

/-- Average the exact finite answers, discarding requests only at the
limit. There is no conditioning on success on a short tape. -/
theorem Laws.limit (laws : Laws) (f : Bool) (fit : n < M) (le : b.length ≤ n) :
    (⨆ k, Weight.bind (pushforward (answer f n b) (iid (uniform M) k))
      (fun r => delivered (observe r))) = pushforward (complete n) (uniformSet n b.length) := by
  have law := realize laws fit (init_valid f n b.length) (init_sized f le) (b := b)
  rw [← laws.ideal_uniform f le, ← law, finish]
  apply iSup_congr
  intro k
  rw [bind_pushforward, segment]
  apply congrArg (Weight.bind _)
  funext xs
  simp only [answer, delivered, observe, reply, completed]
  split <;> simp [Control.needs]

/-- The completed set is uniform under independent refill. -/
theorem limit (f : Bool) (fit : n < M) (le : b.length ≤ n) :
    (⨆ k, Weight.bind (pushforward (answer f n b) (iid (uniform M) k))
      (fun r => delivered (observe r))) = pushforward (complete n) (uniformSet n b.length) :=
  ticketLaws.limit f fit le

end
end Kuno.Subset

/-!
## Compiled implementations

Known-size sampling without replacement. Only order and consumption
are hidden by the unlimited-refill observation. Each individual call still
specifies the exact partial array and cursor.
-/

namespace Kuno.Subset
open Lang RelOL RelOL.Prob Compiler Schedule

variable {n : ℕ} {b : Data}

private theorem tags : TagsFit sig := by unfold TagsFit; decide

/-- Project any tape implementation through the common subset observation. -/
theorem projected {e : Entry 64 sig} {buf : Data} (f : Bool)
    (fit : n < M) (le : b.length ≤ n) (view : Result 64 → Result 64)
    (live : ∀ r, (view r).control = r.control)
    (run : ∀ xs, ∃ t, Exec e.body { store := input n buf, tape := xs } t ∧
      view t.result = answer f n b xs) :
    pushforward (fun r => observe (view r)) (freshLaw e.body (input n buf)) =
      pushforward (complete n) (uniformSet n b.length) := by
  rw [fresh_observed _ rfl _ (fun y => y.1.needs) (fun r => by simp [observe, live]) 0,
    ← limit f fit le]
  apply iSup_congr
  intro k
  rw [max_eq_right (Nat.zero_le k), bind_pushforward, finiteLaw, Weight.bind_assoc,
    bind_pushforward]
  apply congrArg (Weight.bind _)
  funext xs
  obtain ⟨t, h, eq⟩ := run xs
  rw [h.tape_sem, pushforward_pure, Weight.pure_bind, eq]
  rfl

theorem fresh (f : Bool) (fit : n < M) (le : b.length ≤ n) :
    pushforward observe (freshLaw (kernel f).body (input n b)) =
      pushforward (complete n) (uniformSet n b.length) :=
  projected (e := kernel f) f fit le id (fun _ => rfl) (execute f fit le)

/-- Substitution for a client observing the final unordered sample. -/
theorem replacement (fit : n < M) (le : b.length ≤ n) :
    pushforward observe (freshLaw Lang.Programs.Transfer.reservoir.body (input n b)) =
      pushforward observe (freshLaw floyd.body (input n b)) :=
  (fresh false fit le).trans (fresh true fit le).symm

/-- A scratch schedule must return the exact status, array and cursor
on each finite tape, including after partial writes. -/
def Returns {entry : Entry 64 sig} (artifact : Artifact entry) (n : ℕ) (b : Data)
    (xs : Tape 64) (r : Result 64) : Prop :=
  ∃ t, Exec entry.body { store := input n b, tape := xs } t ∧ t.result = r ∧
    ∀ (name : String) [Kraken.WellFormedLayout (artifact.scratchCode name)]
      (e : Env sig), Input e entry { store := input n b, tape := xs } →
      CallSpec (artifact.scratchCode name) (some name) e.ra (fun m => m = e.entry)
        (fun _ m => Final e t m true ∧ decode e m = some r)
        (by simp [Artifact.scratchCode, compileWith, Kraken.Program.labels, Compiler.mark])

/-- Lift an exact source execution to its scheduled, decoded return on this tape. -/
theorem machine {entry : Entry 64 sig} (a : Artifact entry) {xs : Tape 64} {r : Result 64}
    (h : ∃ t, Exec entry.body { store := input n b, tape := xs } t ∧ t.result = r) :
    Returns a n b xs r := by
  obtain ⟨t,run,eq⟩ := h
  refine ⟨t,run,eq,?_⟩
  rw [← eq]
  exact fun name _ _ init => a.scratch_correct name tags init run

/-- A scheduled reservoir or Floyd kernel preserves its per-tape answer and yields
a uniform subset of positions under independent refill. -/
theorem compiled {f : Bool} (a : Artifact (kernel f)) (fit : n < M) (le : b.length ≤ n) :
    (∀ xs, Returns a n b xs (answer f n b xs)) ∧
    (⨆ k, Weight.bind (pushforward (answer f n b) (iid (uniform M) k))
      (fun r => delivered (observe r))) = pushforward (complete n) (uniformSet n b.length) :=
  ⟨fun xs => machine a (execute f fit le xs), limit f fit le⟩

theorem invalid_compiled {f : Bool} (a : Artifact (kernel f)) (fit : n < M)
    (len : b.length < M) (lt : n < b.length) (xs : Tape 64) :
    Returns a n b xs ⟨.done "Invalid" [], #[b.toArray], 0⟩ :=
  machine a (invalid f fit len lt xs)

/-- To sample nearly all positions, sample the omissions and complement.
The client may enumerate the result in sorted order. -/
theorem complement (fit : n < M) (le : b.length ≤ n) :
    pushforward (fun r => excluded n (observe r).2)
      (freshLaw floyd.body (input n b)) = uniformSet n (n-b.length) := by
  have eq := congrArg (pushforward (fun e : Exit => excluded n e.2)) (fresh true fit le)
  rw [pushforward_pushforward, pushforward_pushforward] at eq
  exact eq.trans (complementLaw le)

end Kuno.Subset
