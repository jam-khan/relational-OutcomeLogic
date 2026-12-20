import Kuno.Lang.Transfer
import Kuno.Tape

/-! Known population size, one caller-owned output array. Floyd searches
only the initialized prefix. A collision uses the newly eligible position. -/

namespace Kuno.Subset
open Lang Lang.Programs
open Expr (lit)
local macro:max "i%" n:num : term => `(⟨$n, by decide⟩)
local macro:max "v%" n:num : term => `(Expr.slot i%$n)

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
  cases f <;> simp [update] <;> omega

end Kuno.Subset
