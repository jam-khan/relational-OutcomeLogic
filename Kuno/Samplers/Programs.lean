import Kuno.Lang.Execution

/-! # Sampler entry points -/

/-!
## Elementary samplers

The arguments follow the hand kernels after removing the tape and array
pointers. Numeric slot names are local to each entry. All temporaries and
input consumption are ordinary source operations.
-/

namespace Kuno.Lang.Programs

open Expr (slot lit)

-- Fin's numeral instance reduces out-of-range literals modulo the slot count.
-- Reject an invalid source index instead.
open scoped Kuno.Lang.Slots

variable {w : Nat} {g : Shape}

/-- Sequence a nonempty list without adding a trailing operation. -/
def block (xs : List (Stmt w g)) : Stmt w g :=
  match xs with
  | [] => .op .skip
  | [x] => x
  | x :: y :: ys => .seq x (block (y :: ys))

/-- Finish the entire entry, including from inside a loop. -/
def done (tag : String) (fields : List (Expr w g)) : Stmt w g :=
  .op (.ret tag fields)

private def again (body : Stmt w g) (reject : Test w g) : Stmt w g :=
  .seq body (.loop reject body)

/-- Compute the rejection threshold as unsigned `(-n) % n` before any read. -/
def threshold (n : Expr w g) (tmp t : Slot g) : Stmt w g :=
  .op (.divRem tmp t (.sub (.lit 0) n) n)

/-- Read and retry with a precomputed threshold. The destination doubles as
the input temporary. The low half is live until the rejection test. -/
def draw (n t : Expr w g) (x low : Slot g) (tag : String) (fields : List (Expr w g)) :
    Stmt w g :=
  again (.seq (.read x tag fields) (.op (.mulWide x low (slot x) n))) (.lt (slot low) t)

local macro "check_width " width:ident : tactic =>
  `(tactic| (have hw : $width > 0 := Nat.pos_of_ne_zero (NeZero.ne _)
             simp only [Stmt.valid, hw, decide_true]
             rfl))

def drawSig : Shape :=
  { slots := 4, args := 2, results := [("Sample", 1)], requests := [("Restart", 0)] }

/-- Bound and threshold are supplied by the caller. -/
def mul (w : Nat) [NeZero w] : Entry w drawSig where
  body := .seq (draw v%0 v%1 i%2 i%3 "Restart" []) (done "Sample" [v%2])
  checked := by check_width w

def mod (w : Nat) [NeZero w] : Entry w drawSig where
  body := block [
    again (.read i%2 "Restart" []) (.lt v%2 v%1),
    .op (.divRem i%3 i%2 v%2 v%0),
    done "Sample" [v%2]]
  checked := by check_width w

def belowSig : Shape := { drawSig with args := 1 }

def below (w : Nat) [NeZero w] : Entry w belowSig where
  body := block [
    threshold v%0 i%2 i%1,
    draw v%0 v%1 i%2 i%3 "Restart" [],
    done "Sample" [v%2]]
  checked := by check_width w

def pairSig : Shape :=
  { slots := 7, args := 2, results := [("Pair", 2)], requests := [("PairStart", 0)] }

def separateSig : Shape := { pairSig with requests := [("First", 0), ("Second", 1)] }

/-- The second read carries the value already accepted by the first. -/
def separate (w : Nat) [NeZero w] : Entry w separateSig where
  body := block [
    threshold v%0 i%3 i%2,
    draw v%0 v%2 i%3 i%4 "First" [],
    threshold v%1 i%5 i%2,
    draw v%1 v%2 i%5 i%4 "Second" [v%3],
    done "Pair" [v%3, v%5]]
  checked := by check_width w

/-- Continue a Second checkpoint using the saved value and the second bound. -/
def second (w : Nat) [NeZero w] : Entry w separateSig where
  body := block [
    threshold v%1 i%5 i%2,
    draw v%1 v%2 i%5 i%4 "Second" [v%0],
    done "Pair" [v%0, v%5]]
  checked := by check_width w

def batchSig : Shape := { pairSig with args := 3 }

/-- Two successive wide products, reusing the low half. -/
private def products (a b : Expr w g) (x y lo : Slot g) : Stmt w g :=
  .seq (.op (.mulWide x lo (slot x) a)) (.op (.mulWide y lo (slot lo) b))

def batch (w : Nat) [NeZero w] : Entry w batchSig where
  body := .seq (again (.seq (.read i%3 "PairStart" []) (products v%0 v%1 i%3 i%5 i%4))
    (.lt v%4 v%2)) (done "Pair" [v%3, v%5])
  checked := by check_width w

namespace Pair

def attempt (fast : Bool) : Stmt w pairSig :=
  .seq (.read i%3 "PairStart" []) (if fast then products v%0 v%1 i%3 i%5 i%4
    else .op (.mulWide i%3 i%4 v%3 v%6))

def reject : Test w pairSig := .lt v%4 v%2

def finish (fast : Bool) : Stmt w pairSig :=
  let emit := done "Pair" [v%3, v%5]
  if fast then emit else .seq (.op (.divRem i%3 i%5 v%3 v%1)) emit

def retry (fast : Bool) : Stmt w pairSig :=
  .seq (again (attempt fast) reject) (finish fast)

/-- Both forms use the same threshold and require a representable product. -/
def body (fast : Bool) : Stmt w pairSig :=
  block [.op (.mulWide i%3 i%6 v%0 v%1), threshold v%6 i%3 i%2, retry fast]

end Pair

def rank (w : Nat) [NeZero w] : Entry w pairSig :=
  ⟨Pair.body false, by check_width w⟩

def fused (w : Nat) [NeZero w] : Entry w pairSig :=
  ⟨Pair.body true, by check_width w⟩

def splitSig : Shape :=
  { slots := 7, args := 3, results := [("Hit", 3), ("Tail", 2)] }

/-- Arguments are value, width, bound. Both exits report the new width. -/
def recycle (w : Nat) [NeZero w] : Entry w splitSig where
  body := block [
    .op (.divRem i%3 i%4 v%1 v%2),
    .op (.set i%5 (.sub v%1 v%4)),
    .branch (.lt v%0 v%5)
      (.seq (.op (.divRem i%5 i%6 v%0 v%2)) (done "Hit" [v%6, v%5, v%3]))
      (done "Tail" [.sub v%0 v%5, v%4])]
  checked := by check_width w

def shuffleSig : Shape :=
  { slots := 6, args := 1, buffers := [.rw], results := [("Complete", 1)]
    requests := [("Prefix", 1)] }

/-- Shuffle the active prefix, committing exactly one swap per successful draw. -/
def shuffle (w : Nat) [NeZero w] : Entry w shuffleSig where
  body := .seq (.loop (.lt (lit 1) v%0) (block [
    threshold v%0 i%2 i%1,
    draw v%0 v%1 i%2 i%3 "Prefix" [v%0],
    .op (.set i%0 (.sub v%0 (lit 1))),
    .op (.load i%4 i%0 v%0),
    .op (.load i%5 i%0 v%2),
    .op (.store i%0 v%0 v%5),
    .op (.store i%0 v%2 v%4)]))
    (done "Complete" [v%0])
  checked := by check_width w

def geoSig : Shape :=
  { slots := 2, args := 0, results := [("Sample", 1)], requests := [("Zeros", 1)] }

/-- Count trailing zero bits across whole words. The accumulated count must fit. -/
def geo : Entry 64 geoSig where
  body := block [
    .op (.set i%0 (lit 0)),
    .op (.set i%1 (lit 0)),
    .loop (.eq v%1 (lit 0)) (.seq (.read i%1 "Zeros" [v%0])
      (.branch (.eq v%1 (lit 0)) (.op (.set i%0 (.add v%0 (lit 64)))) (.op .skip))),
    .op (.ctz i%1 v%1),
    done "Sample" [.add v%0 v%1]]
  checked := by rfl

def tableSig : Shape :=
  { slots := 5, args := 1, buffers := [.ro], results := [("Bucket", 2), ("Miss", 1)] }

/-- Subtract the widths of skipped intervals from the supplied ticket. -/
def cdf : Entry 64 tableSig where
  body := block [
    .op (.set i%1 (lit 0)),
    .loop (.lt v%1 (.len i%0)) (block [
      .op (.load i%2 i%0 v%1),
      .branch (.lt v%0 v%2) (done "Bucket" [v%1, v%0])
        (.op (.set i%0 (.sub v%0 v%2))),
      .op (.set i%1 (.add v%1 (lit 1)))]),
    done "Miss" [v%0]]
  checked := by rfl

/-- First cumulative weight strictly above the ticket, or the end index.
The result is in `lo`. The table may omit the final total. -/
def upperBound (table : Buffer g) (ticket : Expr 64 g) (lo hi mid tmp : Slot g) : Stmt 64 g :=
  block [
    .op (.set lo (lit 0)), .op (.set hi (.len table)),
    .loop (.lt (slot lo) (slot hi)) (block [
      .op (.set mid (.add (slot lo) (.shr (.sub (slot hi) (slot lo)) i%1))),
      .op (.load tmp table (slot mid)),
      .branch (.lt ticket (slot tmp)) (.op (.set hi (slot mid)))
        (.op (.set lo (.add (slot mid) (lit 1))))])]

/-- Search the full table and also report the residual or excess ticket. -/
def search : Entry 64 tableSig where
  body := block [
    upperBound i%0 v%0 i%1 i%2 i%3 i%4,
    .branch (.lt (lit 0) v%1)
      (.seq (.op (.load i%4 i%0 (.sub v%1 (lit 1)))) (.op (.set i%0 (.sub v%0 v%4))))
      (.op .skip),
    .branch (.eq v%1 (.len i%0)) (done "Miss" [v%0]) (done "Bucket" [v%1, v%0])]
  checked := by rfl

def aliasSig : Shape :=
  { slots := 5, args := 2, buffers := [.ro], results := [("Choice", 2)] }

/-- A column mask and a supplied word index pairs of cutoff and alternate label. -/
def aliasTable : Entry 64 aliasSig where
  body := block [
    .op (.set i%2 (.mask v%0 v%1)),
    .op (.set i%3 (.add v%2 v%2)),
    .op (.load i%4 i%0 v%3),
    .branch (.lt (.shr v%1 i%32) v%4)
      (done "Choice" [v%2, v%2])
      (.seq (.op (.load i%4 i%0 (.add v%3 (lit 1)))) (done "Choice" [v%4, v%2]))]
  checked := by rfl

def diceSig : Shape :=
  { slots := 5, args := 2, results := [("Sample", 2), ("Spent", 1)] }

/-- Fast Dice Roller on a supplied word and a bound in [1, 2^63].
Slots 2, 3 and 4 hold rank, width and the number of bits consumed. -/
def dice : Entry 64 diceSig where
  body := block [
    .op (.set i%2 (lit 0)), .op (.set i%3 (lit 1)), .op (.set i%4 (lit 0)),
    .branch (.eq v%1 (lit 1)) (done "Sample" [v%2, v%4]) (.op .skip),
    .loop (.lt v%4 (lit 64)) (block [
      .op (.set i%4 (.add v%4 (lit 1))),
      .op (.set i%3 (.add v%3 v%3)),
      .op (.set i%2 (.add (.add v%2 v%2) (.mask v%0 (lit 1)))),
      .op (.set i%0 (.shr v%0 i%1)),
      .branch (.lt v%3 v%1) (.op .skip)
        (.branch (.lt v%2 v%1) (done "Sample" [v%2, v%4])
          (.seq (.op (.set i%3 (.sub v%3 v%1))) (.op (.set i%2 (.sub v%2 v%1)))))]),
    done "Spent" [v%4]]
  checked := by rfl

end Kuno.Lang.Programs

/-!
## Library algorithms

These are source programs. The external implementations, valid inputs and
observable differences are recorded in docs/kuno-ports.md.
-/

namespace Kuno.Lang.Programs

open Expr (lit slot)
open scoped Kuno.Lang.Slots

/-- Compute the rejection threshold only on the slow path. Each attempt writes
the low product and preserves the bound, checkpoint fields and threshold. -/
def lazyRetry {g : Shape} (n : Expr 64 g) (low tmp cut : Slot g)
    (step : Stmt 64 g) : Stmt 64 g :=
  .seq step (.branch (.lt (slot low) n)
    (.seq (.op (.divRem tmp cut (.sub (lit 0) n) n)) (.loop (.lt (slot low) (slot cut)) step))
    (.op .skip))

/-- Full-width downscaling with libstdc++'s lazy threshold. -/
def downscale {g : Shape} (n : Expr 64 g) (x low tmp cut : Slot g)
    (tag : String) (fields : List (Expr 64 g)) : Stmt 64 g :=
  lazyRetry n low tmp cut (.seq (.read x tag fields) (.op (.mulWide x low (slot x) n)))

def gccBoundSig : Shape :=
  { slots := 5, args := 1, results := [("Sample", 1), ("Invalid", 0)],
    requests := [("Restart", 0)] }

/-- A full-width unsigned generator and inclusive interval [0, n-1], for positive n. -/
def gccBound : Entry 64 gccBoundSig where
  body := .branch (.eq v%0 (lit 0)) (done "Invalid" [])
    (.seq (downscale v%0 i%1 i%2 i%3 i%4 "Restart" []) (done "Sample" [v%1]))
  checked := by rfl

def gccPairSig : Shape :=
  { pairSig with slots := 8, results := [("Pair", 2), ("Invalid", 0)] }

/-- Draw a rank below a positive, representable product, then split it. -/
def gccPair : Entry 64 gccPairSig where
  body := .seq (.op (.mulWide i%3 i%2 v%0 v%1))
    (.branch (.both (.eq v%3 (lit 0)) (.lt (lit 0) v%2))
      (block [downscale v%2 i%4 i%5 i%6 i%7 "PairStart" [],
        .op (.divRem i%4 i%5 v%4 v%1), done "Pair" [v%4, v%5]])
      (done "Invalid" []))
  checked := by rfl

def gccShuffleSig : Shape :=
  { slots := 9, args := 1, buffers := [.rw], results := [("Complete", 0)],
    requests := [("Next", 1)] }

/-- Swap the current row with the selected row and advance the index. -/
def swapNext (j : Slot gccShuffleSig) : Stmt 64 gccShuffleSig :=
  block [.op (.load i%7 i%0 v%0), .op (.load i%8 i%0 (slot j)),
    .op (.store i%0 v%0 v%8), .op (.store i%0 (slot j) v%7),
    .op (.set i%0 (.add v%0 (lit 1)))]

/-- Forward Fisher–Yates for a 64-bit engine. Pass 1 on entry, or the next
index from a previous request. Each paired draw precedes both of its swaps. -/
def gccShuffle : Entry 64 gccShuffleSig where
  body :=
    let n : Expr 64 gccShuffleSig := .len i%0
    let a := Expr.add v%0 (lit 1) (g := gccShuffleSig) (w := 64)
    let b := Expr.add v%0 (lit 2) (g := gccShuffleSig) (w := 64)
    let paired := Test.both (.lt n (lit 4294967296)) (.eq (.mask (.sub n v%0) (lit 1)) (lit 0))
    let sample := downscale v%1 i%2 i%3 i%4 i%5 "Next" [v%0] (g := gccShuffleSig)
    .seq (.loop (.lt v%0 n) (.branch paired
      (block [.op (.mulWide i%4 i%1 a b), sample, .op (.divRem i%2 i%6 v%2 b),
        swapNext i%2, swapNext i%6])
      (block [.op (.set i%1 a), sample, swapNext i%2]))) (done "Complete" [])
  checked := by rfl

def weightedSig : Shape :=
  { slots := 7, args := 2, buffers := [.ro], results := [("Index", 1)],
    requests := [("Restart", 0)] }

/-- Rust rand WeightedIndex<u64>. Arguments are the positive total and its
threshold. The prepared cumulative array excludes the final total. -/
def weighted : Entry 64 weightedSig where
  body := block [
    draw v%0 v%1 i%2 i%3 "Restart" [],
    upperBound i%0 v%2 i%3 i%4 i%5 i%6,
    done "Index" [v%3]]
  checked := by rfl

def speculativeSig : Shape :=
  { slots := 6, args := 3, buffers := [.ro, .ro],
    results := [("Accepted", 1), ("Recovered", 1), ("Invalid", 0)] }

namespace Speculative

/-- Unsigned subtraction is safe only on the positive target surplus. -/
def take : Stmt 64 speculativeSig :=
  let width := Expr.sub v%5 v%4 (g := speculativeSig) (w := 64)
  .branch (.lt v%4 v%5)
    (.branch (.lt v%2 width) (done "Recovered" [v%3])
      (.op (.set i%2 (.sub v%2 width)))) (.op .skip)

/-- Scan the pair of mass tables until the recovery ticket lands. -/
def scan : Stmt 64 speculativeSig :=
  .loop (.lt v%3 (.len i%0)) (block [
    .op (.load i%4 i%0 v%3), .op (.load i%5 i%1 v%3),
    take, .op (.set i%3 (.add v%3 (lit 1)))])

def recover : Stmt 64 speculativeSig :=
  block [.op (.set i%3 (lit 0)), scan, done "Invalid" []]

end Speculative

/-- Exact one-token adaptation of speculative rejection. Inputs are the
proposal, its decision ticket and an independent recovery ticket. The two
buffers hold draft and target masses with equal totals. -/
def speculative : Entry 64 speculativeSig where
  body := block [
    .op (.load i%4 i%0 v%0), .op (.load i%5 i%1 v%0),
    .branch (.lt v%1 v%4)
      (.branch (.lt v%1 v%5) (done "Accepted" [v%0]) Speculative.recover)
      (done "Invalid" [])]
  checked := by rfl

end Kuno.Lang.Programs

/-!
## Specialized implementations

These are candidates for the optimization study. Some require prepared
arguments or a different observation of randomness. See docs/kuno-tuning.md.
-/

namespace Kuno.Lang.Programs.Tuned

open Expr (lit slot)
open scoped Kuno.Lang.Slots

/-- Repeated bound. The caller caches 2^64 mod n in the second argument. -/
def cachedBound : Entry 64 { gccBoundSig with args := 2 } where
  body := .branch (.eq v%0 (lit 0)) (done "Invalid" [])
    (.seq (draw v%0 v%1 i%2 i%3 "Restart" []) (done "Sample" [v%2]))
  checked := by rfl

/-- Split the rank with two products. Compare the final low half against
the threshold for the *joint* range and retry both lanes together. -/
private def two {g : Shape} (a b product : Expr 64 g) (x y low tmp cut : Slot g)
    (tag : String) (fields : List (Expr 64 g)) : Stmt 64 g :=
  lazyRetry product low tmp cut (block [
    .read x tag fields, .op (.mulWide x low (slot x) a), .op (.mulWide y low (slot low) b)])

def mulPair : Entry 64 gccPairSig where
  body := .seq (.op (.mulWide i%3 i%2 v%0 v%1))
    (.branch (.both (.eq v%3 (lit 0)) (.lt (lit 0) v%2))
      (.seq (two v%0 v%1 v%2 i%4 i%3 i%5 i%6 i%7 "PairStart" []) (done "Pair" [v%4, v%3]))
      (done "Invalid" []))
  checked := by rfl

/-- Move the parity test out of the paired loop. Starting with an odd number
of swaps leaves just one single draw unless the product bound is too large. -/
def mulShuffle : Entry 64 gccShuffleSig where
  body :=
    let n : Expr 64 gccShuffleSig := .len i%0
    let a := Expr.add v%0 (lit 1) (g := gccShuffleSig) (w := 64)
    let b := Expr.add v%0 (lit 2) (g := gccShuffleSig) (w := 64)
    let paired := Test.both (.lt n (lit 4294967296)) (.eq (.mask (.sub n v%0) (lit 1)) (lit 0))
    block [
      .loop (.both (.lt v%0 n) (.neg paired)) (block [
        .op (.set i%1 a), downscale v%1 i%2 i%3 i%4 i%5 "Next" [v%0], swapNext i%2]),
      .loop (.lt v%0 n) (block [
        .op (.mulWide i%4 i%1 a b),
        two a b v%1 i%2 i%6 i%3 i%4 i%5 "Next" [v%0], swapNext i%2, swapNext i%6]),
      done "Complete" []]
  checked := by rfl

/-- A direct table maps every possible ticket to its strict upper bound.
The caller pays one word per unit of mass. -/
def inverse : Entry 64 weightedSig where
  body := block [draw v%0 v%1 i%2 i%3 "Restart" [],
    .op (.load i%4 i%0 v%2), done "Index" [v%4]]
  checked := by rfl

/-- The extra array holds inclusive prefix sums of positive target surplus.
With reuse, the two arguments are the proposal and decision ticket only. -/
def preparedSig (reuse : Bool) : Shape :=
  { speculativeSig with args := if reuse then 2 else 3, slots := 7, buffers := [.ro, .ro, .ro] }

/-- Search the recovery CDF. Reuse is safe when all rejected tickets come
from one proposal. Check the width before subtracting the accepted interval. -/
def prepared (reuse : Bool) : Entry 64 (preparedSig reuse) where
  body :=
    let search : Stmt 64 (preparedSig reuse) := .seq
      (upperBound i%2 v%2 i%3 i%4 i%5 i%6)
      (.branch (.lt v%3 (.len i%2)) (done "Recovered" [v%3]) (done "Invalid" []))
    let recovery : Stmt 64 (preparedSig reuse) := if reuse then
      .seq (.op (.load i%6 i%2 (.sub (.len i%2) (lit 1))))
        (.branch (.eq (.sub v%4 v%5) v%6)
          (.seq (.op (.set i%2 (.sub v%1 v%5))) search) (done "Invalid" []))
      else search
    block [.op (.load i%4 i%0 v%0), .op (.load i%5 i%1 v%0),
      .branch (.lt v%1 v%4)
        (.branch (.lt v%1 v%5) (done "Accepted" [v%0]) recovery)
        (done "Invalid" [])]
  checked := by cases reuse <;> rfl

/-- Two count arrays, inclusive recovery CDF and exclusive rejection prefixes.
The proposal and decision are the only scalar inputs. -/
def rankedSig : Shape :=
  { preparedSig true with buffers := [.ro, .ro, .ro, .ro] }

def rankedRecovery : Stmt 64 rankedSig :=
  block [.op (.load i%2 i%3 v%0),
    .op (.set i%2 (.add v%2 (.sub v%1 v%5))),
    upperBound i%2 v%2 i%3 i%4 i%5 i%6,
    .branch (.lt v%3 (.len i%2)) (done "Recovered" [v%3]) (done "Invalid" [])]

/-- Rank across all rejected decisions before searching the surplus CDF.
This entry requires a private proposal and correctly prepared prefixes. -/
def rankedSpec : Entry 64 rankedSig where
  body := block [.op (.load i%4 i%0 v%0), .op (.load i%5 i%1 v%0),
    .branch (.lt v%1 v%4)
      (.branch (.lt v%1 v%5) (done "Accepted" [v%0]) rankedRecovery)
      (done "Invalid" [])]
  checked := by rfl

end Kuno.Lang.Programs.Tuned

/-!
## Additional workloads

Ten independent workloads for evaluating existing compiler passes on new programs.
All draws use the explicit 64-bit tape. The caller observes partial writes on exhaustion.
-/

namespace Kuno.Lang.Programs.Transfer
open Expr (lit slot)
open scoped Kuno.Lang.Slots

private def inc {g : Shape} (i : Slot g) : Stmt 64 g :=
  .op (.set i (.add (slot i) (lit 1)))

private def shape (args slots fields : Nat) (buffers : List Access := []) : Shape :=
  { args, slots, buffers, results := [("Sample", 1), ("Invalid", 0)], requests := [("More", fields)] }

/-- Extract a fair bit from unequal pairs of independent biased flips.
The parameter is the number of successful tickets out of 2^64. -/
def debias : Entry 64 { shape 1 4 0 with requests := [("More", 0), ("Second", 1)] } where
  body := block [
    .op (.set i%3 (lit 0)),
    .loop (.eq v%3 (lit 0)) (block [
      .read i%1 "More" [], .read i%2 "Second" [v%1],
      .branch (.lt v%1 v%0)
        (.branch (.lt v%2 v%0) (.op .skip) (done "Sample" [lit 1]))
        (.branch (.lt v%2 v%0) (.op (.set i%3 (lit 1))) (.op .skip))]),
    done "Sample" [lit 0]]
  checked := by rfl

/-- Uniform integer points inside a quarter disk of radius 2^31.
Use the two low 31-bit lanes of a word. The squared sum fits in 63 bits. -/
def disk : Entry 64 { shape 0 7 0 with results := [("Point", 2)] } where
  body := block [
    .op (.set i%1 (lit 0)), .op (.set i%2 (lit 0)), .op (.set i%6 (lit 4611686018427387904)),
    .loop (.neg (.lt v%6 (lit 4611686018427387904))) (block [
      .read i%0 "More" [],
      .op (.set i%1 (.mask v%0 (lit 2147483647))),
      .op (.set i%2 (.mask (.shr v%0 i%32) (lit 2147483647))),
      .op (.mulWide i%3 i%4 v%1 v%1), .op (.mulWide i%3 i%5 v%2 v%2),
      .op (.set i%6 (.add v%4 v%5))]),
    done "Point" [v%1, v%2]]
  checked := by rfl

/-- Symmetric gambler's ruin, stopped at either boundary or the horizon.
Inputs are the initial capital, upper boundary and maximum step count. -/
def ruin : Entry 64 (shape 3 4 2) where
  body := .branch (.lt v%1 v%0) (done "Invalid" [])
    (.seq (.loop (.both (.lt (lit 0) v%0) (.both (.lt v%0 v%1) (.lt (lit 0) v%2)))
      (block [.read i%3 "More" [v%0, v%2],
        .branch (.eq (.mask v%3 (lit 1)) (lit 0))
          (.op (.set i%0 (.sub v%0 (lit 1)))) (inc i%0),
        .op (.set i%2 (.sub v%2 (lit 1)))]))
      (done "Sample" [v%0]))
  checked := by rfl

/-- Compact the indices retained by a Bernoulli dropout mask. The buffer
capacity is the batch length. Only the returned prefix contains indices. -/
def dropout : Entry 64 (shape 1 4 2 [.rw]) where
  body := block [.op (.set i%1 (lit 0)), .op (.set i%2 (lit 0)),
    .loop (.lt v%1 (.len i%0)) (block [
      .read i%3 "More" [v%1, v%2],
      .branch (.lt v%3 v%0) (.seq (.op (.store i%0 v%2 v%1)) (inc i%2)) (.op .skip),
      inc i%1]), done "Sample" [v%2]]
  checked := by rfl

/-- Stochastically round unsigned Q32.32 values to integers. A fresh
uniform 32-bit ticket is compared to the fractional part of each value. -/
def rounding : Entry 64 (shape 0 4 1 [.ro, .rw]) where
  body := .branch (.lt (.len i%1) (.len i%0)) (done "Invalid" [])
    (block [.op (.set i%0 (lit 0)),
      .loop (.lt v%0 (.len i%0)) (block [
        .read i%1 "More" [v%0], .op (.load i%2 i%0 v%0),
        .op (.set i%3 (.shr v%2 i%32)),
        .branch (.lt (.shr v%1 i%32) (.mask v%2 (lit 4294967295))) (inc i%3) (.op .skip),
        .op (.store i%1 v%0 v%3), inc i%0]),
      done "Sample" [v%0]])
  checked := by rfl

/-- Algorithm R. Sample k distinct positions from a stream of length n.
The caller supplies n and a writable reservoir of length k. -/
def reservoir : Entry 64 (shape 1 6 1 [.rw]) where
  body := .branch (.lt v%0 (.len i%0)) (done "Invalid" [])
    (block [.op (.set i%1 (lit 0)),
      .loop (.lt v%1 (.len i%0)) (.seq (.op (.store i%0 v%1 v%1)) (inc i%1)),
      .loop (.lt v%1 v%0) (block [
        downscale (.add v%1 (lit 1)) i%2 i%3 i%4 i%5 "More" [v%1],
        .branch (.lt v%2 (.len i%0)) (.op (.store i%0 v%2 v%1)) (.op .skip), inc i%1]),
      done "Sample" [v%1]])
  checked := by rfl

/-- Hypergeometric draw from an urn. Count the red balls in a sample
without replacement given the population, initial red count and draw count. -/
def urn : Entry 64 (shape 3 8 4) where
  body := .branch (.both (.neg (.lt v%0 v%1)) (.neg (.lt v%0 v%2)))
    (block [.op (.set i%3 (lit 0)),
      .loop (.lt (lit 0) v%2) (block [
        downscale v%0 i%4 i%5 i%6 i%7 "More" [v%0, v%1, v%2, v%3],
        .branch (.lt v%4 v%1) (.seq (.op (.set i%1 (.sub v%1 (lit 1)))) (inc i%3)) (.op .skip),
        .op (.set i%0 (.sub v%0 (lit 1))), .op (.set i%2 (.sub v%2 (lit 1)))]),
      done "Sample" [v%3]]) (done "Invalid" [])
  checked := by rfl

/-- A random walk on a sparse graph in compressed sparse row format.
Stop at a sink. Check the current row before dereferencing an edge. -/
def walk : Entry 64 (shape 2 9 2 [.ro, .ro]) where
  body := .seq (.loop (.lt (lit 0) v%1) (block [
    .op (.load i%2 i%0 v%0), .op (.load i%3 i%0 (.add v%0 (lit 1))),
    .branch (.both (.lt v%2 v%3) (.neg (.lt (.len i%1) v%3)))
      (block [.op (.set i%4 (.sub v%3 v%2)),
        downscale v%4 i%5 i%6 i%7 i%8 "More" [v%0, v%1],
        .op (.load i%0 i%1 (.add v%2 v%5)), .op (.set i%1 (.sub v%1 (lit 1)))])
      (.branch (.eq v%2 v%3) (done "Sample" [v%0]) (done "Invalid" []))]))
    (done "Sample" [v%0])
  checked := by rfl

/-- Bootstrap statistic. Sum a caller-specified number of independent
draws with replacement modulo 2^64, caching the rejection threshold once. -/
def bootstrap : Entry 64 (shape 1 8 2 [.ro]) where
  body := .branch (.eq (.len i%0) (lit 0)) (done "Invalid" [])
    (block [.op (.set i%1 (.len i%0)), .op (.divRem i%2 i%3 (.sub (lit 0) v%1) v%1),
      .op (.set i%4 (lit 0)), .loop (.lt (lit 0) v%0) (block [
        draw v%1 v%3 i%5 i%6 "More" [v%0, v%4],
        .op (.load i%7 i%0 v%5), .op (.set i%4 (.add v%4 v%7)),
        .op (.set i%0 (.sub v%0 (lit 1)))]),
      done "Sample" [v%4]])
  checked := by rfl

/-- Systematic particle resampling. Given a positive stride and cumulative
weights ending at stride times output length, one random offset determines
the whole vector of ancestor indices. The product must fit in one word. -/
def systematic : Entry 64 (shape 1 8 0 [.ro, .rw]) where
  body := .branch (.eq v%0 (lit 0)) (done "Invalid" [])
    (block [downscale v%0 i%1 i%2 i%3 i%4 "More" [],
      .op (.set i%5 (lit 0)), .op (.set i%6 (lit 0)),
      .loop (.lt v%5 (.len i%0)) (block [
        .op (.load i%7 i%0 v%5),
        .loop (.both (.lt v%6 (.len i%1)) (.lt v%1 v%7)) (block [
          .op (.store i%1 v%6 v%5), inc i%6, .op (.set i%1 (.add v%1 v%0))]),
        inc i%5]),
      .branch (.eq v%6 (.len i%1)) (done "Sample" [v%6]) (done "Invalid" [])])
  checked := by rfl

end Kuno.Lang.Programs.Transfer
