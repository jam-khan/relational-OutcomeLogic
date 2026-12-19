import Kuno.Lang.Programs

/-!
# Library sampling paths

These are source programs. The external implementations, valid inputs and
observable differences are recorded in docs/kuno-ports.md.
-/

namespace Kuno.Lang.Programs

open Expr (lit slot)
local macro:max "i%" n:num : term => `(⟨$n, by decide⟩)
local macro:max "v%" n:num : term => `(Expr.slot i%$n)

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
