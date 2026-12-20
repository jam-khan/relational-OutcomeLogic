import Kuno.Lang.Production

/-!
# Hand-optimized sampling programs

These are candidates for the optimization study. Some require prepared
arguments or a different observation of randomness. See docs/kuno-tuning.md.
-/

namespace Kuno.Lang.Programs.Tuned

open Expr (lit slot)
local macro:max "i%" n:num : term => `(⟨$n, by decide +revert⟩)
local macro:max "v%" n:num : term => `(Expr.slot i%$n)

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
