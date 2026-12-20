import Kuno.Lang.Production

/-! Ten independent workloads for evaluating existing compiler passes on new programs.
All draws use the explicit 64-bit tape. The caller observes partial writes on exhaustion. -/

namespace Kuno.Lang.Programs.Transfer
open Expr (lit slot)
local macro:max "i%" n:num : term => `(⟨$n, by decide⟩)
local macro:max "v%" n:num : term => `(Expr.slot i%$n)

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
