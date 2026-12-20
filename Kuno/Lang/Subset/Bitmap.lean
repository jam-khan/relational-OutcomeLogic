import Kuno.Lang.Subset

/-! Floyd with packed membership. The single buffer contains the output,
a table of 64 one-hot masks and a zeroed bitmap. One guard word makes the
size calculation safe for the entire 64-bit population range. -/

namespace Kuno.Subset.Bits
open Lang Lang.Programs
open Expr (lit)
local macro:max "i%" n:num : term => `(⟨$n, by decide⟩)
local macro:max "v%" n:num : term => `(Expr.slot i%$n)

def capacity : Expr 64 sig := .add (.shr v%0 i%6) (lit 65)
def size : Expr 64 sig := .sub (.len i%0) capacity
def invalid : Test 64 sig := .neg (.both (.neg (.lt (.len i%0) capacity)) (.neg (.lt v%0 size)))
def index : Expr 64 sig := .add (.add v%3 (lit 64)) (.shr v%2 i%6)
def maskIndex : Expr 64 sig := .add v%3 (.mask v%2 (lit 63))
def lookup : Cmd := .seq (.op (.load i%4 i%0 maskIndex)) (.op (.load i%5 i%0 index))
def miss : Test 64 sig := .eq (.mask v%5 v%4) (lit 0)
def resolve : Cmd :=
  .branch miss (.op .skip) (.seq (.op (.set i%2 v%1)) lookup)
def position : Expr 64 sig := .sub v%3 (.sub v%0 v%1)
def commit : Cmd := block [
  .op (.set i%3 size), lookup, resolve,
  .op (.store i%0 index (.add v%5 v%4)), .op (.store i%0 position v%2)]
def start : Cmd := .op (.set i%1 (.sub v%0 size))
def loop : Cmd := .loop Code.more (block [Code.ticket, commit, Code.inc])

def floydBits : Entry 64 sig where
  body := .branch invalid (done "Invalid" [])
    (block [start, loop, done "Sample" [v%1]])
  checked := by rfl

def masks : Data := (List.range 64).map fun i => word (2^i)

def buffer (n : Nat) (b : Data) : Data := b ++ masks ++ List.replicate (n / 64+1) 0

end Kuno.Subset.Bits
