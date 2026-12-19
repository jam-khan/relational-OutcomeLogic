import Kuno.Lang.Run

/-!
# Sampling algorithms as Kuno programs

The arguments follow the hand kernels after removing the tape and array
pointers. Numeric slot names are local to each entry. All temporaries and
input consumption are ordinary source operations.
-/

namespace Kuno.Lang.Programs

open Expr (slot lit)

-- Fin's numeral instance reduces out-of-range literals modulo the slot count.
-- Reject an invalid source index instead.
local macro:max "i%" n:num : term => `(⟨$n, by decide⟩)
local macro:max "v%" n:num : term => `(Expr.slot i%$n)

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

private def threshold (n : Expr w g) (tmp t : Slot g) : Stmt w g :=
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
