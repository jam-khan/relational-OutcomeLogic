import Kuno.Schedule.Inspect

/-! Backward scalar liveness drives dead assignment elimination and regional
allocation. Only allocation uses cost estimates. The compiler simulation
covers any allocation, including empty regions. -/

namespace Kuno.Schedule
open Lang
variable {g : Shape}

abbrev Live := List Nat

def union (xs ys : Live) := (xs ++ ys).eraseDups

/-- Each changing round adds at least one slot. Fall back to the full set
if the iteration limit is reached before convergence. -/
def fixLive (slots : Nat) (step : Live → Live) : Nat → Live → Live
  | 0, _ => List.range slots
  | n+1, xs =>
    let ys := step xs
    if ys.all xs.contains then xs else fixLive slots step n (union xs ys)

/-- Erase an instruction only when it is pure, total, and has no live output. -/
def pruneOp (out : Live) : Op 64 g → Op 64 g
  | .set x a => if x.val ∈ out then .set x a else .skip
  | .mulWide h l a b =>
    if h.val ∈ out ∨ l.val ∈ out then .mulWide h l a b else .skip
  | op => op

/-- In pruning mode, a dead operation creates no input demand. This also
eliminates chains of computations whose outputs feed only other dead writes.
Inspection and allocation use the original program's reads. -/
def backward (trim : Bool) : Code g → Live → Live
  | .seq a b, out => backward trim a (backward trim b out)
  | .branch p a b, out =>
    union (guardReads p) (union (backward trim a out) (backward trim b out))
  | .loop p a, out =>
    fixLive g.slots (backward trim a) (g.slots + 1) (union (guardReads p) out)
  | .op (.ret k es), _ => (effects (.op (.ret k es))).reads
  | c, out =>
    let used := match c with
      | .op op => .op (if trim then pruneOp out op else op)
      | _ => c
    union (effects used).reads (out.filter fun x => !(effects c).writes.contains x)

/-- Demand from subsequent source reads, including checkpoint payloads. -/
abbrev liveIn (c : Code g) := backward false c

/-- Use the enclosing continuation for a nested loop's live-out set. -/
def flow (path : Path) (out : Live) (c : Code g) : List (Path × Live × Live) :=
  let before := liveIn c out
  (path, before, out) :: match c with
    | .seq a b => flow (path ++ [.left]) (liveIn b out) a ++ flow (path ++ [.right]) out b
    | .branch _ a b => flow (path ++ [.left]) out a ++ flow (path ++ [.right]) out b
    | .loop _ a => flow (path ++ [.body]) before a
    | _ => []

/-- A read saves a frame load, a mirror write costs an extra move. Favour
values live across back edges. The trip count estimate affects choices only. -/
private def benefit (x : Nat) : Code g → Int
  | .seq a b => benefit x a + benefit x b
  | .branch p a b =>
    (if (guardReads p).contains x then 3 else 0) + max (benefit x a) (benefit x b)
  | .loop p a =>
    let guardCost : Int := if (guardReads p).contains x then 3 else 0
    let carried : Int := if (liveIn a (guardReads p)).contains x then 1 else 0
    8 * (guardCost + benefit x a + carried)
  | c =>
    let info := effects c
    (if info.reads.contains x then 3 else 0) - (if info.writes.contains x then 1 else 0)

/-- Estimate frame transfers avoided by write-back over an entire region.
A slot used on both sides of a loop back edge stays live between iterations. -/
private def transfers (x : Nat) : Code g → Nat
  | .seq a b => transfers x a + transfers x b
  | .branch p a b => (guardReads p).count x + max (transfers x a) (transfers x b)
  | .loop p a =>
    let carried := (liveIn a (guardReads p)).contains x && (effects a).writes.contains x
    8 * ((guardReads p).count x + transfers x a + if carried then 1 else 0)
  | c => (effects c).reads.count x + (effects c).writes.count x

/-- Fixed choices come first. Wider allocations charge six instructions
for saving and restoring a borrowed register. The default retains old plans. -/
def allocateSlots (c : Code g) (fixed : List Nat := []) (capacity := 2) : List Nat :=
  let live := liveIn c []
  let candidates := ((effects c).reads.filter fun x => !fixed.contains x).map fun x =>
    (x, benefit x c - (if live.contains x then 1 else 0))
  let ranked := (candidates.filter fun v => v.2 > 0).mergeSort (fun a b => a.2 ≥ b.2)
  let primary := fixed ++ (ranked.map Prod.fst).take (2 - fixed.length)
  if capacity ≤ 2 then primary.take capacity else
    let more := ((effects c).reads.filter fun x => !primary.contains x).map fun x => (x, transfers x c)
    let extra := (more.filter fun v => v.2 > 6).mergeSort (fun a b => a.2 ≥ b.2)
    (primary ++ extra.map Prod.fst).take (min capacity 6)

end Kuno.Schedule
