import Kuno.Schedule.Inspect

/-! Backward scalar liveness and regional allocation. These are cost heuristics.
The compiler's simulation checks *any* allocation, including empty regions. -/

namespace Kuno.Schedule
open Lang
variable {g : Shape}

abbrev Live := List Nat

private def union (xs ys : Live) := (xs ++ ys).eraseDups

/-- Each changing round adds at least one slot. Fall back to the full set
if the iteration limit is reached before convergence. -/
private def fixLive (slots : Nat) (step : Live → Live) : Nat → Live → Live
  | 0, _ => List.range slots
  | n+1, xs =>
    let ys := union xs (step xs)
    if ys.length == xs.length then xs else fixLive slots step n ys

/-- Demand from subsequent source reads, including checkpoint payloads.
Memory still contains every slot at every exit, even if demand is empty. -/
def liveIn : Code g → Live → Live
  | .seq a b, out => liveIn a (liveIn b out)
  | .branch p a b, out => union (guardReads p) (union (liveIn a out) (liveIn b out))
  | .loop p a, out =>
    fixLive g.slots (liveIn a) (g.slots + 1) (union (guardReads p) out)
  | .op (.ret k es), _ => (effects (.op (.ret k es))).reads
  | c, out =>
    let info := effects c
    union info.reads (out.filter fun x => !info.writes.contains x)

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

/-- Pick up to two mirrors. Inherited pins can be fixed by hand for the
outer region. A loop can borrow both registers, restoring the old pins on exit. -/
def allocateSlots (c : Code g) (fixed : List Nat := []) : List Nat :=
  let live := liveIn c []
  let candidates := ((effects c).reads.filter fun x => !fixed.contains x).map fun x =>
    (x, benefit x c - (if live.contains x then 1 else 0))
  let ranked := (candidates.filter fun v => v.2 > 0).mergeSort (fun a b => a.2 ≥ b.2)
  (fixed ++ ranked.map Prod.fst).take 2

end Kuno.Schedule
