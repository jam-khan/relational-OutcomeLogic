import Kuno.Schedule.Edit

/-! Scheduling queries use source roles, so the same policy works at different
slot offsets. Footprints conservatively include both paths of a branch. -/

namespace Kuno.Schedule
open Lang
variable {g : Shape}

structure Effects where
  reads : List Nat := []
  writes : List Nat := []
  loads : List Nat := []
  stores : List Nat := []
  tape : Bool := false
  fault : Bool := false
  exits : Bool := false
  deriving Repr

def Effects.merge (a b : Effects) : Effects where
  reads := (a.reads ++ b.reads).eraseDups
  writes := (a.writes ++ b.writes).eraseDups
  loads := (a.loads ++ b.loads).eraseDups
  stores := (a.stores ++ b.stores).eraseDups
  tape := a.tape || b.tape
  fault := a.fault || b.fault
  exits := a.exits || b.exits

private def reads (es : List (Expr 64 g)) : List Nat :=
  ((es.flatMap inputs).map Fin.val).eraseDups

private def guardReads : Test 64 g → List Nat
  | .lt a b | .eq a b => reads [a, b]
  | .neg t => guardReads t
  | .both p q => (guardReads p ++ guardReads q).eraseDups

def effects : Code g → Effects
  | .op .skip => {}
  | .op (.set x a) => { reads := reads [a], writes := [x] }
  | .op (.ctz x a) => { reads := reads [a], writes := [x], fault := true }
  | .op (.load x a i) => { reads := reads [i], writes := [x], loads := [a], fault := true }
  | .op (.store a i b) => { reads := reads [i,b], stores := [a], fault := true }
  | .op (.mulWide x y a b) => { reads := reads [a,b], writes := [x,y] }
  | .op (.divRem x y a b) => { reads := reads [a,b], writes := [x,y], fault := true }
  | .op (.ret _ es) => { reads := reads es, exits := true }
  | .read x _ es => { reads := reads es, writes := [x], tape := true, exits := true }
  | .seq a b => (effects a).merge (effects b)
  | .branch p a b => ({ reads := guardReads p } : Effects).merge
      ((effects a).merge (effects b))
  | .loop p a => (effects a).merge { reads := guardReads p }

def kind : Code g → String
  | .op .skip => "skip"
  | .op (.set ..) => "set"
  | .op (.ctz ..) => "ctz"
  | .op (.load ..) => "load"
  | .op (.store ..) => "store"
  | .op (.mulWide ..) => "mulWide"
  | .op (.divRem ..) => "divRem"
  | .op (.ret ..) => "return"
  | .read .. => "read"
  | .seq .. => "seq"
  | .branch .. => "branch"
  | .loop .. => "loop"

/-- Identify the midpoint recurrence by use of the guard slots. This is a
search hint only. The proof for each edit checks the actual subtree. -/
def searchRoles : Code g → Option (List (String × Nat))
  | .loop (.lt (.slot lo) (.slot hi))
      (.seq (.op (.set mid (.add (.slot l) (.shr (.sub (.slot h) (.slot l')) bits))))
        (.seq (.op (.load pivot _ (.slot m))) _)) =>
    if lo == l && lo == l' && hi == h && mid == m && bits.val == 1 then
      some [("lo", lo), ("hi", hi), ("mid", mid), ("pivot", pivot)]
    else none
  | _ => none

def roles (c : Code g) : List (String × Nat) :=
  let slots := (searchRoles c).getD []
  match c with
  | .loop p _ => ((guardReads p).take 1).map (fun i => ("guard", i)) ++ slots
  | _ => ((effects c).writes.take 1).map (fun i => ("dst", i))

/-- Enumerate occurrences in preorder. User predicates may inspect the entire subtree. -/
def walk (atPath : Path) (c : Code g) : List (Path × Code g) :=
  (atPath, c) :: match c with
    | .seq a b | .branch _ a b => walk (atPath ++ [.left]) a ++ walk (atPath ++ [.right]) b
    | .loop _ a => walk (atPath ++ [.body]) a
    | _ => []

def matchesKind (pattern : String) (c : Code g) : Bool :=
  kind c == pattern || (pattern == "search" && (searchRoles c).isSome)

def pathString (path : Path) : String :=
  String.ofList (path.map fun | .right => 'b' | _ => 'a')

end Kuno.Schedule
