import Kuno.Scheduling.Transforms
import Kuno.Compiler.Correctness

/-! # Liveness and private frame cells -/

/-!
## Backward liveness

Backward scalar liveness drives dead assignment elimination and regional
allocation. Only allocation uses cost estimates. The compiler simulation
covers any allocation, including empty regions.
-/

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
def transfers (x : Nat) : Code g → Nat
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

/-!
## Slot coloring

Greedy coloring of private scalar cells. The graph and the order are
heuristics. The simulation checks each actual write against its continuation,
including the next iteration of a loop.
-/

abbrev Homes (g : Shape) := Slot g → Slot g

def moveExpr (ρ : Homes g) : Expr 64 g → Expr 64 g
  | .slot x => .slot (ρ x)
  | .lit x => .lit x
  | .len a => .len a
  | .add a b => .add (moveExpr ρ a) (moveExpr ρ b)
  | .sub a b => .sub (moveExpr ρ a) (moveExpr ρ b)
  | .mask a b => .mask (moveExpr ρ a) (moveExpr ρ b)
  | .shr a n => .shr (moveExpr ρ a) n

def moveTest (ρ : Homes g) : Test 64 g → Test 64 g
  | .eq a b => .eq (moveExpr ρ a) (moveExpr ρ b)
  | .lt a b => .lt (moveExpr ρ a) (moveExpr ρ b)
  | .neg p => .neg (moveTest ρ p)
  | .both p q => .both (moveTest ρ p) (moveTest ρ q)

def moveOp (ρ : Homes g) : Op 64 g → Op 64 g
  | .skip => .skip
  | .set x a => .set (ρ x) (moveExpr ρ a)
  | .mulWide x y a b => .mulWide (ρ x) (ρ y) (moveExpr ρ a) (moveExpr ρ b)
  | .divRem x y a b => .divRem (ρ x) (ρ y) (moveExpr ρ a) (moveExpr ρ b)
  | .ctz x a => .ctz (ρ x) (moveExpr ρ a)
  | .load x b i => .load (ρ x) b (moveExpr ρ i)
  | .store b i a => .store b (moveExpr ρ i) (moveExpr ρ a)
  | .ret tag es => .ret tag (es.map (moveExpr ρ))

/-- A definition may overwrite a dying input, never a different live output. -/
def Separate (ρ : Homes g) (out : Live) (x : Slot g) :=
  ∀ i : Slot g, i.val ∈ out → x ≠ i → ρ x ≠ ρ i

instance (ρ : Homes g) (out : Live) (x : Slot g) : Decidable (Separate ρ out x) := by
  unfold Separate
  infer_instance

def safeOp (ρ : Homes g) (out : Live) : Op 64 g → Bool
  | .set x _ | .load x .. | .ctz x _ => decide (Separate ρ out x)
  | .mulWide x y .. | .divRem x y .. =>
    decide (Separate ρ out x) && decide (Separate ρ out y)
  | _ => true

structure Coloring where
  preferred : List Nat
  split : Bool := false
  deriving Repr

private structure Graph where
  edges : List (Nat × Nat) := []
  copies : List (Nat × Nat) := []

private def Graph.merge (a b : Graph) : Graph :=
  ⟨a.edges ++ b.edges, a.copies ++ b.copies⟩

/-- Include both destinations even if only one is live. They must be distinct
in a well-formed two-result instruction. -/
private def graph : Code g → Live → Graph
  | .seq a b, out => (graph a (backward true b out)).merge (graph b out)
  | .branch _ a b, out => (graph a out).merge (graph b out)
  | .loop p a, out => graph a (backward true (.loop p a) out)
  | c, out =>
    let ws := (effects c).writes
    let copies := match c with
      | .op (.set x (.slot y)) => [(x.val, y.val)]
      | _ => []
    ⟨ws.flatMap (fun x => (ws ++ out).map (x, ·)), copies⟩

private def neighbors (edges : List (Nat × Nat)) (x : Nat) : Live :=
  edges.filterMap fun (i,j) => if x == i then some j else if x == j then some i else none

/-- Color the hottest names first. A copy prefers its partner's cell if
available. At a split, keep every value crossing either boundary in place. -/
def color (cfg : Coloring) (c : Code g) (out : Live) (ρ : Homes g) : Homes g := Id.run do
  let frozen := union (backward true c out) out
  let net := graph c out
  let slots := List.finRange g.slots
  let order := (cfg.preferred ++ (effects c).writes).eraseDups
  let mut assigned := (slots.filter fun x => frozen.contains x.val).map (fun x => (x.val, ρ x))
  for x in order do
    if frozen.contains x then continue
    let occupied := (neighbors net.edges x).filterMap (fun y => assigned.lookup y)
    let affinity := (neighbors net.copies x).filterMap (fun y => assigned.lookup y)
    let choices := affinity ++ (cfg.preferred.filterMap fun i => slots[i]?) ++ slots
    if let some dst := choices.find? (fun y => !occupied.contains y) then
      assigned := (x, dst) :: assigned
  return fun x => (assigned.lookup x.val).getD (ρ x)

/-- This boundary check is independent of the allocator. -/
def localHomes (cfg : Option Coloring) (c : Code g) (out : Live) (ρ : Homes g) : Homes g :=
  match cfg with
  | none => ρ
  | some opt =>
    let chosen := color opt c out ρ
    let boundary := union (backward true c out) out
    fun x => if x.val ∈ boundary then ρ x else chosen x

def nested (cfg : Option Coloring) := cfg.filter Coloring.split

/-- Compute code and its write checks together. Only sequences introduce
local homes, so guards and loop back edges share a single assignment. -/
def place (cfg : Option Coloring) : Code g → Live → Homes g → Code g × Bool
  | .op op, out, ρ =>
    (.op (moveOp ρ (pruneOp out op)), safeOp ρ out op)
  | .read x k es, out, ρ =>
    (.read (ρ x) k (es.map (moveExpr ρ)), decide (Separate ρ out x))
  | .seq a b, out, ρ =>
    let σ := localHomes cfg (.seq a b) out ρ
    let l := place (nested cfg) a (backward true b out) σ
    let r := place (nested cfg) b out σ
    (.seq l.1 r.1, l.2 && r.2)
  | .branch p a b, out, ρ =>
    let l := place cfg a out ρ
    let r := place cfg b out ρ
    (.branch (moveTest ρ p) l.1 r.1, l.2 && r.2)
  | .loop p a, out, ρ =>
    let b := place cfg a (backward true (.loop p a) out) ρ
    (.loop (moveTest ρ p) b.1, b.2)

end Kuno.Schedule

/-!
## Dead assignments and scratch frames

Dead scalar elimination for the caller-visible contract. Only total,
pure operations can disappear. Tape, buffer and faulting operations stay.
-/

namespace Kuno.Schedule
open Lang
variable {g : Shape} {s t : State 64 g} {xs ys out : Live}

/-- The suffix and all public state agree even on a stopped path. -/
structure Agree (xs : Live) (s t : State 64 g) (ρ : Homes g := id) : Prop where
  ctrl : s.store.control = t.store.control
  mem : s.store.mem = t.store.mem
  cursor : s.cursor = t.cursor
  tape : s.tape = t.tape
  slots : s.active = true → ∀ i : Slot g, i.val ∈ xs → s.store.slot[i.val] = t.store.slot[(ρ i).val]

namespace Agree

theorem refl (s : State 64 g) (xs : Live) : Agree xs s s :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩

private theorem changeHomes {ρ σ : Homes g} (h : Agree xs s t ρ)
    (eq : ∀ i : Slot g, i.val ∈ xs → ρ i = σ i) : Agree xs s t σ :=
  { h with slots := fun a i hi =>
      (h.slots a i hi).trans (congrArg (fun x : Slot g => t.store.slot[x.val]) (eq i hi)) }

variable {ρ : Homes g}

private theorem weak (h : Agree xs s t ρ) (sub : ∀ i : Slot g, i.val ∈ ys → i.val ∈ xs) :
    Agree ys s t ρ :=
  { h with slots := fun a i hi => h.slots a i (sub i hi) }

private theorem active (h : Agree xs s t ρ) : s.active = t.active := by
  simp [State.active, h.ctrl]

private theorem stopped (h : Agree xs s t ρ) (hs : s.active = false) : Agree ys s t ρ :=
  { h with slots := by simp [hs] }

private theorem left (h : Agree (union xs ys) s t ρ) : Agree xs s t ρ :=
  h.weak (by simp [union]; grind)

private theorem right (h : Agree (union xs ys) s t ρ) : Agree ys s t ρ :=
  h.weak (by simp [union]; grind)

private theorem values (h : Agree xs s t ρ) (hs : s.active = true) (a : Expr 64 g)
    (need : ∀ i ∈ inputs a, i.val ∈ xs) : a.eval s.store = (moveExpr ρ a).eval t.store := by
  induction a <;> simp only [moveExpr]
  case lit => rfl
  case slot i => exact h.slots hs i (need i List.mem_cons_self)
  case len => simp [Expr.eval, h.mem]
  case shr ih => rw [Expr.eval, ih need, Expr.eval]
  all_goals
    rename_i l r
    rw [Expr.eval, l (fun i hi => need i (List.mem_append_left _ hi)),
      r (fun i hi => need i (List.mem_append_right _ hi)), Expr.eval]

private theorem fields {es : List (Expr 64 g)} (h : Agree (reads es) s t ρ) (hs : s.active = true) :
    es.map (Expr.eval s.store) = (es.map (moveExpr ρ)).map (Expr.eval t.store) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro a ha
  exact h.values hs a (fun i hi => by
    unfold reads
    rw [List.mem_eraseDups]
    exact List.mem_map_of_mem (List.mem_flatMap.mpr ⟨a, ha, hi⟩))

private theorem test {q : Test 64 g} (h : Agree (guardReads q) s t ρ) :
    q.holds s = (moveTest ρ q).holds t := by
  unfold Test.holds
  rw [← h.active]
  cases hs : s.active with
  | false => rfl
  | true =>
    simp only [Bool.true_and]
    induction q with
    | eq a b | lt a b =>
      have vals := fields (es := [a,b]) h hs
      simp only [List.map_cons, List.cons.injEq] at vals
      rw [moveTest, Test.eval, vals.1, vals.2.1, Test.eval]
    | neg _ ih => rw [moveTest, Test.eval, ih h, Test.eval]
    | both _ _ ia ib =>
      rw [moveTest, Test.eval, ia h.left, ib h.right, Test.eval]

private def before (out : Live) (x : Slot g) := out.filter fun i => i != x.val

private theorem put {x : Slot g} (h : Agree (before out x) s t ρ) (sep : Separate ρ out x) (v : Word 64) :
    Agree out {s with store := s.store.put x v} {t with store := t.store.put (ρ x) v} ρ := by
  refine ⟨h.ctrl, h.mem, h.cursor, h.tape, ?_⟩
  intro hs i hi
  by_cases eq : x = i
  · subst i; simp [Store.put]
  have ne : x.val ≠ i.val := fun e => eq (Fin.ext e)
  have diff : (ρ x).val ≠ (ρ i).val := fun e => sep i hi eq (Fin.ext e)
  simpa [Store.put, Vector.getElem_set_ne x.isLt i.isLt ne,
    Vector.getElem_set_ne (ρ x).isLt (ρ i).isLt diff] using
    h.slots hs i (by simp [before, hi, Ne.symm ne])

private theorem drop {x : Slot g} (h : Agree (before out x) s t ρ) (unused : x.val ∉ out) (v : Word 64) :
    Agree out {s with store := s.store.put x v} t ρ := by
  refine ⟨h.ctrl, h.mem, h.cursor, h.tape, ?_⟩
  intro hs i hi
  have ne : x.val ≠ i.val := by grind
  simpa [Store.put, Vector.getElem_set_ne x.isLt i.isLt ne] using
    h.slots hs i (by simp [before, hi, Ne.symm ne])

private theorem pair {x y : Slot g}
    (h : Agree (union xs (out.filter fun i => ![x.val,y.val].contains i)) s t ρ) :
    Agree (before (before out y) x) s t ρ := by
  apply h.right.weak
  simp [before]

private theorem single {x : Slot g}
    (h : Agree (union xs (out.filter fun i => ![x.val].contains i)) s t ρ) :
    Agree (before out x) s t ρ := by
  apply h.right.weak
  simp [before]

private theorem finished (h : Agree xs s t ρ) (ctrl : Control 64) (off : (ctrl == .running) = false) :
    Agree out {s with store := {s.store with control := ctrl}}
      {t with store := {t.store with control := ctrl}} ρ :=
  ⟨rfl, h.mem, h.cursor, h.tape, by simp [State.active, off]⟩

private theorem op {a : Op 64 g} (h : Agree (backward true (.op a) out) s t ρ) :
    (safe : safeOp ρ out a = true) → Agree out (s.perform a) (t.perform (moveOp ρ (pruneOp out a))) ρ := by
  intro safe
  simp only [State.perform, ← h.active]
  split
  case isFalse h' => exact h.stopped (Bool.eq_false_iff.mpr h')
  rename_i hs
  cases a <;> simp only [backward, effects, pruneOp, ↓reduceIte] at h <;>
    simp only [safeOp, Bool.and_eq_true, decide_eq_true_eq] at safe <;> simp only [pruneOp, moveOp, Op.eval]
  case skip => exact h.right.weak (by simp)
  case set x a =>
    by_cases used : x.val ∈ out <;> simp only [used, ↓reduceIte, effects] at h ⊢
    · have eq := fields (es := [a]) h.left hs
      simp only [List.map_cons, List.cons.injEq] at eq
      rw [eq.1]
      exact h.single.put safe _
    · exact h.single.drop used _
  case mulWide x y a b =>
    by_cases used : x.val ∈ out ∨ y.val ∈ out <;> simp only [used, ↓reduceIte, effects] at h ⊢
    · have eq := fields (es := [a,b]) h.left hs
      simp only [List.map_cons, List.cons.injEq] at eq
      rw [eq.1, eq.2.1]
      exact (h.pair.put (fun i hi => safe.1 i (List.mem_filter.mp hi).1) _).put safe.2 _
    · obtain ⟨ux, uy⟩ := not_or.mp used
      exact (h.pair.drop (by simp [before, ux]) _).drop uy _
  case divRem x y a b =>
    have eq := fields (es := [a,b]) h.left hs
    simp only [List.map_cons, List.cons.injEq] at eq
    rw [eq.1, eq.2.1]
    split
    · refine h.finished _ ?_ <;> rfl
    · exact (h.pair.put (fun i hi => safe.1 i (List.mem_filter.mp hi).1) _).put safe.2 _
  case ctz x a =>
    have eq := fields (es := [a]) h.left hs
    simp only [List.map_cons, List.cons.injEq] at eq
    rw [eq.1]
    split
    · refine h.finished _ ?_ <;> rfl
    · exact h.single.put safe _
  case load x a i =>
    have eq := fields (es := [i]) h.left hs
    simp only [List.map_cons, List.cons.injEq] at eq
    rw [eq.1, h.mem]
    split
    · exact h.single.put safe _
    · exact ⟨rfl, rfl, h.cursor, h.tape, by simp [State.active]⟩
  case store a i v =>
    have eq := fields (es := [i,v]) h.left hs
    simp only [List.map_cons, List.cons.injEq] at eq
    rw [eq.1, eq.2.1, h.mem]
    split
    · exact ⟨rfl, rfl, h.cursor, h.tape, by simp [State.active]⟩
    split
    · exact ⟨h.ctrl, rfl, h.cursor, h.tape, (h.right.weak (ys := out) (by simp)).slots⟩
    · exact ⟨rfl, rfl, h.cursor, h.tape, by simp [State.active]⟩
  case ret tag es =>
    rw [h.fields hs]
    refine h.finished _ ?_ <;> rfl

private theorem read {x : Slot g} {tag : String} {es : List (Expr 64 g)}
    (h : Agree (backward true (.read x tag es) out) s t ρ) :
    (sep : Separate ρ out x) → Agree out (s.read x tag es) (t.read (ρ x) tag (es.map (moveExpr ρ))) ρ := by
  intro sep
  simp only [State.read, ← h.active]
  split
  case isFalse hs => exact h.stopped (Bool.eq_false_iff.mpr hs)
  rename_i hs
  simp only [backward, effects] at h
  rw [h.tape]
  split
  · rw [fields (es := es) h.left hs]
    exact ⟨rfl, h.mem, h.cursor, rfl, by simp [State.active]⟩
  · rename_i u us _
    exact ⟨h.ctrl, h.mem, congrArg (· + 1) h.cursor, rfl, (h.single.put sep (.ofFin u)).slots⟩

end Agree

/-- Even if the heuristic exhausts its fuel, the loop invariant includes
every slot needed by the guard, continuation and next iteration. -/
private theorem fixClosed (step : Live → Live) (n : Nat) (i : Slot g)
    (h : i.val ∈ xs ∨ i.val ∈ step (fixLive g.slots step n xs)) :
    i.val ∈ fixLive g.slots step n xs := by
  induction n generalizing xs with
  | zero => exact List.mem_range.mpr i.isLt
  | succ n ih =>
    simp only [fixLive] at h ⊢
    split at h
    · rename_i fixed
      rw [ite_eq_left fixed]
      exact h.elim id fun hi => by simpa using List.all_eq_true.mp fixed _ hi
    · rename_i more
      rw [ite_eq_right more]
      exact ih (h.imp_left fun hi => by simp [union, hi])

private theorem loopAgree {ρ : Homes g} {q : Test 64 g} {a : Code g}
    (h : Agree (backward true (.loop q a) out) s t ρ) :
    Agree (guardReads q) s t ρ ∧ Agree out s t ρ ∧
    Agree (backward true a (backward true (.loop q a) out)) s t ρ := by
  simp only [backward] at h ⊢
  exact ⟨h.weak fun i hi => fixClosed _ _ i (.inl (by simp [union, hi])),
    h.weak fun i hi => fixClosed _ _ i (.inl (by simp [union, hi])),
    h.weak fun i hi => fixClosed _ _ i (.inr hi)⟩

private theorem boundary {ρ : Homes g} {cfg : Option Coloring} {c : Code g}
    (i : Slot g) (hi : i.val ∈ backward true c out ∨ i.val ∈ out) :
    localHomes cfg c out ρ i = ρ i := by
  cases cfg <;> simp [localHomes, union, hi]

/-- Per-tape simulation. A scoped assignment is used on both sides of a
sequence. The allocator need not be trusted, even at a nested split. -/
theorem place_correct {c : Code g} {u : State 64 g} {ρ : Homes g} {cfg : Option Coloring}
    (run : Exec c s u) (h : Agree (backward true c out) s t ρ)
    (ok : (place cfg c out ρ).2 = true) :
    ∃ v, Exec (place cfg c out ρ).1 t v ∧ Agree out u v ρ := by
  induction run generalizing t out ρ cfg with
  | op => exact ⟨_, .op .., h.op ok⟩
  | read => exact ⟨_, .read .., h.read (of_decide_eq_true ok)⟩
  | @seq a b _ _ _ _ _ ia ib =>
    have start := h.changeHomes (σ := localHomes cfg (.seq a b) out ρ)
      (fun i hi => (boundary i (.inl hi)).symm)
    simp only [place, Bool.and_eq_true] at ok
    obtain ⟨_, ra, ha⟩ := ia start ok.1
    obtain ⟨_, rb, hb⟩ := ib ha ok.2
    exact ⟨_, .seq ra rb, hb.changeHomes (fun i hi => boundary i (.inr hi))⟩
  | yes hp _ ih =>
    simp only [backward] at h
    simp only [place, Bool.and_eq_true] at ok
    obtain ⟨_, ra, ha⟩ := ih h.right.left ok.1
    exact ⟨_, .yes (h.left.test.symm.trans hp) ra, ha⟩
  | no hp _ ih =>
    simp only [backward] at h
    simp only [place, Bool.and_eq_true] at ok
    obtain ⟨_, rb, hb⟩ := ih h.right.right ok.2
    exact ⟨_, .no (h.left.test.symm.trans hp) rb, hb⟩
  | stop hp =>
    obtain ⟨guard, done, _⟩ := loopAgree h
    exact ⟨_, .stop (guard.test.symm.trans hp), done⟩
  | step hp _ _ body again =>
    obtain ⟨guard, _, before⟩ := loopAgree h
    have cont := ok
    rw [place] at ok
    obtain ⟨_, ra, ha⟩ := body before ok
    obtain ⟨_, rb, hb⟩ := again ha cont
    exact ⟨_, .step (guard.test.symm.trans hp) ra rb, hb⟩

def prune (c : Code g) (out : Live) := (place none c out id).1

private theorem unchanged (c : Code g) (out : Live) : (place none c out id).2 = true := by
  have sep : ∀ (ys : Live) (x : Slot g), Separate id ys x := fun _ _ _ _ ne => ne
  induction c generalizing out with
  | op a => cases a <;> simp [place, safeOp, sep]
  | read => simp [place, sep]
  | seq _ _ ia ib | branch _ _ _ ia ib => simp [place, localHomes, nested, ia, ib]
  | loop _ _ ih => simp [place, ih]

theorem prune_correct {c : Code g} {u : State 64 g}
    (run : Exec c s u) (h : Agree (backward true c out) s t) :
    ∃ v, Exec (prune c out) t v ∧ Agree out u v :=
  place_correct run h (unchanged ..)

open Compiler

/-- Recheck definite initialization and the original frame capacity after
pruning. A conservative rejection keeps the already checked original tree. -/
structure Pruned (f : Entry 64 g) where
  entry : Entry 64 g
  applied : Bool
  fits : budget entry.body ≤ budget f.body
  sound : ∀ {s t}, Exec f.body s t → ∃ u, Exec entry.body s u ∧ Agree [] t u

def eliminate (f : Entry 64 g) (cfg : Option Coloring := none) : Pruned f :=
  let ρ := localHomes cfg f.body [] id
  let result := place (nested cfg) f.body [] ρ
  let c := result.1
  if ok : c.valid = true ∧ budget c ≤ budget f.body ∧ result.2 = true then
    ⟨⟨c, ok.1⟩, true, ok.2.1, by
      intro s t run
      have start : Agree (backward true f.body []) s s ρ :=
        (Agree.refl ..).changeHomes (fun i hi => (boundary i (.inl hi)).symm)
      obtain ⟨v, exec, eq⟩ := place_correct run start ok.2.2
      exact ⟨v, exec, eq.changeHomes (by simp)⟩⟩
  else ⟨f, false, Nat.le_refl _, fun run => ⟨_, run, .refl ..⟩⟩

theorem Agree.final {e : Env g} {m : MachineData} (h : Agree xs s t)
    (post : Final e t m true) : Final e s m true := by
  refine ⟨post.stack, post.direction, post.preserved, h.ctrl.symm ▸ post.code,
    h.cursor.symm ▸ post.cursor, ?_, ?_⟩
  · rw [h.ctrl]; exact post.fields
  · obtain ⟨_, _, _, _, _, _, _, size, data, _, _, count, tape⟩ := post.memory
    rw [← h.mem] at size data
    rw [← h.cursor, ← h.tape] at count tape
    exact { post.memory with size, data, count, tape, slot := by simp [privateCells] }

end Kuno.Schedule
