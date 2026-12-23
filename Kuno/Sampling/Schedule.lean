import Kuno.Sampling.Fusion
import Kuno.Sampling.Lowering

/-!
# Checked schedules for fresh samplers

A focus carries the slots observable on exit and a proof that a local edit
can be plugged back into this program. Navigation and allocation can fail.
Only a rechecked program with all of its obligations discharged can be
exported as a plan. The public observation is control and all memory.
-/

namespace Kuno.Sampling
open Lang RelOL
open RelOL.Prob hiding Cmd

variable {w : Nat} {g : Shape} {a b : Cmd w g} {L M : Slots g}

/-- A local theorem can require more agreement on entry than the source
actually reads. Run the source from both inputs first, then apply the local
theorem at identical inputs. Only the demanded outputs must agree. -/
theorem Relates.atDemand (edit : a ≃[M] b) (sub : L ⊆ M) :
    Relates (LiveEq (a.liveIn L)) a b (LiveEq L) := by
  apply ofView
  intro s t h
  have left := frame a L s t h
  have right := edit t t (LiveEq.refl _ _)
  exact (coupled_eq_iff.mp (left.pushforward _ _ fun _ _ e => e.view_eq)).trans
    (coupled_eq_iff.mp (right.pushforward _ _ fun _ _ e => (e.mono sub).view_eq))

namespace Schedule

/-- All outstanding mathematical goals, in script order. -/
def Solved (goals : List Prop) := ∀ p ∈ goals, p

/-- An edit is checked against the *source* demand. This makes the proof
for an enclosing loop independent of the replacement's scratch writes. -/
structure Edit (src : Cmd w g) (live : Slots g) where
  out : Cmd w g
  goals : List Prop
  sound : Solved goals → Relates (LiveEq (src.liveIn live)) src out (LiveEq live)

namespace Edit

def left (b : Cmd w g) (e : Edit a (b.liveIn L)) : Edit (.seq a b) L :=
  ⟨.seq e.out b, e.goals, fun h => (e.sound h).suffix b⟩

def right (a : Cmd w g) (e : Edit b L) : Edit (.seq a b) L :=
  ⟨.seq a e.out, e.goals, fun h => (Relates.frame a _).seq (e.sound h)⟩

def yes (p : Test w g) (b : Cmd w g) (e : Edit a L) : Edit (.branch p a b) L :=
  ⟨.branch p e.out b, e.goals, fun h =>
    .branch (fun _ _ r => r.left.guard)
      (.consequence (fun _ _ r => r.1.right.left) (e.sound h) (fun _ _ r => r))
      (.consequence (fun _ _ r => r.1.right.right) (.frame b L) (fun _ _ r => r))⟩

def no (p : Test w g) (a : Cmd w g) (e : Edit b L) : Edit (.branch p a b) L :=
  ⟨.branch p a e.out, e.goals, fun h =>
    .branch (fun _ _ r => r.left.guard)
      (.consequence (fun _ _ r => r.1.right.left) (.frame a L) (fun _ _ r => r))
      (.consequence (fun _ _ r => r.1.right.right) (e.sound h) (fun _ _ r => r))⟩

def loop (p : Test w g) (e : Edit a ((Cmd.loop p a).liveIn L)) : Edit (.loop p a) L :=
  ⟨.loop p e.out, e.goals, by
    intro h
    let I := (Cmd.loop p a).liveIn L
    have inv : Demand.test p ∪ L ⊆ I ∧ a.liveIn I ⊆ I :=
      Demand.closed a.liveIn (g.slots + 1) (Demand.test p ∪ L)
    have body : a ≃[I] e.out :=
      .consequence (fun _ _ r => r.mono inv.2) (e.sound h) (fun _ _ r => r)
    exact .consequence (fun _ _ r => r)
      (.loopEdit (Finset.Subset.trans Finset.subset_union_left inv.1) body)
      (fun _ _ r => (r.mono inv.1).right)⟩

end Edit

/-- Paths distinguish sequence edges from branch edges. -/
inductive Edge where
  | first | next | yes | no | body
  deriving BEq, Repr, DecidableEq

abbrev Path := List Edge

/-- A position in one particular tree. The continuation rebuilds both
the enclosing command and its proof, with no caller-supplied invariant. -/
structure Focus (root : Cmd w g) where
  path : Path
  code : Cmd w g
  live : Slots g
  plug : Edit code live → Edit root ∅

private def visit {root : Cmd w g} (c : Cmd w g) (path : Path) (live : Slots g)
    (plug : Edit c live → Edit root ∅) : List (Focus root) :=
  ⟨path, c, live, plug⟩ :: match c with
    | .seq u v =>
      visit u (path ++ [.first]) (v.liveIn live) (fun e => plug (e.left v)) ++
      visit v (path ++ [.next]) live (fun e => plug (e.right u))
    | .branch p u v =>
      visit u (path ++ [.yes]) live (fun e => plug (e.yes p v)) ++
      visit v (path ++ [.no]) live (fun e => plug (e.no p u))
    | .loop p u =>
      visit u (path ++ [.body]) ((Cmd.loop p u).liveIn live) (fun e => plug (e.loop p))
    | _ => []

/-- Inspect every occurrence in source order, including nested branches and loops. -/
def inspect (c : Cmd w g) : List (Focus c) := visit c [] ∅ id

/-- Slots are typed indices, available as `sampler.slots.x` in named programs. -/
inductive Selector (g : Shape) where
  | draw (dst : Slot g)
  | assign (dst : Slot g)
  | store (dst : Buffer g)
  | branch
  | loop
  | exit (tag : String)

def Selector.matches (s : Selector g) (c : Cmd w g) : Bool :=
  match s, c with
  | .draw x, .uniform y .. | .draw x, .word y _ => x == y
  | .assign x, .op (.set y _) | .assign x, .op (.ctz y _) | .assign x, .op (.load y ..) => x == y
  | .assign x, .op (.mulWide y z ..) | .assign x, .op (.divRem y z ..) => x == y || x == z
  | .store x, .op (.store y ..) => x == y
  | .branch, .branch .. | .loop, .loop .. => true
  | .exit x, .op (.ret y _) => x == y
  | _, _ => false

/-- A name must denote exactly one occurrence unless an explicit zero-based
index is supplied. This prevents a second match from silently changing a plan. -/
def select (c : Cmd w g) (s : Selector g) (nth : Option Nat := none) :
    Except String (Focus c) :=
  let hits := (inspect c).filter fun f => s.matches f.code
  match nth, hits with
  | none, [f] => .ok f
  | none, [] => .error "no matching instruction"
  | none, _ => .error "ambiguous selection, specify the occurrence"
  | some i, _ => match hits[i]? with
    | some f => .ok f
    | none => .error "occurrence out of range"

/-! ## Editing the selected block -/

/-- The remaining mathematical obligation for an unrecognized second bound.
This tests only values reachable after the first successful draw. -/
def Positive (x : Slot g) (n : Nat) (e : Expr w g) : Prop :=
  ∀ s : State w g, s.active = true → ∀ i : Fin n,
    0 < (e.eval (accept s x i.val).store).toNat

private def needed (x : Slot g) (n : Nat) (e : Expr w g) : List Prop :=
  if e = .add (.slot x) (.lit 1) then []
  else match e with
    | .lit v => if 0 < v.toNat then [] else [Positive x n e]
    | _ => [Positive x n e]

private theorem positive {x : Slot g} {n : Nat} {e : Expr w g}
    (hn : 0 < n) (fit : n < 2 ^ w) (h : Solved (needed x n e)) : Positive x n e := by
  unfold needed at h
  split at h
  · subst e
    intro s _ i
    rw [Fusion.successor_value x s hn fit]
    exact Nat.succ_pos _
  · cases e with
    | lit v =>
      by_cases pos : 0 < v.toNat
      · exact fun _ _ _ => pos
      · exact h _ (by simp [pos])
    | _ => exact h _ (by simp)

/-- Only use local slots. The protected set includes inputs of the bound,
both destinations and everything observable after this pair. -/
private def available (keep : Slots g) : List {i : Slot g // i ∉ keep} :=
  ((List.finRange g.slots).drop g.args).filterMap fun i =>
    if h : i ∉ keep then some ⟨i, h⟩ else none

private theorem asWord (v : Word w) : BitVec.ofNat w v.toNat = v := by simp

private def check (p : Prop) [Decidable p] (msg : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error msg

private def fuse (L : Slots g) (x y : Slot g) (v : Word w) (e : Expr w g) (k : Nat) :
    Except String (Edit (.seq (.uniform x (.lit v)) (.uniform y e)) L) := do
  if let .lit b := e then
    if b == 0 then throw "second bound is zero"
  let ⟨hn⟩ ← check (0 < v.toNat) "first bound is zero"
  let ⟨hk⟩ ← check (0 < k) "fusion factor must be positive"
  let ⟨fit⟩ ← check (v.toNat * k < 2 ^ w)
    s!"fused bound {v.toNat} * {k} = {v.toNat * k} does not fit in {w} bits"
  let ⟨read⟩ ← check (y ∉ (inputs e).toFinset) "second bound reads its own destination"
  let M := insert x (insert y ((inputs e).toFinset ∪ L))
  let r :: z :: _ := available M
    | throw "fusion needs two dead local slots"
  let ⟨distinct⟩ ← check (r.val ≠ z.val) "duplicate scratch slot"
  return ⟨Fusion.fuse x y r.val z.val v.toNat k e, needed x v.toNat e, by
    intro h
    have safe : Fusion.Safe M y r.val z.val e := by
      refine ⟨r.property, z.property, fun eq => r.property (eq ▸ ?_), distinct, ?_⟩
      · simp [M]
      · intro i hi
        exact Finset.mem_erase.mpr ⟨fun eq => read (eq ▸ hi), by simp [M, hi]⟩
    have pos := positive hn ((Nat.le_mul_of_pos_right _ hk).trans_lt fit) h
    have edit := (Fusion.dependent x hn hk fit safe pos).atDemand
      (show L ⊆ M by intro i hi; simp [M, hi])
    simpa only [Fusion.separate, asWord] using edit⟩

private def pack (L : Slots g) (x y : Slot g) (v u : Word w) :
    Except String (Edit (.seq (.uniform x (.lit v)) (.uniform y (.lit u))) L) := do
  let ⟨hn⟩ ← check (0 < v.toNat) "first bound is zero"
  let ⟨hk⟩ ← check (0 < u.toNat) "second bound is zero"
  let ⟨fit⟩ ← check (v.toNat * u.toNat < 2 ^ w)
    "packed bound does not fit"
  unless x != y do throw "packing needs two distinct destinations"
  return ⟨Fusion.pack x y v.toNat u.toNat, [], by
    intro _
    have edit := (Fusion.packed x y hn hk fit).atDemand (Finset.Subset.refl L)
    simpa only [Fusion.separate, asWord] using edit⟩

/-- A pair at the head of a block is not usually a subtree. Splice in the
replacement in the same right-associated form produced by the parser. -/
private def withTail {x y : Slot g} {n m : Expr w g} {i j : OnEmpty w g}
    (tail : Cmd w g) (e : Edit (.seq (.uniform x n i) (.uniform y m j)) (tail.liveIn L)) :
    Edit (.seq (.uniform x n i) (.seq (.uniform y m j) tail)) L :=
  ⟨e.out.append tail, e.goals, fun h => (e.sound h).append (Relates.frame tail L)⟩

private def pair (k : Option Nat) (L : Slots g) : (u v : Cmd w g) →
    Except String (Edit (.seq u v) L)
  | .uniform x (.lit n) .unspecified, .uniform y e .unspecified =>
    match k with
    | some factor => fuse L x y n e factor
    | none => match e with
      | .lit m => pack L x y n m
      | _ => .error "packing requires a constant second bound"
  | .uniform _ _ (.need ..), _ | _, .uniform _ _ (.need ..) =>
    .error "fusion cannot replace an explicit checkpoint"
  | .uniform .., .uniform .. => .error "fusion requires a constant first bound"
  | _, _ => .error "expected two adjacent bounded draws"

-- Count only the top-level instructions flattened by Cmd.append.
private def blockSize : Cmd w g → Nat
  | .seq u v => blockSize u + blockSize v
  | _ => 1

private def editPair (k : Option Nat) (L : Slots g) : (c : Cmd w g) →
    Except String (Edit c L × Nat)
  | .seq (.uniform x n i) (.seq (.uniform y m j) tail) => do
    let edit ← pair k (tail.liveIn L) (.uniform x n i) (.uniform y m j)
    return (withTail tail edit, blockSize edit.out)
  | .seq u v => do
    let edit ← pair k L u v
    return (edit, blockSize edit.out)
  | _ => .error "expected a sequence of draws"

private def group (L : Slots g) : (c : Cmd w g) → Except String (Edit c L)
  | .loop p body => .ok ⟨.loop p (body.group p), [], by
      intro _ s t h
      rw [← Cmd.run_group]
      exact Relates.frame _ _ _ _ h⟩
  | _ => .error "expected a loop"

/-! ## Scheduling and certification -/

/-- A plan is for fresh input with the cursor hidden. It cannot be used as
a counting, finite-buffer or fixed-tape certificate. -/
structure Plan (source : Program w g) where
  target : Program w g
  correct : (Contract.closed (fun _ => True)).Equivalent source target

variable {p : Program w g}

/-- Restrict an unconditional schedule to the caller's input domain. -/
theorem Plan.on (plan : Plan p) (ok : Store w g → Prop) :
    (Contract.closed ok).Equivalent p plan.target :=
  fun s _ => plan.correct s trivial

/-- Compose independently checked schedules without exposing the intermediate law. -/
def Plan.follow (first : Plan p) (second : Plan first.target) : Plan p :=
  ⟨second.target, first.correct.trans second.correct⟩

open scoped ENNReal

/-- Optional word accounting for a plan. The law requires no performance
claim. A saving needs finite expected work and a terminating reference. -/
structure Plan.Saves (plan : Plan p) (ok : Store w g → Prop) (n : ℝ≥0∞) : Prop where
  total : ∀ s, ok s → Weight.IsProbability (p.law s)
  finite : ∀ s, ok s → p.words s ≠ ∞
  bound : ∀ s, ok s → plan.target.words s + n ≤ p.words s

variable {plan : Plan p} {ok : Store w g → Prop} {n m : ℝ≥0∞}

/-- Sum guaranteed savings when both stages have a cost certificate. -/
theorem Plan.Saves.follow {next : Plan plan.target}
    (first : plan.Saves ok n) (second : next.Saves ok m) :
    (plan.follow next).Saves ok (n + m) := by
  refine ⟨first.total, first.finite, fun s hs => ?_⟩
  rw [add_comm n m, ← add_assoc]
  exact (add_le_add (second.bound s hs) le_rfl).trans (first.bound s hs)

/-- Transfer an optional cost certificate to both checked word entries. -/
theorem Plan.Saves.lower {extra : Option String} {x y : Entry w (Lowering.frame g extra)}
    (cost : plan.Saves ok n) (left : p.lower? extra = some x)
    (right : plan.target.lower? extra = some y) :
    Logic.Improves (Contract.closed (fun t => ok (Lowering.trim t))).freshOnly
      x.body y.body n :=
  (plan.on ok).improves left right cost.total cost.finite cost.bound

/-- A session can carry open obligations. Only `finish` discharges them. -/
structure Session (source : Program w g) where
  current : Program w g := source
  cursors : List (String × Path) := []
  goals : List Prop := []
  proof : Solved goals → (Contract.closed (fun _ => True)).Equivalent source current

/-- Commands refer to names bound in the current tree. A fused pair uses a
constant factor and automatically recycles its conditional remainder. -/
inductive Command (g : Shape) where
  | find (name : String) (s : Selector g) (nth : Option Nat := none)
  | fuse (name : String) (factor : Nat)
  | pack (name : String)
  | group (name : String)

abbrev Script (g : Shape) := List (Command g)

namespace Session

def start (p : Program w g) : Session p where
  proof := fun _ => .refl p

def find (s : Session p) (name : String) (sel : Selector g) (nth : Option Nat := none) :
    Except String (Session p) := do
  if (s.cursors.lookup name).isSome then throw s!"duplicate cursor '{name}'"
  let f ← (select s.current.body sel nth).mapError fun msg => s!"'{name}': {msg}"
  return { s with cursors := (name, f.path) :: s.cursors }

private def path (s : Session p) (name : String) : Except String Path := do
  let some atPath := s.cursors.lookup name | throw s!"unknown or stale cursor '{name}'"
  return atPath

private def locate (s : Session p) (atPath : Path) : Except String (Focus s.current.body) := do
  let some f := (inspect s.current.body).find? (·.path == atPath) | throw "invalid cursor path"
  return f

/-- Look up a live cursor after any number of edits. -/
def focus (s : Session p) (name : String) : Except String (Focus s.current.body) := do
  s.locate (← s.path name)

/-- Keep disjoint selections and enclosing constructs. Within the changed
region retain only the paths with a unique surviving occurrence. -/
private def commit (s : Session p) (f : Focus s.current.body) (edit : Edit f.code f.live)
    (move : Path → Option Path) : Except String (Session p) := do
  let change := f.plug edit
  let ⟨checked⟩ ← check (change.out.valid = true) "replacement failed the program checker"
  let cursors := s.cursors.filterMap fun (name, old) =>
    if f.path.isPrefixOf old then
      (move (old.drop f.path.length)).map fun new => (name, f.path ++ new)
    else some (name, old)
  return {
    current := ⟨change.out, checked⟩
    cursors
    goals := s.goals ++ change.goals
    proof := fun h => (s.proof (fun q hq => h q (List.mem_append_left _ hq))).trans
      (Relates.close (fun _ _ => LiveEq.refl _ _)
        (change.sound fun q hq => h q (List.mem_append_right _ hq))) }

private def draws (s : Session p) (name : String) (k : Option Nat) : Except String (Session p) := do
  let atPath ← s.path name
  unless atPath.getLast? == some .first do throw "expected a draw followed by another draw"
  let f ← s.locate atPath.dropLast
  let (edit, size) ← (editPair k f.live f.code).mapError fun msg => s!"'{name}': {msg}"
  s.commit f edit fun
    | .next :: .next :: rest => some (List.replicate size .next ++ rest)
    | _ => none

def step (s : Session p) : Command g → Except String (Session p)
  | .find name sel nth => s.find name sel nth
  | .fuse name k => s.draws name (some k)
  | .pack name => s.draws name none
  | .group name => do
    let f ← s.focus name
    let edit ← group f.live f.code
    -- Grouping duplicates the body, so its descendants must be reselected.
    s.commit f edit fun path => if path.isEmpty then some [] else none

/-- Export the checked target and the composed theorem for the original source. -/
def finish (s : Session p) (h : Solved s.goals) : Plan p := ⟨s.current, s.proof h⟩

end Session

/-- Run a script without hiding failures or discharging its mathematical goals. -/
def run (p : Program w g) (script : Script g) : Except String (Session p) :=
  script.foldlM Session.step (Session.start p)

/-- Export only if the script has no unproved side conditions. -/
def checked (p : Program w g) (script : Script g) : Except String (Plan p) := do
  let s ← run p script
  let ⟨done⟩ ← check (s.goals.isEmpty = true) "unproved bound, use Session.finish"
  return s.finish (by simp [Solved, List.isEmpty_iff.mp done])

end Schedule

/-- Expose the residual goals of a concrete script for a manual proof. -/
def Program.prepare (p : Program w g) (script : Schedule.Script g)
    (ok : (Schedule.run p script).toOption.isSome := by decide +kernel) : Schedule.Session p :=
  (Schedule.run p script).toOption.get ok

/-- Apply a concrete schedule by kernel reduction. Simple bounds are automatic.
Use `Schedule.run` to inspect a rejection or an open positivity goal. -/
def Program.optimize (p : Program w g) (script : Schedule.Script g)
    (ok : (Schedule.checked p script).toOption.isSome := by decide +kernel) :
    Schedule.Plan p :=
  (Schedule.checked p script).toOption.get ok

end Kuno.Sampling
