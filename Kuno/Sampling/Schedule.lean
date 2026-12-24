import Kuno.Sampling.Cache
import Kuno.Sampling.Transforms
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
  exact fromSame fun s => (edit s s (LiveEq.refl _ _)).mono fun _ _ h => h.mono sub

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

/-! ## Local rule interface -/

/-- The region offered to a matcher. An adjacent pair starts at the named
instruction, even when the second instruction has a continuation. A loop
edit keeps the header cursor and invalidates the body's cursors. -/
inductive Region where
  | node | adjacent | loop

/-- A parameterized rule inspects a fragment and its demanded outputs.
On success it constructs replacement syntax, residual goals and a proof.
The scheduler owns the surrounding program, cursors and validity check. -/
structure Rule (g : Shape) where
  region : Region
  rewrite : ∀ {w : Nat} (live : Slots g) (src : Cmd w g), Except String (Edit src live)

/-- A rule with all side conditions discharged at the match site. -/
def Edit.proved (out : Cmd w g)
    (proof : Relates (LiveEq (a.liveIn L)) a out (LiveEq L)) : Edit a L :=
  ⟨out, [], fun _ => proof⟩

/-- Recover decidable evidence for a rule or report why matching failed. -/
def Rule.check (p : Prop) [Decidable p] (msg : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error msg

open Rule (check)

/-- The remaining mathematical obligation for an unrecognized second bound.
This tests only values reachable after the first successful draw. -/
def Positive (x : Slot g) (n : Nat) (e : Expr w g) : Prop :=
  ∀ s : State w g, s.active = true → ∀ i : Fin n,
    0 < (e.eval (accept s x i.val).store).toNat

/-- Adapt a theorem about concrete syntax into a reusable edit. The
scheduler checks the width, matched code and all live outputs. -/
def Rule.ofProof (region : Region) (src out : Cmd w g) (kept : Slots g)
    (proof : src ≃[kept] out) : Rule g where
  region := region
  rewrite {bits} live candidate := by
    by_cases width : bits = w
    · subst bits
      by_cases hit : candidate = src
      · subst candidate
        exact do
          let ⟨ok⟩ ← check (live ⊆ kept) "replacement would discard a live output"
          return .proved out (proof.atDemand ok)
      · exact .error "selected code does not match the rule"
    · exact .error "rule has a different word width"

/-! ## Certifying bounds without enumerating the first draw -/

/-- Inclusive interval of a machine expression. If an addition or
subtraction might wrap, fall back to the entire word range. -/
def bounds (upper : Slot g → Nat) : Expr w g → Nat × Nat
  | .slot i => (0, upper i)
  | .lit v => (v.toNat, v.toNat)
  | .len _ => (0, 2^w - 1)
  | .add a b =>
    let u := bounds upper a
    let v := bounds upper b
    if u.2 + v.2 < 2^w then (u.1 + v.1, u.2 + v.2) else (0, 2^w - 1)
  | .sub a b =>
    let u := bounds upper a
    let v := bounds upper b
    if v.2 ≤ u.1 then (u.1 - v.2, u.2 - v.1) else (0, 2^w - 1)
  | .mask a b => (0, min (bounds upper a).2 (bounds upper b).2)
  | .shr e d =>
    let u := bounds upper e
    (u.1 / 2^d.val, u.2 / 2^d.val)

/-- Every machine value is in the interval computed from slot limits. -/
theorem bounds_sound {upper : Slot g → Nat} (s : Store w g)
    (ok : ∀ i : Slot g, s.slot[i.val].toNat ≤ upper i) (e : Expr w g) :
    (bounds upper e).1 ≤ (e.eval s).toNat ∧ (e.eval s).toNat ≤ (bounds upper e).2 := by
  have full (x : Word w) : 0 ≤ x.toNat ∧ x.toNat ≤ 2^w - 1 :=
    ⟨Nat.zero_le _, Nat.le_sub_one_of_lt x.isLt⟩
  induction e with
  | slot i => exact ⟨Nat.zero_le _, ok i⟩
  | lit => exact ⟨le_rfl, le_rfl⟩
  | len => exact full _
  | add a b ia ib =>
    simp only [bounds, Expr.eval]
    split
    · rename_i fit
      have high := Nat.add_le_add ia.2 ib.2
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (high.trans_lt fit)]
      exact ⟨Nat.add_le_add ia.1 ib.1, high⟩
    · exact full _
  | sub a b ia ib =>
    simp only [bounds, Expr.eval]
    split
    · rename_i fit
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact ib.2.trans (fit.trans ia.1))]
      exact ⟨tsub_le_tsub ia.1 ib.2, tsub_le_tsub ia.2 ib.1⟩
    · exact full _
  | mask _ _ ia ib =>
    rw [Expr.eval, BitVec.toNat_and]
    exact ⟨Nat.zero_le _, le_min (Nat.and_le_left.trans ia.2) (Nat.and_le_right.trans ib.2)⟩
  | shr _ _ ih =>
    rw [Expr.eval, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact ⟨Nat.div_le_div_right ih.1, Nat.div_le_div_right ih.2⟩

private def limit (w : Nat) (x : Slot g) (n : Nat) (i : Slot g) :=
  if i = x then n - 1 else 2^w - 1

private def needed (x : Slot g) (n : Nat) (e : Expr w g) : List Prop :=
  if 0 < (bounds (limit w x n) e).1 then [] else [Positive x n e]

private theorem positive {x : Slot g} {n : Nat} {e : Expr w g}
    (fit : n < 2 ^ w) (h : Solved (needed x n e)) : Positive x n e := by
  unfold needed at h
  split at h
  · rename_i pos
    intro s _ j
    refine pos.trans_le (bounds_sound _ ?_ e).1
    intro i
    unfold limit
    split
    · subst i
      rw [accept_value _ _ (j.isLt.trans fit)]
      exact Nat.le_sub_one_of_lt j.isLt
    · exact Nat.le_sub_one_of_lt (BitVec.isLt _)
  · exact h _ (by simp)

/-- Only use local slots. The protected set includes inputs of the bound,
both destinations and everything observable after this pair. -/
private def available (keep : Slots g) : List {i : Slot g // i ∉ keep} :=
  ((List.finRange g.slots).drop g.args).filterMap fun i =>
    if h : i ∉ keep then some ⟨i, h⟩ else none

private theorem asWord (v : Word w) : BitVec.ofNat w v.toNat = v := by simp

private def fuseEdit (L : Slots g) (x y : Slot g) (v : Word w) (e : Expr w g) (k : Nat) :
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
    have pos := positive ((Nat.le_mul_of_pos_right _ hk).trans_lt fit) h
    have edit := (Fusion.dependent x hn hk fit safe pos).atDemand
      (show L ⊆ M by intro i hi; simp [M, hi])
    simpa only [Fusion.separate, asWord] using edit⟩

private def packEdit (L : Slots g) (x y : Slot g) (v u : Word w) :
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

/-- Fuse two neighboring open draws and use the residual for the second
answer. A nonstandard dependent bound can leave a positivity goal. -/
def Rule.fuse (k : Nat) : Rule g where
  region := .adjacent
  rewrite L
    | .seq (.uniform x (.lit n) .unspecified) (.uniform y e .unspecified) =>
      fuseEdit L x y n e k
    | .seq (.uniform _ _ (.need ..)) _ | .seq _ (.uniform _ _ (.need ..)) =>
      .error "fusion cannot replace an explicit checkpoint"
    | .seq (.uniform ..) (.uniform ..) => .error "fusion requires a constant first bound"
    | _ => .error "expected two adjacent bounded draws"

/-- Decode an independent pair from one rank. -/
def Rule.pack : Rule g where
  region := .adjacent
  rewrite L
    | .seq (.uniform x (.lit n) .unspecified) (.uniform y (.lit m) .unspecified) =>
      packEdit L x y n m
    | .seq (.uniform _ _ (.need ..)) _ | .seq _ (.uniform _ _ (.need ..)) =>
      .error "packing cannot replace an explicit checkpoint"
    | _ => .error "packing requires two adjacent constant bounds"

/-- Remove a draw only when the bound is definitely positive and the
continuation, including its exceptional paths, cannot read the answer. -/
def Rule.drop : Rule g where
  region := .node
  rewrite L
    | .uniform x (.lit v) .unspecified => do
      let ⟨pos⟩ ← check (0 < v.toNat) "draw may fault"
      let ⟨dead⟩ ← check (x ∉ L) "draw is still live"
      return .proved (.op .skip) (Transform.drop x v pos dead)
    | _ => .error "expected a positive constant draw without a checkpoint"

/-- Sink a draw through an independent branch, removing it on unused paths. -/
def Rule.delay : Rule g where
  region := .adjacent
  rewrite L
    | .seq (.uniform x (.lit v) .unspecified) (.branch p a b) => do
      let ⟨pos⟩ ← check (0 < v.toNat) "draw may fault"
      let ⟨free⟩ ← check (x ∉ Demand.test p) "guard reads the draw"
      if x ∈ a.liveIn L ∧ x ∈ b.liveIn L then throw "both branches need the draw"
      return .proved _ (Transform.delay x v pos p free a b L)
    | _ => .error "expected a constant open draw followed by a branch"

private def needsPositive (e : Expr w g) : List Prop :=
  if 0 < (bounds (fun _ => 2^w - 1) e).1 then []
  else [∀ s : Store w g, 0 < (e.eval s).toNat]

private theorem isPositive (e : Expr w g) (h : Solved (needsPositive e)) (s : Store w g) :
    0 < (e.eval s).toNat := by
  unfold needsPositive at h
  split at h
  · rename_i pos
    exact pos.trans_le (bounds_sound s (fun _ => Nat.le_sub_one_of_lt (BitVec.isLt _)) e).1
  · exact h _ (List.mem_singleton_self _) s

/-- Exchange neighboring draws. Neither bound may depend on the other
answer. Unrecognized bounds leave explicit positivity obligations. -/
def Rule.swap : Rule g where
  region := .adjacent
  rewrite L
    | .seq (.uniform x e .unspecified) (.uniform y f .unspecified) => do
      let ⟨ne⟩ ← check (x ≠ y) "the draws overwrite the same slot"
      let ⟨l⟩ ← check (y ∉ inputs e) "first bound reads the second destination"
      let ⟨r⟩ ← check (x ∉ inputs f) "second bound depends on the first answer"
      return ⟨.seq (.uniform y f) (.uniform x e), needsPositive e ++ needsPositive f, fun h =>
        Transform.swap x y ne e f l r (fun s =>
          ⟨isPositive e (fun q hq => h q (List.mem_append_left _ hq)) s,
           isPositive f (fun q hq => h q (List.mem_append_right _ hq)) s⟩) L⟩
    | _ => .error "expected two open draws"

/-- Divide a ticket range and all its observed cutoffs by a common factor. -/
def Rule.compress (k : Nat) : Rule g where
  region := .adjacent
  rewrite L
    | .seq (.uniform x (.lit v) .unspecified) a => do
      let ⟨hk⟩ ← check (1 < k) "compression needs a factor above one"
      let ⟨pos⟩ ← check (0 < v.toNat) "draw may fault"
      let ⟨dv⟩ ← check (k ∣ v.toNat) "ticket count is not divisible by the factor"
      unless x ∈ a.liveIn L do throw "ticket is unused"
      let tree ← Transform.scale x (Nat.zero_lt_of_lt hk) L a
      return .proved _ (Transform.compress v pos (Nat.zero_lt_of_lt hk) dv tree)
    | _ => .error "expected a constant open draw followed by a ticket tree"

/-- Replace division and remainder by a right shift and a low-bit mask. -/
def Rule.shift : Rule g where
  region := .node
  rewrite {w} L
    | .op (.divRem q r e (.lit v)) => do
      let d := v.toNat.log2
      let ⟨fit⟩ ← check (d < w) "shift exceeds word width"
      let ⟨power⟩ ← check (v.toNat = 2 ^ d) "divisor is not a power of two"
      let ⟨free⟩ ← check (r ∉ inputs e) "remainder would overwrite the numerator"
      let ⟨ne⟩ ← check (q ≠ r) "division destinations must differ"
      return .proved _ (Transform.shift_correct q r e v ⟨d, fit⟩ power free ne L)
    | _ => .error "expected division by a constant"

/-- Duplicate one visit, rechecking the guard before the second. -/
def Rule.group : Rule g where
  region := .loop
  rewrite L
    | .loop p body => .ok (.proved (.loop p (body.group p)) (by
        intro s t h
        rw [← Cmd.run_group]
        exact Relates.frame _ _ _ _ h))
    | _ => .error "expected a loop"

/-- Prefetch the next loop answer. The slot must remain private and
unmodified across an entire visit, including nested branches and loops. -/
private def batchEdit (p : Test w g) (x : Slot g) (v : Word w) (c : Cmd w g)
    (L : Slots g) (k : Nat) :
    Except String (Edit (.loop p (Prefetch.visit x v c)) L) := do
  let ⟨pos⟩ ← check (0 < v.toNat) "first bound is zero"
  let ⟨hk⟩ ← check (0 < k) "cache factor must be positive"
  let ⟨fit⟩ ← check (v.toNat * k < 2 ^ w) "paired loop bound does not fit"
  let body := Prefetch.visit x v c
  let I := (Cmd.loop p body).liveIn L
  let keep := insert x (I ∪ c.liveIn I)
  let some r := (available keep).find? fun i => decide (.slot i.val ∉ c.writes)
    | throw "batching needs one private local untouched by the loop"
  let ⟨stable⟩ ← check (.slot r.val ∉ c.writes) "loop overwrites the cached answer"
  have inv : Demand.test p ∪ L ⊆ I ∧ body.liveIn I ⊆ I :=
    Demand.closed body.liveIn (g.slots + 1) (Demand.test p ∪ L)
  have safe : Prefetch.Safe p x r.val c I := by
    refine ⟨Finset.Subset.trans Finset.subset_union_left inv.1, ?_, ?_, stable, ?_⟩
    · simpa [body, Prefetch.visit, Cmd.liveIn, inputs, Demand.checkpoint] using inv.2
    · exact fun h => r.property (by simp [keep, h])
    · exact fun h => r.property (by simp [keep, h])
  if eq : k = v.toNat then
    return .proved (.loop p (Prefetch.batch p x r.val v c)) (by
      subst k
      exact .consequence (fun _ _ h => h) (Prefetch.loop safe pos fit)
        (fun _ _ h => (h.mono inv.1).right))
  -- The quotient temporary is needed only after the guard. The first
  -- client may write it, unlike the rank that lives across both visits.
  let z :: _ := available (insert r.val keep)
    | throw "recycling needs a second dead local for division"
  have free : z.val ∉ c.liveIn I := fun h => z.property (by simp [keep, h])
  have ne : r.val ≠ z.val := fun h => z.property (by simp [h])
  return .proved (.loop p (Prefetch.recycle p x r.val z.val v k c)) (by
    exact .consequence (fun _ _ h => h) (Prefetch.recycle_loop safe free ne pos hk fit)
      (fun _ _ h => (h.mono inv.1).right))

private def cacheRule (factor : Option Nat) : Rule g where
  region := .loop
  rewrite L
    | .loop p (.seq (.uniform x (.lit v) .unspecified) c) =>
      batchEdit p x v c L (factor.getD v.toNat)
    | _ => .error "expected a loop starting with an open constant draw"

/-- Batch a loop beginning with an open constant draw. Reapplying this
rule doubles the batch again when the range and private frame permit it. -/
def Rule.batch : Rule g := cacheRule none

/-- Cache one of k ranks across the first visit. Use the complete blocks
on the second visit and refill on the tail. -/
def Rule.recycle (k : Nat) : Rule g := cacheRule (some k)

/-- Restore the unchanged suffix, including when a branch or assignment
occupies the second position. Surface blocks associate to the right. -/
private def withTail {u v : Cmd w g} (tail : Cmd w g) (e : Edit (.seq u v) (tail.liveIn L)) :
    Edit (.seq u (.seq v tail)) L :=
  ⟨e.out.append tail, e.goals, by
    intro h s t hs
    have same : (u.seq (v.seq tail)).run s = ((u.seq v).append tail).run s := by
      rw [Cmd.run_append]
      exact (Weight.bind_assoc (u.run s) v.run tail.run).symm
    rw [same]
    exact (e.sound h).append (Relates.frame tail L) s t hs⟩

private def blockSize : Cmd w g → Nat
  | .seq u v => blockSize u + blockSize v
  | _ => 1

private def editPair (rule : Rule g) (L : Slots g) : (c : Cmd w g) →
    Except String (Edit c L × Nat)
  | .seq u (.seq v tail) => do
    let edit ← rule.rewrite (tail.liveIn L) (.seq u v)
    return (withTail tail edit, blockSize edit.out)
  | .seq u v => do
    let edit ← rule.rewrite L (.seq u v)
    return (edit, blockSize edit.out)
  | _ => .error "expected two adjacent instructions"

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
  | applyRule (name : String) (rule : Rule g)

def Command.fuse (name : String) (factor : Nat) : Command g := .applyRule name (.fuse factor)
def Command.pack (name : String) : Command g := .applyRule name .pack
def Command.group (name : String) : Command g := .applyRule name .group
def Command.batch (name : String) : Command g := .applyRule name .batch
def Command.recycle (name : String) (k : Nat) : Command g := .applyRule name (.recycle k)
def Command.drop (name : String) : Command g := .applyRule name .drop
def Command.delay (name : String) : Command g := .applyRule name .delay
def Command.swap (name : String) : Command g := .applyRule name .swap
def Command.compress (name : String) (k : Nat) : Command g := .applyRule name (.compress k)
def Command.shift (name : String) : Command g := .applyRule name .shift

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

/-- Run every rule through the same contextual proof and entry checker. -/
def applyRule (s : Session p) (name : String) (rule : Rule g) : Except String (Session p) := do
  let atPath ← s.path name
  let report := fun msg => s!"'{name}': {msg}"
  match rule.region with
  | .adjacent =>
    unless atPath.getLast? == some .first do throw (report "expected a following instruction")
    let f ← s.locate atPath.dropLast
    let (edit, size) ← (editPair rule f.live f.code).mapError report
    s.commit f edit fun
      | .next :: .next :: rest => some (List.replicate size .next ++ rest)
      | _ => none
  | region =>
    let f ← s.locate atPath
    let edit ← (rule.rewrite f.live f.code).mapError report
    let keep := match region, f.code, edit.out with
      | .loop, .loop .., .loop .. => true
      | _, _, _ => false
    s.commit f edit fun path => if keep && path.isEmpty then some [] else none

def step (s : Session p) : Command g → Except String (Session p)
  | .find name sel nth => s.find name sel nth
  | .applyRule name rule => s.applyRule name rule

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
