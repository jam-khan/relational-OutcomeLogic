import Kuno.Sampling.Logic.Cost
import Kuno.Word.Contracts

/-!
# Lowering bounded draws to word programs

Each draw uses the same three private slots. The destination is assigned
only after acceptance. In particular, both the bound and any checkpoint
fields can read the old destination, even across a sequence of retries.

The finite proof tracks the physical cursor. The fresh proof relates the
stores visible to the next command and forgets the two different counters.
-/

namespace Kuno.Sampling
open Lang RelOL
open RelOL.Prob hiding Cmd
open scoped ENNReal

variable {w : Nat} {g : Shape} {extra : Option String}

namespace Lowering

/-- Preserve argument, buffer and return interfaces. A caller may explicitly
add a nullary exhaustion exit for draws that left their policy open. -/
abbrev frame (g : Shape) (extra : Option String) : Shape :=
  { g with slots := g.slots + 3
           requests := g.requests ++ extra.toList.map (fun k => (k, 0)) }

private def slot (x : Slot g) : Slot (frame g extra) := ⟨x.val, by
  change x.val < g.slots + 3
  omega⟩
private def high : Slot (frame g extra) := ⟨g.slots, Nat.lt_add_of_pos_right (by decide)⟩
private def low : Slot (frame g extra) := ⟨g.slots + 1, Nat.lt_succ_of_lt (Nat.lt_succ_self _)⟩
private def cut : Slot (frame g extra) := ⟨g.slots + 2, Nat.lt_succ_self _⟩

private def expr : Expr w g → Expr w (frame g extra)
  | .lit v => .lit v
  | .slot x => .slot (slot x)
  | .len a => .len a
  | .add a b => .add (expr a) (expr b)
  | .sub a b => .sub (expr a) (expr b)
  | .mask a b => .mask (expr a) (expr b)
  | .shr e d => .shr (expr e) d

private def test : Test w g → Test w (frame g extra)
  | .eq a b => .eq (expr a) (expr b)
  | .lt a b => .lt (expr a) (expr b)
  | .neg p => .neg (test p)
  | .both p q => .both (test p) (test q)

private def op : Op w g → Op w (frame g extra)
  | .skip => .skip
  | .set x e => .set (slot x) (expr e)
  | .mulWide x y a b => .mulWide (slot x) (slot y) (expr a) (expr b)
  | .divRem x y a b => .divRem (slot x) (slot y) (expr a) (expr b)
  | .ctz x e => .ctz (slot x) (expr e)
  | .load x a i => .load (slot x) a (expr i)
  | .store a i e => .store a (expr i) (expr e)
  | .ret k es => .ret k (es.map expr)

private def request (extra : Option String) : OnEmpty w g → Option (String × List (Expr w g))
  | .need k es => some (k, es)
  | .unspecified => extra.map (fun k => (k, []))

/-- The quotient temporary is dead before the first read. Use it again for
the trial word and then the high product. Commit only a successful draw. -/
def bounded (x : Slot g) (e : Expr w g) (tag : String) (es : List (Expr w g)) :
    Stmt w (frame g extra) :=
  .seq (Programs.threshold (expr e) high cut)
    (.seq (Programs.draw (expr e) (.slot cut) high low tag (es.map expr))
      (.op (.set (slot x) (.slot high))))

/-- Keep control flow intact. An unresolved read needs a caller-chosen exit. -/
def emit (extra : Option String) : Cmd w g → Option (Stmt w (frame g extra))
  | .op a => some (.op (op a))
  | .word x k => do
    let (tag, es) ← request extra k
    return .read (slot x) tag (es.map expr)
  | .uniform x e k => do
    let (tag, es) ← request extra k
    return bounded x e tag es
  | .seq a b => do return .seq (← emit extra a) (← emit extra b)
  | .branch p a b => do return .branch (test p) (← emit extra a) (← emit extra b)
  | .loop p a => do return .loop (test p) (← emit extra a)

/-- Extend the store once per call. Only the original slots enter the
simulation invariant, so scratch contents need no initialization proof. -/
def extend (s : Store w g) : Store w (frame g extra) :=
  { s with slot := s.slot ++ Vector.replicate 3 (0 : Word w) }

/-- Drop the three private slots before comparing stores. -/
def trim (t : Store w (frame g extra)) : Store w g :=
  { t with slot := Vector.ofFn fun i => t.slot[(slot (extra := extra) i).val] }

@[simp] theorem trim_extend (s : Store w g) : trim (extend (extra := extra) s) = s := by
  have eq : (trim (extend (extra := extra) s)).slot = s.slot := by
    apply Vector.ext
    intro i hi
    simp [trim, extend, slot]
  exact congrArg (fun v => { s with slot := v }) eq

end Lowering

namespace Program
open Lowering

/-- Lower to a checked word entry. An explicit fallback must have a fresh
name. Without one, every draw must already specify its own checkpoint. -/
def lower? (p : Program w g) (fallback : Option String := none) :
    Option (Entry w (frame g fallback)) := do
  let c ← emit fallback p.body
  if valid : c.valid then some ⟨c, valid⟩ else none

/-- For concrete samplers Lean checks the generated entry by reduction. -/
def lower (p : Program w g) (fallback : Option String := none)
    (ok : (p.lower? fallback).isSome := by decide +kernel) : Entry w (frame g fallback) :=
  (p.lower? fallback).get ok

end Program

namespace Lowering
variable {s : State w g} {t : State w (frame g extra)}

private theorem eval_expr (e : Expr w g) (u : Store w (frame g extra)) :
    (expr e).eval u = e.eval (trim u) := by
  induction e <;> simp [expr, Expr.eval, *, trim, slot]

private theorem eval_fields (es : List (Expr w g)) (u : Store w (frame g extra)) :
    (es.map expr).map (Expr.eval u) = es.map (Expr.eval (trim u)) := by
  simp [List.map_map, Function.comp_def, eval_expr]

private theorem eval_test (p : Test w g) (u : Store w (frame g extra)) :
    (test p).eval u = p.eval (trim u) := by
  induction p <;> simp [test, Test.eval, eval_expr, *]

private theorem trim_put (u : Store w (frame g extra)) (x : Slot g) (v : Word w) :
    trim (u.put (slot x) v) = (trim u).put x v := by
  have eq : (trim (u.put (slot x) v)).slot = ((trim u).put x v).slot := by
    apply Vector.ext
    intro i hi
    simp [trim, Store.put, slot, Vector.getElem_set]
  exact congrArg (fun a => { trim u with slot := a }) eq

private theorem trim_private (u : Store w (frame g extra)) (x : Slot (frame g extra))
    (v : Word w) (h : g.slots ≤ x.val) : trim (u.put x v) = trim u := by
  have eq : (trim (u.put x v)).slot = (trim u).slot := by
    apply Vector.ext
    intro i hi
    simp [trim, Store.put, slot, Vector.getElem_set, show x.val ≠ i by omega]
  exact congrArg (fun a => { trim u with slot := a }) eq

private theorem eval_op (a : Op w g) (u : Store w (frame g extra)) :
    trim ((op a).eval u) = a.eval (trim u) := by
  have mem : (trim u).mem = u.mem := rfl
  cases a <;> simp only [op, Op.eval, eval_expr, eval_fields, trim_put, mem]
  all_goals (repeat' split) <;> first | rfl | grind [trim_put]

/-! ## Exact execution on a finite tape -/

private theorem trim_high (u : Store w (frame g extra)) (v : Word w) :
    trim (u.put high v) = trim u := trim_private _ _ _ (by exact le_rfl)

private theorem trim_low (u : Store w (frame g extra)) (v : Word w) :
    trim (u.put low v) = trim u := trim_private _ _ _ (Nat.le_succ _)

private theorem trim_cut (u : Store w (frame g extra)) (v : Word w) :
    trim (u.put cut v) = trim u := trim_private _ _ _ (Nat.le_add_right _ _)

private def setup (e : Expr w g) : Op w (frame g extra) :=
  .divRem high cut (.sub (.lit 0) (expr e)) (expr e)

private def multiply (e : Expr w g) : Op w (frame g extra) :=
  .mulWide high low (.slot high) (expr e)

private def reject : Test w (frame g extra) := .lt (.slot low) (.slot cut)

private def commit (x : Slot g) : Op w (frame g extra) :=
  .set (slot x) (.slot high)

private def attempt (e : Expr w g) (tag : String) (es : List (Expr w g)) :
    Stmt w (frame g extra) := .seq (.read high tag (es.map expr)) (.op (multiply e))

private def step (e : Expr w g) (tag : String) (es : List (Expr w g))
    (t : State w (frame g extra)) : State w (frame g extra) :=
  (t.read high tag (es.map expr)).perform (multiply e)

private theorem exec_step (e : Expr w g) (tag : String) (es : List (Expr w g))
    (t : State w (frame g extra)) : Exec (attempt e tag es) t (step e tag es t) :=
  .seq (.read ..) (.op ..)

/-- The uncommitted state keeps the bound and threshold stable throughout
the scan. Only the private high and low slots can vary between attempts. -/
private structure Ready (e : Expr w g) (n : Nat) (t : State w (frame g extra)) : Prop where
  live : t.store.control = .running
  value : (e.eval (trim t.store)).toNat = n
  threshold : t.store.slot[(cut (g := g) (extra := extra)).val].toNat = 2 ^ w % n

variable {e : Expr w g} {n : Nat}

private theorem prepared (live : t.store.control = .running)
    (value : (e.eval (trim t.store)).toNat = n) (pos : 0 < n) :
    let a := t.perform (setup e)
    Ready e n a ∧ trim a.store = trim t.store ∧ a.tape = t.tape ∧ a.cursor = t.cursor := by
  have fit : n < 2 ^ w := value ▸ (e.eval (trim t.store)).isLt
  have nz : e.eval (trim t.store) ≠ 0 := by
    intro h
    simp [h] at value
    omega
  have threshold : (2 ^ w - n) % 2 ^ w % n = 2 ^ w % n := by
    rw [Nat.mod_eq_of_lt (by omega : 2 ^ w - n < 2 ^ w)]
    have add := Nat.add_mod_right (2 ^ w - n) n
    rw [Nat.sub_add_cancel fit.le] at add
    exact add.symm
  simp only [State.perform, State.active, live, beq_self_eq_true, ↓reduceIte,
    setup, Op.eval, Expr.eval, eval_expr, beq_iff_eq, nz, trim_cut, trim_high,
    and_true]
  refine ⟨live, ?_, ?_⟩
  · rw [trim_cut, trim_high, value]
  · simp [Store.put, value, threshold]

private theorem read_word {u : Fin (2 ^ w)} {xs : Tape w}
    (ready : Ready e n t) (tape : t.tape = u :: xs)
    (tag : String) (es : List (Expr w g)) :
    let a := step e tag es t
    Ready e n a ∧ trim a.store = trim t.store ∧ a.tape = xs ∧ a.cursor = t.cursor + 1 ∧
      (reject.holds a = true ↔ u.val * n % 2 ^ w < 2 ^ w % n) ∧
      a.store.slot[(high (g := g) (extra := extra)).val] = .ofNat w (u.val * n / 2 ^ w) := by
  have active : t.active = true := by simp [State.active, ready.live]
  have next : (t.fill high u).active = true := active
  have load : (t.store.put high (.ofFin u)).slot[(high (g := g) (extra := extra)).val] =
      .ofFin u := by simp [Store.put]
  simp only [step, State.read, active, tape, ↓reduceIte, State.perform,
    show ({ t.fill high u with tape := xs } : State w (frame g extra)).active = true from next]
  simp only [multiply, Op.eval, Expr.eval, State.fill, load, eval_expr, trim_high, trim_low,
    ready.value, BitVec.toNat_ofFin, true_and]
  refine ⟨⟨ready.live, ?_, ?_⟩, ?_, ?_⟩
  · rw [trim_low, trim_high, trim_high, ready.value]
  · simpa [Store.put, high, low, cut] using ready.threshold
  · simp [reject, Test.holds, Test.eval, Expr.eval, State.active, Store.put,
      ready.live, high, low, cut, BitVec.ult_iff_lt, BitVec.lt_def, show
      t.store.slot[g.slots + 2].toNat = 2 ^ w % n from ready.threshold]
  · simp [Store.put, high, low]

/-- Exhaustion reports the pre-draw fields. Success updates exactly one
source slot. Both cases retain all buffers, including any earlier writes. -/
def outcome (x : Slot g) (tag : String) (es : List (Expr w g)) (s : Store w g) :
    Option Nat → Store w g
  | none => { s with control := .need tag (es.map (Expr.eval s)) }
  | some i => s.put x (.ofNat w i)

private def scanCode (x : Slot g) (e : Expr w g) (tag : String) (es : List (Expr w g)) :
    Stmt w (frame g extra) :=
  let a := attempt (extra := extra) e tag es
  .seq (.seq a (.loop reject a)) (.op (commit x))

private theorem scan_exec (x : Slot g) (tag : String) (es : List (Expr w g))
    (ready : Ready e n t) :
    ∃ r, Exec (scanCode x e tag es) t r ∧
      trim r.store = outcome x tag es (trim t.store) (scan n t.cursor t.tape).1 ∧
      r.cursor = (scan n t.cursor t.tape).2 := by
  generalize he : t.tape = xs
  induction xs generalizing t with
  | nil =>
    have stop : reject.holds (step e tag es t) = false := by
      simp [step, State.read, State.perform, Test.holds, State.active, ready.live, he]
    refine ⟨_, .seq (.seq (exec_step ..) (.stop stop)) (.op ..), ?_, ?_⟩ <;>
      simp [step, State.read, State.perform, State.active, ready.live, he, scan, outcome,
        Function.comp_def, eval_expr]
    rfl
  | cons u xs ih =>
    obtain ⟨next, same, tape, cursor, test, highVal⟩ := read_word ready he tag es
    by_cases h : u.val * n % 2 ^ w < 2 ^ w % n <;> simp only [scan, trial, h, ↓reduceIte]
    · obtain ⟨r, hr, store, count⟩ := ih next tape
      cases hr with
      | seq run last =>
        cases run with
        | seq read loop =>
          refine ⟨r, .seq (.seq (exec_step ..) (.step (test.mpr h) read loop)) last, ?_, ?_⟩
          · rwa [same, cursor] at store
          · rwa [cursor] at count
    · have stop := Bool.eq_false_iff.mpr (mt test.mp h)
      refine ⟨_, .seq (.seq (exec_step ..) (.stop stop)) (.op ..), ?_, ?_⟩
      · simp only [State.perform, State.active, next.live, beq_self_eq_true, ↓reduceIte,
          commit, Op.eval, Expr.eval, highVal, trim_put, same, outcome]
      · simp only [State.perform, State.active, next.live, beq_self_eq_true, ↓reduceIte, cursor]

/-- Every positive draw runs to acceptance or its declared checkpoint on
every finite tape. The original scan specifies both value and physical cursor,
including rejected words, for arbitrary initial scratch contents. -/
theorem bounded_exec (x : Slot g) (tag : String) (es : List (Expr w g))
    (live : t.store.control = .running) (value : (e.eval (trim t.store)).toNat = n)
    (pos : 0 < n) :
    ∃ r, Exec (bounded x e tag es) t r ∧
      trim r.store = outcome x tag es (trim t.store) (scan n t.cursor t.tape).1 ∧
      r.cursor = (scan n t.cursor t.tape).2 := by
  obtain ⟨ready, same, tape, cursor⟩ := prepared live value pos
  obtain ⟨r, run, store, count⟩ := scan_exec x tag es ready
  refine ⟨r, .seq (.op ..) run, ?_, ?_⟩
  · rwa [same, tape, cursor] at store
  · rwa [tape, cursor] at count

/-- A computed zero faults during threshold calculation, with no reads.
This identity also holds on empty or fixed tapes. -/
theorem bounded_zero (policy : Policy) (x : Slot g) (tag : String) (es : List (Expr w g))
    (live : t.store.control = .running) (zero : (e.eval (trim t.store)).toNat = 0) :
    sem (Lang.interpret policy (bounded x e tag es)) t = Weight.pure (invalidBound t) := by
  have eq : e.eval (trim t.store) = 0 := by rw [BitVec.toNat_eq]; exact zero
  have fault : t.perform (setup e) = invalidBound t := by
    simp [setup, State.perform, State.active, live, Op.eval, eval_expr, eq, invalidBound]
  change sem (Lang.interpret policy (.seq (.op (setup e)) (scanCode x e tag es))) t = _
  rw [Lang.interpret, sem_seq, Lang.interpret, sem_assign, Weight.pure_bind, fault,
    sem_stopped policy _ _ (by rfl)]

/-- No retry loop introduced by this pass can diverge on a finite tape. -/
theorem bounded_total (x : Slot g) (e : Expr w g) (tag : String) (es : List (Expr w g))
    (t : State w (frame g extra)) : ∃ r, Exec (bounded x e tag es) t r := by
  by_cases live : t.store.control = .running
  · rcases Nat.eq_zero_or_pos (e.eval (trim t.store)).toNat with zero | pos
    · exact ⟨invalidBound t, tape_sem_iff.mp (by
        rw [bounded_zero .tape x tag es live zero]; simp [Weight.pure_apply])⟩
    · obtain ⟨r, hr, _⟩ := bounded_exec x tag es live rfl pos
      exact ⟨r, hr⟩
  · have stop : t.active = false := by simp [State.active, live]
    exact ⟨t, Exec.inert _ stop⟩

/-! ## Finite tapes and source loops

Check the emitted word tree once. A continuing path through a loop body
must read at least once. A return or a failed read cannot take the back
edge. This check covers both user loops and the scanner's own retries.
-/

private def advances : Stmt w g → Bool
  | .read .. | .op (.ret ..) => true
  | .seq a b => advances a || advances b
  | .branch _ a b => advances a && advances b
  | _ => false

/-- Sufficient condition for termination on every finite tape. A loop
that relies solely on a decreasing scalar needs a separate argument. -/
def responsive : Stmt w g → Bool
  | .seq a b | .branch _ a b => responsive a && responsive b
  | .loop _ a => advances a && responsive a
  | _ => true

private theorem shorter {a : Stmt w g} {u v : State w g} (run : Exec a u v)
    (read : advances a) (live : v.active) : v.tape.length < u.tape.length := by
  induction run with
  | op o s =>
    cases o <;> try contradiction
    simp [State.perform, State.active, Op.eval] at live
    split at live <;> simp_all
  | read x tag es s =>
    have on := (Exec.read x tag es s).active_start live
    cases tape : s.tape with
    | nil =>
      simp only [State.read, on, ↓reduceIte, tape] at live
      contradiction
    | cons => simp [State.read, on, tape]
  | seq ha hb ia ib =>
    rcases Bool.or_eq_true _ _ |>.mp read with left | right
    · obtain ⟨xs, eq, _⟩ := hb.consumes
      have lt := ia left (hb.active_start live)
      rw [eq, List.length_append] at lt
      omega
    · obtain ⟨xs, eq, _⟩ := ha.consumes
      rw [eq, List.length_append]
      exact (ib right live).trans_le (Nat.le_add_left ..)
  | yes _ _ ih => exact ih ((Bool.and_eq_true _ _).mp read).1 live
  | no _ _ ih => exact ih ((Bool.and_eq_true _ _).mp read).2 live
  | stop | step => contradiction

/-- Construct a complete execution even if every word supplied is rejected.
This proves finite-tape termination independently of fresh-input total mass. -/
theorem responsive_total {a : Stmt w g} (ok : responsive a) (s : State w g) :
    ∃ t, Exec a s t := by
  induction a generalizing s with
  | op => exact ⟨_, .op ..⟩
  | read => exact ⟨_, .read ..⟩
  | seq _ _ ia ib =>
    obtain ⟨left, right⟩ := (Bool.and_eq_true _ _).mp ok
    obtain ⟨t, ha⟩ := ia left s
    obtain ⟨u, hb⟩ := ib right t
    exact ⟨u, .seq ha hb⟩
  | branch p _ _ ia ib =>
    obtain ⟨left, right⟩ := (Bool.and_eq_true _ _).mp ok
    cases on : p.holds s with
    | true =>
      obtain ⟨t, run⟩ := ia left s
      exact ⟨t, .yes on run⟩
    | false =>
      obtain ⟨t, run⟩ := ib right s
      exact ⟨t, .no on run⟩
  | loop p a body =>
    obtain ⟨read, valid⟩ := (Bool.and_eq_true _ _).mp ok
    induction s using (measure (fun u : State w g => u.tape.length)).wf.induction with
    | h s ih =>
      cases on : p.holds s with
      | false => exact ⟨s, .stop on⟩
      | true =>
        obtain ⟨t, run⟩ := body valid s
        cases next : p.holds t with
        | false => exact ⟨t, .step on run (.stop next)⟩
        | true =>
          obtain ⟨u, rest⟩ := ih t (shorter run read ((Bool.and_eq_true _ _).mp next).1)
          exact ⟨u, .step on run rest⟩

/-! ## Fresh values and physical cost -/

private theorem completed {β : Type} (x : Slot g) (tag : String) (es : List (Expr w g))
    (live : t.store.control = .running) (value : (e.eval (trim t.store)).toNat = n)
    (pos : 0 < n) (f : Store w g → Nat → Weight β) :
    Weight.bind (sem (Lang.interpret .fresh (bounded x e tag es)) t)
      (fun r => f (trim r.store) r.cursor) =
      ⨆ k, Weight.bind (iid (Kuno.uniform (2 ^ w)) k) fun xs =>
        let a := scan n t.cursor xs
        if a.1.isSome then f (outcome x tag es (trim t.store) a.1) a.2 else 0 := by
  apply fresh_bind_of_exec _ _ (by rw [live]; rfl) (fun u i => f (trim u) i)
  intro xs
  obtain ⟨r, hr, store, cursor⟩ :=
    bounded_exec (t := { t with tape := xs }) x tag es live value pos
  refine ⟨r, hr, ?_⟩
  have control : r.store.control = (trim r.store).control := rfl
  rw [control, store, cursor]
  dsimp only
  cases h : (scan n t.cursor xs).1 <;> simp [outcome, Store.put, trim, live, Control.needs]

/-- One fresh draw through any observation that hides the cursor when
rejection is possible. If the bound divides the word space, the exact
physical cursor can be kept as well. -/
theorem bounded_fresh {β : Type} (x : Slot g) (tag : String) (es : List (Expr w g))
    (live : t.store.control = .running) (value : (e.eval (trim t.store)).toNat = n)
    (pos : 0 < n) (view : Store w g → Nat → β)
    (hide : 2 ^ w % n ≠ 0 → ∀ u i, view u i = view u (t.cursor + 1)) :
    pushforward (fun r => view (trim r.store) r.cursor)
      (sem (Lang.interpret .fresh (bounded x e tag es)) t) =
      pushforward (fun j : Fin n => view ((trim t.store).put x (.ofNat w j.val)) (t.cursor + 1))
        (Kuno.uniform n) := by
  have fit : n ≤ 2 ^ w := value ▸ (e.eval (trim t.store)).isLt.le
  have flat : Logic.flat (Fin n) = Kuno.uniform n := by
    funext j
    simp [Logic.flat, Kuno.uniform]
  let out := fun j => view ((trim t.store).put x (.ofNat w j)) (t.cursor + 1)
  rw [← flat, ← Logic.bounded_limit pos fit out t.cursor]
  refine (completed x tag es live value pos (fun u i => Weight.pure (view u i))).trans ?_
  apply iSup_congr
  intro k
  rw [tapeLaw, bind_pushforward]
  apply congrArg (Weight.bind _)
  funext xs
  dsimp only
  cases hs : (scan n t.cursor xs).1 with
  | none => rfl
  | some i =>
    change Weight.pure (view ((trim t.store).put x (.ofNat w i)) (scan n t.cursor xs).2) =
      Weight.pure (out i)
    by_cases exactWord : 2 ^ w % n = 0
    · cases xs with
      | nil => contradiction
      | cons u xs => simp [scan, trial, exactWord, out]
    · exact congrArg Weight.pure (hide exactWord _ _)

/-- A live draw advances any incoming cursor by the mean scan length. -/
theorem bounded_cursor (x : Slot g) (tag : String) (es : List (Expr w g))
    (live : t.store.control = .running) (value : (e.eval (trim t.store)).toNat = n)
    (pos : 0 < n) :
    Weight.expectation (sem (Lang.interpret .fresh (bounded x e tag es)) t)
      (fun r => r.cursor) = ↑t.cursor + drawWords w n := by
  have fit : n ≤ 2 ^ w := value ▸ (e.eval (trim t.store)).isLt.le
  have eq := congrFun (completed x tag es live value pos (fun _ i (_ : Unit) => ↑i)) ()
  rw [iSup_apply] at eq
  rw [drawWords, ite_eq_right pos.ne', ← Logic.cursor_limit_from pos fit]
  refine eq.trans (iSup_congr fun k => ?_)
  rw [Weight.bind_apply]
  apply tsum_congr
  intro xs
  simp only [Logic.completedCursor]
  split <;> rfl

/-- Expected physical words for one live draw starting at cursor zero. -/
theorem bounded_words (x : Slot g) (tag : String) (es : List (Expr w g))
    (live : t.store.control = .running) (value : (e.eval (trim t.store)).toNat = n)
    (pos : 0 < n) (start : t.cursor = 0) :
    Weight.expectation (sem (Lang.interpret .fresh (bounded x e tag es)) t)
      (fun r => r.cursor) = (2 ^ w : Nat) / ((2 ^ w - 2 ^ w % n : Nat) : ℝ≥0∞) := by
  rw [bounded_cursor x tag es live value pos, start, Nat.cast_zero, zero_add, drawWords,
    ite_eq_right pos.ne']

end Lowering

/-- Sufficient condition for retaining the source counter after lowering.
A live positive bound must divide the word space. Zero faults before reading. -/
def Cmd.OneWord : Cmd w g → Prop
  | .uniform _ e _ => ∀ u, 0 < (e.eval u).toNat → 2 ^ w % (e.eval u).toNat = 0
  | .seq a b | .branch _ a b => a.OneWord ∧ b.OneWord
  | .loop _ a => a.OneWord
  | .word .. | .op _ => True

/-- Only loops written by the sampler author require a separate finite-tape
termination argument. A lowered bounded draw introduces its own proven loop. -/
def Cmd.LoopFree : Cmd w g → Prop
  | .seq a b | .branch _ a b => a.LoopFree ∧ b.LoopFree
  | .loop .. => False
  | .uniform .. | .word .. | .op _ => True

theorem Cmd.LoopFree.probability {a : Cmd w g} (h : a.LoopFree) (s : State w g) :
    Weight.IsProbability (a.run s) := by
  induction a generalizing s with
  | op => exact Weight.isProbability_pure _
  | word =>
    cases live : s.active with
    | false => rw [run_stopped _ live]; exact Weight.isProbability_pure _
    | true =>
      rw [run_word live, Weight.IsProbability, mass_pushforward]
      exact uniform_prob (by positivity)
  | uniform =>
    cases live : s.active with
    | false => rw [run_stopped _ live]; exact Weight.isProbability_pure _
    | true => rw [run_uniform live]; exact below_probability ..
  | seq a b ha hb => exact (ha h.1 s).bind (hb h.2)
  | branch p a b ha hb =>
    by_cases on : p.guard s
    · rw [run, interpret, sem_ite_pos on]; exact ha h.1 s
    · rw [run, interpret, sem_ite_neg on]; exact hb h.2 s
  | loop => contradiction

theorem Program.probability {p : Program w g} (finite : p.body.LoopFree) (s : Store w g) :
    Weight.IsProbability (p.law s) :=
  (finite.probability _).bind fun _ => Weight.isProbability_pure _

namespace Lowering

private def view (count : Bool) (u : Store w g) (i : Nat) :=
  (u, if count then i else 0)

/-- Source slots, memory and control agree at command boundaries. The
counters are related only when every draw is known to avoid rejection. -/
def Agree (count : Bool) (s : State w g) (t : State w (frame g extra)) : Prop :=
  view count s.store s.cursor = view count (trim t.store) t.cursor

variable {count : Bool} {s : State w g} {t : State w (frame g extra)}

private theorem Agree.store (h : Agree count s t) : s.store = trim t.store :=
  congrArg Prod.fst h

private theorem Agree.cursor (h : Agree count s t) (keep : count = true) :
    s.cursor = t.cursor := by
  simpa [view, keep] using congrArg Prod.snd h

private theorem Agree.of_store (store : s.store = trim t.store)
    (cursor : count = true → s.cursor = t.cursor) : Agree count s t := by
  cases count <;> simp [Agree, view, store, cursor]

private theorem Agree.active (h : Agree count s t) : s.active = t.active := by
  rw [State.active, h.store]
  rfl

private theorem Agree.guard (h : Agree count s t) (p : Test w g) :
    p.guard s ↔ (test p).guard t := by
  simp only [Test.guard, Test.holds, h.active, h.store, eval_test]

private theorem uniform_relates (x : Slot g) (e : Expr w g) (k : OnEmpty w g)
    (tag : String) (es : List (Expr w g)) (keep : count = true → (Cmd.uniform x e k).OneWord) :
    Relates (Agree (extra := extra) count) (.uniform x e k)
      (.ofStmt (bounded x e tag es)) (Agree count) := by
  intro s t h
  by_cases hs : s.active = true
  · have live : t.store.control = .running := by
      simpa [State.active] using h.active.symm.trans hs
    rw [Cmd.run_uniform hs, h.store]
    change Coupled _ _ (sem (Cmd.ofStmt _).interpret t)
    rw [Cmd.interpret_ofStmt]
    rcases Nat.eq_zero_or_pos (e.eval (trim t.store)).toNat with zero | pos
    · rw [below, ite_eq_left zero, bounded_zero .fresh x tag es live zero]
      apply Coupled.pure
      refine Agree.of_store ?_ h.cursor
      simp only [invalidBound, h.store]
      rfl
    · rw [below, ite_eq_right pos.ne']
      apply (coupled_observe_iff (fun a : State w g => view count a.store a.cursor)
        (fun b => view count (trim b.store) b.cursor)
        (ne_top_of_le_ne_top ENNReal.one_ne_top (Lang.subprob .fresh _ t))).mpr
      have hide : 2 ^ w % (e.eval (trim t.store)).toNat ≠ 0 →
          ∀ u i, view (w := w) (g := g) count u i = view count u (t.cursor + 1) := by
        intro ne u i
        cases count
        · rfl
        · exact (ne (keep rfl (trim t.store) pos)).elim
      rw [bounded_fresh x tag es live rfl pos _ hide, pushforward_pushforward]
      apply congrArg (fun f => pushforward f (Kuno.uniform (e.eval (trim t.store)).toNat))
      funext i
      cases count
      · simp [view, accept, h.store]
      · simp [view, accept, h.store, h.cursor rfl]
  · have stop := Bool.eq_false_iff.mpr hs
    rw [Cmd.run_stopped _ stop, Cmd.run_stopped _ (h.active.symm.trans stop)]
    exact Coupled.pure h

private theorem emit_total {c : Cmd w g} {d : Stmt w (frame g extra)}
    (code : emit extra c = some d) (finite : c.LoopFree) (t : State w (frame g extra)) :
    ∃ r, Exec d t r := by
  induction c generalizing d t <;>
    simp only [emit, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at code
  case op =>
    subst d
    exact ⟨_, .op ..⟩
  case word =>
    obtain ⟨⟨tag, es⟩, _, rfl⟩ := code
    exact ⟨_, .read ..⟩
  case uniform x e k =>
    obtain ⟨⟨tag, es⟩, _, rfl⟩ := code
    exact bounded_total x e tag es t
  case seq a b ia ib =>
    obtain ⟨a', ha, b', hb, rfl⟩ := code
    obtain ⟨u, hu⟩ := ia ha finite.1 t
    obtain ⟨v, hv⟩ := ib hb finite.2 u
    exact ⟨v, .seq hu hv⟩
  case branch p a b ia ib =>
    obtain ⟨a', ha, b', hb, rfl⟩ := code
    cases hp : (test p).holds t
    · obtain ⟨u, hu⟩ := ib hb finite.2 t
      exact ⟨u, .no hp hu⟩
    · obtain ⟨u, hu⟩ := ia ha finite.1 t
      exact ⟨u, .yes hp hu⟩
  case loop => exact False.elim finite

/-- The simulation composes through arbitrary control flow, including
diverging loops. It holds for arbitrary, unrelated scratch contents. -/
theorem emit_relates {c : Cmd w g} {d : Stmt w (frame g extra)}
    (code : emit extra c = some d) (keep : count = true → c.OneWord) :
    Relates (Agree count) c (Cmd.ofStmt d) (Agree count) := by
  induction c generalizing d <;>
    simp only [emit, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at code
  case op a =>
    subst d
    apply Relates.op
    intro s t h
    apply Agree.of_store
    · simp only [State.perform, h.active]
      split
      · rw [eval_op, h.store]
      · exact h.store
    · intro yes
      simp only [State.perform, h.active]
      split <;> exact h.cursor yes
  case word x k =>
    obtain ⟨⟨tag, es⟩, _, rfl⟩ := code
    apply Relates.word (fun _ _ h => h.active) _ (fun _ _ h _ => h)
    intro s t h _ i
    apply Agree.of_store
    · simp only [State.fill, trim_put, h.store]
    · intro yes
      simp only [State.fill, h.cursor yes]
  case uniform x e k =>
    obtain ⟨⟨tag, es⟩, _, rfl⟩ := code
    exact uniform_relates x e k tag es keep
  case seq a b ia ib =>
    obtain ⟨a', ha, b', hb, rfl⟩ := code
    exact Relates.seq (ia ha fun h => (keep h).1) (ib hb fun h => (keep h).2)
  case branch p a b ia ib =>
    obtain ⟨a', ha, b', hb, rfl⟩ := code
    apply Relates.branch (fun _ _ h => h.guard p)
    · exact fun _ _ h => ia ha (fun y => (keep y).1) _ _ h.1
    · exact fun _ _ h => ib hb (fun y => (keep y).2) _ _ h.1
  case loop p a ia =>
    obtain ⟨a', ha, rfl⟩ := code
    exact Relates.loop (Agree count) (fun _ _ h => h) (fun _ _ h => h.guard p)
      (fun _ _ h => ia ha keep _ _ h.1) (fun _ _ h _ => h)

/-! ## Accounting for rejected words inside a program -/

private theorem total_bind {X Y : Type} {μ : Weight X} {f : X → Weight Y}
    (sub : Weight.IsSubprob μ) (valid : ∀ x, Weight.IsSubprob (f x))
    (total : Weight.IsProbability (Weight.bind μ f)) :
    Weight.IsProbability μ ∧ ∀ x ∈ Weight.support μ, Weight.IsProbability (f x) := by
  have full : Weight.IsProbability μ := le_antisymm sub
    (total.ge.trans (Weight.mass_bind_le_mass μ f fun x _ => valid x))
  refine ⟨full, fun x hx => le_antisymm (valid x) (le_of_not_gt fun lt => ?_)⟩
  have nz : μ x ≠ 0 := hx
  have fin : μ x ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top ((le_tsum μ x).trans sub)
  rw [Weight.IsProbability, Weight.mass_bind, Algebra.ennreal_sum_eq_tsum] at total
  have strict := ENNReal.tsum_lt_tsum (f := fun y => μ y * Weight.mass (f y)) (g := μ)
    (ne_top_of_le_ne_top ENNReal.one_ne_top total.le)
    (fun y => (mul_le_mul_right (valid y) (μ y)).trans_eq (mul_one _))
    ((ENNReal.mul_lt_mul_right nz fin lt).trans_eq (mul_one _))
  rw [total, ← Weight.mass_eq_tsum, full] at strict
  exact lt_irrefl _ strict

private theorem cursor_mono {h : Shape} (d : Stmt w h) (s t : State w h)
    (ht : t ∈ Weight.support (sem (Lang.interpret .fresh d) s)) : s.cursor ≤ t.cursor := by
  induction d generalizing s t with
  | op a =>
    simp only [Lang.interpret, sem_assign, Weight.support_pure, Set.mem_singleton_iff] at ht
    subst t
    unfold State.perform
    split <;> exact le_rfl
  | read x k es =>
    by_cases h : s.active = true
    · rw [Lang.interpret, sem_ite_pos (by exact h), Prob.Cmd.draw, sem_sample,
        pushforward, Weight.mem_support_bind_iff] at ht
      obtain ⟨i, _, hi⟩ := ht
      simp only [Weight.support_pure, Set.mem_singleton_iff] at hi
      subst t
      exact Nat.le_succ _
    · rw [sem_stopped _ _ s (Bool.eq_false_iff.mpr h), Weight.support_pure,
        Set.mem_singleton_iff] at ht
      exact ht.symm ▸ le_rfl
  | seq a b ha hb =>
    rw [Lang.interpret, sem_seq, Weight.mem_support_bind_iff] at ht
    obtain ⟨u, hu, hut⟩ := ht
    exact (ha s u hu).trans (hb u t hut)
  | branch p a b ha hb =>
    by_cases h : p.guard s
    · rw [Lang.interpret, sem_ite_pos h] at ht
      exact ha s t ht
    · rw [Lang.interpret, sem_ite_neg h] at ht
      exact hb s t ht
  | loop p a ha =>
    exact (loopSem_support_invariant p.guard (sem (Lang.interpret .fresh a))
      (fun u => s.cursor ≤ u.cursor) (fun u hu _ v hv => hu.trans (ha u v hv)) s le_rfl t ht).1

private def reads {h : Shape} (u : State w h) : ℝ≥0∞ := u.cursor

/-- In a coupled step charge the physical counter from the right and
the continuation budget from the left. Only reachable pairs matter. -/
private theorem compare {X Y : Type} {μ : Weight X} {ν : Weight Y} {R : X → Y → Prop}
    (sim : Coupled R μ ν) (charge : Y → ℝ≥0∞) (cost : X → ℝ≥0∞) (lo hi : Y → ℝ≥0∞)
    (step : ∀ x ∈ Weight.support μ, ∀ y, R x y →
      lo y ≤ charge y + cost x ∧ charge y + cost x ≤ hi y) :
    Weight.expectation ν lo ≤ Weight.expectation ν charge + Weight.expectation μ cost ∧
    Weight.expectation ν charge + Weight.expectation μ cost ≤ Weight.expectation ν hi := by
  obtain ⟨joint, pair⟩ := sim
  have lift (z : X × Y) (hz : z ∈ Weight.support joint) :=
    step z.1 (by rw [← pair.margL_eq]; exact
      (Algebra.Weighted.mem_support_margL_iff joint _).mpr ⟨z.2, hz⟩) z.2
        (pair.supported _ _ hz)
  rw [← pair.margL_eq, ← pair.margR_eq, expectation_margL, expectation_margR,
    expectation_margR, expectation_margR, ← Weight.expectation_add_cost]
  exact ⟨Weight.expectation_mono_on_support _ (fun z hz => (lift z hz).1),
    Weight.expectation_mono_on_support _ (fun z hz => (lift z hz).2)⟩

private theorem simulate {a : Cmd w g} {d : Stmt w (frame g extra)}
    (code : emit extra a = some d) (same : Agree false s t) :
    Coupled (Agree false) (a.run s) (sem (Lang.interpret .fresh d) t) := by
  have sim := emit_relates code (count := false) (by simp) _ _ same
  simp only [Cmd.run, Cmd.interpret_ofStmt] at sim
  exact sim

private def Accounts (a : Cmd w g) (d : Stmt w (frame g extra)) : Prop :=
  ∀ s t, Agree false s t → Weight.IsProbability (a.run s) →
    Weight.expectation (sem (Lang.interpret .fresh d) t) reads = reads t + a.work s

private theorem loop_accounts {a : Cmd w g} {d : Stmt w (frame g extra)}
    (code : emit extra a = some d) (body : Accounts a d) (p : Test w g) :
    Accounts (.loop p a) (.loop (test p) d) := by
  let l := loopSem p.guard a.run
  let r := sem (Lang.interpret .fresh (.loop (test (extra := extra) p) d))
  let short := loopIter (test (extra := extra) p).guard (sem (Lang.interpret .fresh d))
  let charge := costIter p.guard a.run a.work (fun _ => 0)
  have both (n : Nat) (s : State w g) (t : State w (frame g extra)) (h : Agree false s t)
      (total : Weight.IsProbability (l s)) :
      Weight.expectation (short n t) reads ≤ reads t + charge n s ∧
        reads t + charge n s ≤ Weight.expectation (r t) reads := by
    induction n generalizing s t with
    | zero =>
      have mass : Weight.mass (r t) = 1 :=
        (simulate (a := .loop p a) (by simp [emit, code]) h).mass_eq.symm.trans total
      refine ⟨by simp [short, Weight.expectation], ?_⟩
      have le := Weight.expectation_mono_on_support (r t) (f := fun _ => reads t)
        (g := reads) (fun u hu => Nat.cast_le.mpr (cursor_mono _ t u hu))
      rwa [Weight.expectation_const, mass, one_mul, ← add_zero (reads t)] at le
    | succ n ih =>
      by_cases run : p.guard s
      · have go := (h.guard p).mp run
        rw [show l s = Weight.bind (a.run s) l from loopSem_pos run _] at total
        obtain ⟨one, rest⟩ := total_bind (a.subprob s) (Cmd.subprob (.loop p a)) total
        have step := compare (simulate code h) reads (charge n)
          (fun u => Weight.expectation (short n u) reads)
          (fun u => Weight.expectation (r u) reads)
          (fun x hx y xy => ih x y xy (rest x hx))
        rw [body s t h one, add_assoc] at step
        unfold short charge
        rw [loopIter_succ_pos go, costIter_succ_pos run,
          show r t = Weight.bind (sem (Lang.interpret .fresh d) t) r from loopSem_pos go _,
          Weight.expectation_bind, Weight.expectation_bind]
        exact step
      · have stop := mt (h.guard p).mpr run
        unfold short charge
        rw [loopIter_succ_neg stop, costIter_succ_neg run,
          show r t = Weight.pure t from loopSem_neg stop _]
        simp
  intro s t h total
  have mono : Monotone (fun n => short n t) := fun _ _ le => loopIter_monotone _ _ le t
  change Weight.expectation (⨆ n, short n t) reads = reads t + ⨆ n, charge n s
  rw [Weight.expectation_iSup _ mono, ENNReal.add_iSup]
  exact le_antisymm (iSup_mono fun n => (both n s t h total).1)
    (iSup_le fun n => (both n s t h total).2.trans_eq (Weight.expectation_iSup _ mono _))

private theorem emit_accounts {a : Cmd w g} {d : Stmt w (frame g extra)}
    (code : emit extra a = some d) : Accounts a d := by
  induction a generalizing d <;>
    simp only [emit, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at code
  case op a =>
    subst d
    intro s t _ _
    simp only [Lang.interpret, sem_assign, Weight.expectation_pure, reads, State.perform,
      Cmd.work, add_zero]
    split <;> rfl
  case word x k =>
    obtain ⟨⟨tag, es⟩, _, rfl⟩ := code
    intro s t h _
    rw [Cmd.work, h.active]
    cases live : t.active with
    | false => rw [sem_stopped _ _ _ live, Weight.expectation_pure]; simp
    | true =>
      rw [Lang.interpret, sem_ite_pos (by exact live), Prob.Cmd.draw, sem_sample,
        Weight.expectation_pushforward]
      simp only [reads, State.fill, Nat.cast_add, Nat.cast_one, Weight.expectation_const,
        show Weight.mass (Kuno.uniform (2 ^ w)) = 1 from uniform_prob (by positivity), one_mul,
        ↓reduceIte]
  case uniform x e k =>
    obtain ⟨⟨tag, es⟩, _, rfl⟩ := code
    intro s t h _
    rw [Cmd.work, h.active, h.store]
    cases live : t.active with
    | false => rw [sem_stopped _ _ _ live, Weight.expectation_pure]; simp
    | true =>
      have on : t.store.control = .running := by simpa [State.active] using live
      rw [ite_eq_left rfl]
      rcases Nat.eq_zero_or_pos (e.eval (trim t.store)).toNat with zero | pos
      · rw [bounded_zero .fresh x tag es on zero, Weight.expectation_pure, zero]
        simp [reads, drawWords, invalidBound]
      · exact bounded_cursor x tag es on rfl pos
  case seq a b ia ib =>
    obtain ⟨a', ha, b', hb, rfl⟩ := code
    intro s t h total
    change Weight.IsProbability (Weight.bind (a.run s) b.run) at total
    obtain ⟨one, rest⟩ := total_bind (a.subprob _) b.subprob total
    let tail := fun u => Weight.expectation (sem (Lang.interpret .fresh b') u) reads
    have both := compare (simulate ha h) reads b.work tail tail fun x hx y xy =>
      let eq := ib hb x y xy (rest x hx)
      ⟨eq.le, eq.ge⟩
    rw [Lang.interpret, sem_seq, Weight.expectation_bind, Cmd.work, ← add_assoc,
      ← ia ha s t h one]
    exact le_antisymm both.1 both.2
  case branch p a b ia ib =>
    obtain ⟨a', ha, b', hb, rfl⟩ := code
    intro s t h total
    rw [Cmd.run, Cmd.interpret] at total
    rw [Lang.interpret, Cmd.work]
    by_cases run : p.guard s
    · rw [sem_ite_pos run] at total
      rw [sem_ite_pos ((h.guard p).mp run), ite_eq_left (show p.holds s = true from run)]
      exact ia ha s t h total
    · rw [sem_ite_neg run] at total
      rw [sem_ite_neg (mt (h.guard p).mpr run), ite_eq_right (show p.holds s ≠ true from run)]
      exact ib hb s t h total
  case loop p a ia =>
    obtain ⟨a', ha, rfl⟩ := code
    exact loop_accounts ha (ia ha) p

end Lowering

namespace Program
open Lowering
variable {p : Program w g} {d : Entry w (frame g extra)}

theorem lower_ok (p : Program w g) (fallback : Option String := none)
    (ok : (p.lower? fallback).isSome := by decide +kernel) :
    p.lower? fallback = some (p.lower fallback ok) :=
  (Option.some_get ok).symm

private theorem emitted (code : p.lower? extra = some d) : emit extra p.body = some d.body := by
  simp only [lower?, Option.bind_eq_bind, Option.bind_eq_some_iff] at code
  obtain ⟨c, hc, ok⟩ := code
  split at ok
  · obtain rfl := Option.some.inj ok
    exact hc
  · contradiction

/-- Every finite tape yields a result for a loop-free sampler, including
the case where all available words are rejected. -/
theorem lower_total (code : p.lower? extra = some d) (finite : p.body.LoopFree)
    (t : State w (frame g extra)) : ∃ r, Exec d.body t r :=
  emit_total (emitted code) finite t

/-- Each successful lowering preserves the full distribution of control and
memory under fresh input. This includes all faults and any missing mass. -/
theorem lower_closed (code : p.lower? extra = some d) (t : Store w (frame g extra)) :
    pushforward Result.closed (freshLaw d.body t) =
      pushforward Result.closed (p.law (trim t)) := by
  have sim := emit_relates (emitted code) (count := false) (by simp)
  have law := sim.observe (p := p) (q := ofEntry d) (s := trim t) (t := t)
    (Agree.of_store rfl (by simp)) Result.closed (by
      intro a b h
      simp only [Result.closed, State.result, h.store]
      rfl)
  rw [law_ofEntry] at law
  exact law.symm

/-- If all positive bounds divide the word space, each draw consumes exactly
one physical word. Even a caller observing the counter sees the same law. -/
theorem lower_counting (code : p.lower? extra = some d) (one : p.body.OneWord)
    (t : Store w (frame g extra)) : freshLaw d.body t = p.law (trim t) := by
  have sim := emit_relates (emitted code) (count := true) (fun _ => one)
  have law := sim.observe (p := p) (q := ofEntry d) (s := trim t) (t := t)
    (Agree.of_store rfl (fun _ => rfl)) id (by
      intro a b h
      simp only [id_eq, State.result, h.store, h.cursor rfl]
      rfl)
  simpa only [law_ofEntry, pushforward, id_eq, Weight.bind_pure] using law.symm

/-- For a normalized call, the expected final cursor of the actual
lowered code equals the sum of the source charges, including retries. -/
theorem lower_words (code : p.lower? extra = some d) (t : Store w (frame g extra))
    (total : Weight.IsProbability (p.law (trim t))) :
    exitWords (freshLaw d.body t) = p.words (trim t) := by
  change Weight.mass (pushforward State.result (p.body.run { store := trim t })) = 1 at total
  rw [mass_pushforward] at total
  have work := emit_accounts (emitted code) { store := trim t } { store := t }
    (Agree.of_store rfl (by simp)) total
  rw [exitWords, freshLaw, Weight.expectation_pushforward]
  rw [show reads ({ store := t } : State w (frame g extra)) = 0 by simp [reads], zero_add] at work
  exact work

end Program

/-- A replacement under the closed contract survives lowering. Its input
domain applies to the original slots. The three scratch values are private. -/
theorem Contract.Equivalent.lower {p q : Program w g} {ok : Store w g → Prop}
    {a b : Entry w (Lowering.frame g extra)} (same : (Contract.closed ok).Equivalent p q)
    (left : p.lower? extra = some a) (right : q.lower? extra = some b) :
    (Contract.closed (fun t => ok (Lowering.trim t))).freshOnly.Equivalent a.body b.body := by
  intro t u ht
  cases u with
  | finite | replay => exact False.elim ht
  | fresh =>
    change pushforward Result.closed (freshLaw a.body t) =
      pushforward Result.closed (freshLaw b.body t)
    rw [Program.lower_closed left, Program.lower_closed right]
    exact same (Lowering.trim t) ht

/-- Package a source work comparison as a physical word saving under
independent refill. Equality of observed laws transfers totality. -/
theorem Contract.Equivalent.improves {p q : Program w g} {ok : Store w g → Prop}
    {a b : Entry w (Lowering.frame g extra)} {saving : ℝ≥0∞}
    (same : (Contract.closed ok).Equivalent p q)
    (left : p.lower? extra = some a) (right : q.lower? extra = some b)
    (total : ∀ s, ok s → Weight.IsProbability (p.law s))
    (finite : ∀ s, ok s → p.words s ≠ ∞)
    (bound : ∀ s, ok s → q.words s + saving ≤ p.words s) :
    Logic.Improves (Contract.closed (fun t => ok (Lowering.trim t))).freshOnly
      a.body b.body saving := by
  refine ⟨same.lower left right, ?_, ?_, ?_⟩
  all_goals
    intro t u ht
    cases u <;> first | exact False.elim ht | simp only [Supply.law]
    have prob := total (Lowering.trim t) ht
  · rw [Weight.IsProbability, ← mass_pushforward Result.closed, Program.lower_closed left,
      mass_pushforward, prob]
  · rw [Program.lower_words left t prob]
    exact finite _ ht
  · have full : Weight.IsProbability (q.law (Lowering.trim t)) := by
      have mass := congrArg Weight.mass (same (Lowering.trim t) ht)
      rw [mass_pushforward, mass_pushforward, prob] at mass
      exact mass.symm
    rw [Program.lower_words left t prob, Program.lower_words right t full]
    exact bound _ ht

/-- Close a local quantitative proof on actual program inputs. A claimed
saving must cover any credit supplied by the initial index. -/
theorem Amortized.improves {A B : Type} {p q : Program w g} {ok : Store w g → Prop}
    {I : Boundary A (State w g) (State w g)} {O : Boundary B (State w g) (State w g)}
    {k : A → Weight B} {pre save : A → ℝ≥0∞} {post : B → ℝ≥0∞}
    {a b : Entry w (Lowering.frame g extra)} {saving : ℝ≥0∞}
    (proof : Amortized I p.body.costed q.body.costed O k pre post save)
    (left : p.lower? extra = some a) (right : q.lower? extra = some b)
    (init : ∀ s, ok s → ∃ i, I.left i = Weight.pure { store := s } ∧
      I.right i = Weight.pure { store := s } ∧ saving + pre i ≤ save i ∧ pre i ≠ ∞)
    (obs : O.Agrees (fun x => x.result.closed) (fun y => y.result.closed))
    (total : ∀ s, ok s → Weight.IsProbability (p.law s))
    (finite : ∀ s, ok s → p.words s ≠ ∞) :
    Logic.Improves (Contract.closed (fun t => ok (Lowering.trim t))).freshOnly
      a.body b.body saving := by
  have law : (Contract.closed ok).Equivalent p q := by
    refine Contract.Equivalent.ofRefines proof.law ?_ obs
    intro s hs
    obtain ⟨i, l, r, _⟩ := init s hs
    have h := I.row i
    rwa [l, r] at h
  apply law.improves left right total finite
  intro s hs
  obtain ⟨i, l, r, paid, fin⟩ := init s hs
  have le := proof.bound i
  rw [l, r, Weight.expectation_pure, Weight.expectation_pure] at le
  apply (ENNReal.add_le_add_iff_right fin).mp
  rw [add_assoc]
  exact (add_le_add le_rfl paid).trans (le_self_add.trans le)

namespace Schedule

variable {p : Program w g} {plan : Plan p} {ok : Store w g → Prop} {n : ℝ≥0∞}

/-- Transfer an optional cost certificate to both checked word entries. -/
theorem Plan.Saves.lower {extra : Option String} {x y : Entry w (Lowering.frame g extra)}
    (cost : plan.Saves ok n) (left : p.lower? extra = some x)
    (right : plan.target.lower? extra = some y) :
    Logic.Improves (Contract.closed (fun t => ok (Lowering.trim t))).freshOnly
      x.body y.body n :=
  (plan.on ok).improves left right cost.total cost.finite cost.bound

end Schedule

end Kuno.Sampling
