import Kuno.Sampling.Logic.Refinement

/-!
# Local replacement under fresh input

A suffix observes control, all caller memory and the local slots it can still
read. The draw counter is private. The demand analysis includes operands of
faulting operations and the incoming values of checkpoint fields. It is
independent of the finite-tape scheduler.
-/

namespace Kuno.Sampling
open Lang RelOL
open RelOL.Prob hiding Cmd

variable {w : Nat} {g : Shape}

abbrev Slots (g : Shape) := Finset (Slot g)

namespace Demand

def test : Test w g → Slots g
  | .eq a b | .lt a b => (inputs a).toFinset ∪ (inputs b).toFinset
  | .neg t => test t
  | .both p q => test p ∪ test q

def fields (es : List (Expr w g)) := (es.flatMap inputs).toFinset

def checkpoint : OnEmpty w g → Slots g
  | .unspecified => ∅
  | .need _ es => fields es

def op (L : Slots g) : Op w g → Slots g
  | .skip => L
  | .set x e => if x ∈ L then (inputs e).toFinset ∪ L.erase x else L
  | .mulWide x y a b =>
    if x ∈ L ∨ y ∈ L then (inputs a).toFinset ∪ (inputs b).toFinset ∪ (L.erase y).erase x else L
  | .ctz x e | .load x _ e => (inputs e).toFinset ∪ L.erase x
  | .divRem x y a b => (inputs a).toFinset ∪ (inputs b).toFinset ∪ (L.erase y).erase x
  | .store _ i e => (inputs i).toFinset ∪ (inputs e).toFinset ∪ L
  | .ret _ es => fields es

/-- Each changing round adds at least one slot. The conservative base case
also makes the result safe for any smaller iteration budget. -/
def close (body : Slots g → Slots g) : Nat → Slots g → Slots g
  | 0, _ => Finset.univ
  | n+1, L => if body L ⊆ L then L else close body n (L ∪ body L)

theorem closed (body : Slots g → Slots g) (n : Nat) (L : Slots g) :
    L ⊆ close body n L ∧ body (close body n L) ⊆ close body n L := by
  induction n generalizing L with
  | zero => simp [close]
  | succ n ih =>
    rw [close]
    split
    · exact ⟨Finset.Subset.refl _, by assumption⟩
    · exact ⟨Finset.Subset.trans Finset.subset_union_left (ih _).1, (ih _).2⟩
end Demand

/-- Backwards demand on the scalar frame, for any desired set of outputs. -/
def Cmd.liveIn : Cmd w g → Slots g → Slots g
  | .op a, L => Demand.op L a
  | .word x k, L => Demand.checkpoint k ∪ L.erase x
  | .uniform x e k, L => (inputs e).toFinset ∪ (Demand.checkpoint k ∪ L.erase x)
  | .seq a b, L => a.liveIn (b.liveIn L)
  | .branch p a b, L => Demand.test p ∪ (a.liveIn L ∪ b.liveIn L)
  | .loop p a, L => Demand.close a.liveIn (g.slots + 1) (Demand.test p ∪ L)

/-- An exit retains its payload and all buffers, including any partial writes.
Only a running suffix can inspect scalar slots. -/
structure LiveEq (L : Slots g) (s t : State w g) : Prop where
  control : s.store.control = t.store.control
  mem : s.store.mem = t.store.mem
  slots : s.active = true → ∀ i ∈ L, s.store.slot[i.val] = t.store.slot[i.val]

namespace LiveEq

variable {s t : State w g} {L M : Slots g}

theorem refl (L : Slots g) (s : State w g) : LiveEq L s s :=
  ⟨rfl, rfl, fun _ _ _ => rfl⟩

theorem active (h : LiveEq L s t) : s.active = t.active := by
  simp [State.active, h.control]

theorem closed (h : LiveEq L s t) : s.result.closed = t.result.closed := by
  simp [State.result, Result.closed, h.control, h.mem]

theorem mono (h : LiveEq L s t) (sub : M ⊆ L) : LiveEq M s t :=
  ⟨h.control, h.mem, fun a i hi => h.slots a i (sub hi)⟩

theorem stopped (h : LiveEq L s t) (off : s.active = false) : LiveEq M s t :=
  ⟨h.control, h.mem, by simp [off]⟩

theorem left (h : LiveEq (L ∪ M) s t) : LiveEq L s t := h.mono Finset.subset_union_left
theorem right (h : LiveEq (L ∪ M) s t) : LiveEq M s t := h.mono Finset.subset_union_right

theorem eval {e : Expr w g} (h : LiveEq (inputs e).toFinset s t) (on : s.active = true) :
    e.eval s.store = e.eval t.store := by
  induction e with
  | lit => rfl
  | len => simp [Expr.eval, h.mem]
  | slot i => exact h.slots on i (by simp [inputs])
  | shr _ _ ih => simp only [Expr.eval, ih h]
  | add _ _ u v | sub _ _ u v | mask _ _ u v =>
    simp only [inputs, List.toFinset_append] at h
    simp only [Expr.eval, u h.left, v h.right]

theorem guard {p : Test w g} (h : LiveEq (Demand.test p) s t) : p.guard s ↔ p.guard t := by
  simp only [Test.guard, Test.holds, ← h.active]
  cases on : s.active with
  | false => simp
  | true =>
    suffices p.eval s.store = p.eval t.store by rw [this]
    induction p with
    | eq a b | lt a b =>
      rw [Test.eval, Test.eval, h.left.eval on, h.right.eval on]
    | neg _ ih => rw [Test.eval, Test.eval, ih h]
    | both _ _ u v => rw [Test.eval, Test.eval, u h.left, v h.right]

theorem put {x : Slot g} (h : LiveEq (L.erase x) s t) (v : Word w) :
    LiveEq L { s with store := s.store.put x v } { t with store := t.store.put x v } := by
  refine ⟨h.control, h.mem, fun a i hi => ?_⟩
  simp only [Store.put, Vector.getElem_set]
  split
  · rfl
  · rename_i ne
    exact h.slots a i (Finset.mem_erase.mpr ⟨fun eq => ne (congrArg Fin.val eq.symm), hi⟩)

theorem symm (h : LiveEq L s t) : LiveEq L t s :=
  ⟨h.control.symm, h.mem.symm, fun a i hi => (h.slots (h.active.trans a) i hi).symm⟩

theorem hide {x : Slot g} (h : LiveEq L s t) (dead : x ∉ L) (v : Word w) :
    LiveEq L s { t with store := t.store.put x v } := by
  refine ⟨h.control, h.mem, fun on i hi => ?_⟩
  have ne : x.val ≠ i.val := fun eq => dead ((Fin.ext eq : x = i).symm ▸ hi)
  simp only [Store.put, Vector.getElem_set, ite_eq_right ne]
  exact h.slots on i hi

theorem transport {s' t' : State w g} (h : LiveEq L s t)
    (a : s'.store = s.store) (b : t'.store = t.store) : LiveEq L s' t' := by
  refine ⟨by rw [a, b, h.control], by rw [a, b, h.mem], ?_⟩
  simp only [State.active, a, b]
  exact h.slots

theorem accept {x : Slot g} (h : LiveEq (L.erase x) s t) (i : Nat) :
    LiveEq L (Sampling.accept s x i) (Sampling.accept t x i) :=
  let step := h.put (.ofNat w i)
  ⟨step.control, step.mem, step.slots⟩

private theorem fault (h : LiveEq M s t) (f : Fault) :
    LiveEq L {s with store := {s.store with control := .fault f}}
      {t with store := {t.store with control := .fault f}} :=
  ⟨rfl, h.mem, fun hh => by contradiction⟩

theorem op (o : Op w g) (h : LiveEq (Demand.op L o) s t) :
    LiveEq L (s.perform o) (t.perform o) := by
  unfold State.perform
  rw [← h.active]
  by_cases on : s.active = true
  · simp only [on, ↓reduceIte]
    cases o with
    | skip => exact h
    | set x e =>
      rw [Demand.op] at h
      split at h
      · rw [Op.eval, Op.eval, h.left.eval on]
        exact h.right.put _
      · rename_i dead
        exact ((h.hide dead _).symm.hide dead _).symm
    | mulWide x y a b =>
      rw [Demand.op] at h
      split at h
      · simp only [Op.eval, h.left.left.eval on, h.left.right.eval on]
        exact (h.right.put _).put _
      · rename_i dead
        obtain ⟨dx, dy⟩ := not_or.mp dead
        exact ((((h.hide dx _).hide dy _).symm.hide dx _).hide dy _).symm
    | divRem x y a b =>
      simp only [Op.eval, h.left.left.eval on, h.left.right.eval on]
      split
      · exact h.fault _
      · exact (h.right.put _).put _
    | ctz x e =>
      simp only [Op.eval, h.left.eval on]
      split
      · exact h.fault _
      · exact h.right.put _
    | load x b i =>
      simp only [Op.eval, h.left.eval on, h.mem]
      cases t.store.mem[b.val][(i.eval t.store).toNat]? with
      | none => exact ⟨rfl, rfl, fun hh => by contradiction⟩
      | some v => exact h.right.put v
    | store b i e =>
      simp only [Op.eval, h.left.left.eval on, h.left.right.eval on, h.mem]
      split
      · exact ⟨rfl, rfl, fun hh => by contradiction⟩
      · split
        · exact ⟨h.control, rfl, h.right.slots⟩
        · exact ⟨rfl, rfl, fun hh => by contradiction⟩
    | ret tag es =>
      have fields : es.map (Expr.eval s.store) = es.map (Expr.eval t.store) := by
        apply List.map_congr_left
        intro e he
        apply LiveEq.eval _ on
        exact h.mono (by
          intro i hi
          exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨e, he, List.mem_toFinset.mp hi⟩))
      simp only [Op.eval, fields]
      exact ⟨rfl, h.mem, fun hh => by contradiction⟩
  · simp only [on]
    exact h.stopped (Bool.eq_false_iff.mpr on)

/-- Public observation at a cut. Inactive scalar slots have no observers. -/
def view (L : Slots g) (s : State w g) :=
  (s.result.closed, fun i : {x // x ∈ L} => if s.active then s.store.slot[i.val.val] else 0)

theorem view_eq (h : LiveEq L s t) : view L s = view L t := by
  refine Prod.ext h.closed (funext fun i => ?_)
  simp only [view, ← h.active]
  split
  · exact h.slots (by assumption) i.val i.property
  · rfl

theorem of_view (h : view L s = view L t) : LiveEq L s t := by
  obtain ⟨eq, slots⟩ := Prod.mk.inj h
  have ctrl := congrArg Prod.fst eq
  have sync : s.active = t.active := by
    change s.store.control = t.store.control at ctrl
    simp [State.active, ctrl]
  refine ⟨ctrl, Vector.toArray_inj.mp (congrArg Prod.snd eq), fun on i hi => ?_⟩
  simpa only [← sync, on, ↓reduceIte] using congrFun slots ⟨i,hi⟩

end LiveEq

/-! ## Untouched scalar slots and buffers -/

/-- The unit of the memory frame is a whole named buffer. -/
inductive Location (g : Shape) where
  | slot (i : Slot g)
  | buffer (b : Buffer g)
  deriving DecidableEq

def Location.Value (w : Nat) : Location g → Type
  | .slot _ => Word w
  | .buffer _ => Array (Word w)

def Location.read (s : Store w g) : (l : Location g) → l.Value w
  | .slot x => s.slot[x.val]
  | .buffer a => s.mem[a.val]

def Cmd.writes : Cmd w g → Finset (Location g)
  | .word x _ | .uniform x .. | .op (.set x _) | .op (.ctz x _) | .op (.load x ..) =>
    {.slot x}
  | .op (.mulWide x y ..) | .op (.divRem x y ..) => {.slot x, .slot y}
  | .op (.store b ..) => {.buffer b}
  | .op _ => ∅
  | .seq a b | .branch _ a b => a.writes ∪ b.writes
  | .loop _ a => a.writes

private theorem Location.put {l : Location g} {x : Slot g} (h : l ≠ .slot x)
    (s : Store w g) (v : Word w) : read (s.put x v) l = read s l := by
  cases l with
  | buffer => rfl
  | slot y =>
    have ne : x.val ≠ y.val := fun eq => h (congrArg _ (Fin.ext eq.symm))
    simp [read, Store.put, ne]
    rfl

private theorem Location.operation (s : State w g) (o : Op w g) {l : Location g}
    (h : l ∉ (Cmd.op o).writes) : read (s.perform o).store l = read s.store l := by
  unfold State.perform
  split
  · cases o <;> simp only [Cmd.writes, Finset.mem_singleton, Finset.mem_insert, not_or] at h <;>
      simp only [Op.eval]
    all_goals repeat' first | rfl | split | rw [put (by first | exact h | exact h.1 | exact h.2)]
    cases l <;> try rfl
    rename_i a _ _ _ _ b
    have ne : a.val ≠ b.val := fun eq => h (congrArg _ (Fin.ext eq.symm))
    simp [read, ne]
    rfl
  · rfl

/-- Every supported exit preserves each untouched location, even on faults
and in a potentially diverging loop. -/
theorem Cmd.stable (c : Cmd w g) {l : Location g} (no : l ∉ c.writes)
    (s t : State w g) (ht : t ∈ Weight.support (c.run s)) :
    Location.read t.store l = Location.read s.store l := by
  induction c generalizing s t with
  | op a =>
    obtain rfl : t = s.perform a := Algebra.Weighted.eq_of_mem_support_pure ht
    exact Location.operation s a no
  | word x k | uniform x e k =>
    have hx : l ≠ .slot x := by simpa [writes] using no
    cases on : s.active with
    | false =>
      rw [Cmd.run_stopped _ on] at ht
      rw [Algebra.Weighted.eq_of_mem_support_pure ht]
    | true =>
      first
      | rw [Cmd.run_word on] at ht
      | rw [Cmd.run_uniform on, below] at ht
        split at ht
        · rw [Algebra.Weighted.eq_of_mem_support_pure ht]
          cases l <;> rfl
      rw [pushforward, Weight.mem_support_bind_iff] at ht
      obtain ⟨i, _, hit⟩ := ht
      rw [Algebra.Weighted.eq_of_mem_support_pure hit]
      exact Location.put hx _ _
  | seq a b u v =>
    simp only [writes, Finset.mem_union, not_or] at no
    change t ∈ Weight.support (Weight.bind (a.run s) b.run) at ht
    rw [Weight.mem_support_bind_iff] at ht
    obtain ⟨i, hi, hit⟩ := ht
    exact (v no.2 i t hit).trans (u no.1 s i hi)
  | branch p a b u v =>
    simp only [writes, Finset.mem_union, not_or] at no
    rw [run, interpret] at ht
    by_cases active : p.guard s
    · rw [sem_ite_pos active] at ht
      exact u no.1 s t ht
    · rw [sem_ite_neg active] at ht
      exact v no.2 s t ht
  | loop p a ih =>
    exact (loopSem_support_invariant p.guard a.run
      (fun z => Location.read z.store l = Location.read s.store l)
      (fun u eq _ v hv => (ih no u v hv).trans eq) s rfl t ht).1

/-- Carry an arbitrary relation on two untouched values through an edit. -/
theorem Relates.protect {a b : Cmd w g} {R S : State w g → State w g → Prop}
    (edit : Relates R a b S) (l : Location g) (left : l ∉ a.writes) (right : l ∉ b.writes)
    (P : l.Value w → l.Value w → Prop) :
    Relates (fun s t => R s t ∧ P (Location.read s.store l) (Location.read t.store l)) a b
      (fun s t => S s t ∧ P (Location.read s.store l) (Location.read t.store l)) := by
  rintro s t ⟨h, p⟩
  obtain ⟨J, pair⟩ := edit s t h
  refine ⟨J, pair.margL_eq, pair.margR_eq, fun u v huv => ⟨pair.supported _ _ huv, ?_⟩⟩
  have lu : u ∈ Weight.support (a.run s) := by
    rw [← pair.margL_eq, Algebra.Weighted.mem_support_margL_iff]
    exact ⟨v, huv⟩
  have rv : v ∈ Weight.support (b.run t) := by
    rw [← pair.margR_eq, Algebra.Weighted.mem_support_margR_iff]
    exact ⟨u, huv⟩
  rwa [a.stable left s u lu, b.stable right t v rv]

/-! ## Composing local edits -/

/-- Append to a right-associated source block. This lets a proof focus on a
region that spans the first few instructions without changing the program. -/
def Cmd.append : Cmd w g → Cmd w g → Cmd w g
  | .seq a b, c => a.append (b.append c)
  | a, c => .seq a c

theorem Cmd.run_append (a b : Cmd w g) (s : State w g) :
    (a.append b).run s = Weight.bind (a.run s) b.run := by
  induction a generalizing b s with
  | seq a c ha hc =>
    rw [append, ha]
    change _ = Weight.bind (Weight.bind (a.run s) c.run) b.run
    rw [Weight.bind_assoc]
    exact congrArg (Weight.bind _) (funext (hc b))
  | _ => rfl

/-- A fresh edit with one live interface at both ends. -/
scoped notation:50 a:51 " ≃[" L "] " b:51 => Relates (LiveEq L) a b (LiveEq L)

namespace Relates

/-- An unchanged suffix needs agreement only on its computed inputs. This
includes zero bounds, failed operations and guards on repeated visits. -/
theorem frame (c : Cmd w g) (L : Slots g) : Relates (LiveEq (c.liveIn L)) c c (LiveEq L) := by
  induction c generalizing L with
  | op a => exact .op (fun _ _ h => h.op a)
  | word x k =>
    refine .word (fun _ _ h => h.active) (fun _ _ h _ i => ?_) (fun _ _ h off => h.stopped off)
    have step := h.right.put (.ofFin i)
    exact ⟨step.control, step.mem, step.slots⟩
  | uniform x e k =>
    intro s t h
    cases on : s.active with
    | false =>
      rw [Cmd.run_stopped _ on, Cmd.run_stopped _ (h.active.symm.trans on)]
      exact Coupled.pure (h.stopped on)
    | true =>
      rw [Cmd.run_uniform on, Cmd.run_uniform (h.active.symm.trans on), h.left.eval on]
      unfold below
      split
      · exact Coupled.pure (h.fault .divideZero)
      · exact coupled_same_draw (fun i _ => h.right.right.accept i.val)
  | seq a b u v => exact (u _).seq (v L)
  | branch p a b u v =>
    refine .branch (fun _ _ h => h.left.guard) ?_ ?_
    · exact .consequence (fun _ _ h => h.1.right.left) (u L) (fun _ _ h => h)
    · exact .consequence (fun _ _ h => h.1.right.right) (v L) (fun _ _ h => h)
  | loop p a ih =>
    let L' := (Cmd.loop p a).liveIn L
    have inv : Demand.test p ∪ L ⊆ L' ∧ a.liveIn L' ⊆ L' :=
      Demand.closed a.liveIn (g.slots + 1) (Demand.test p ∪ L)
    refine .loop (LiveEq L') (fun _ _ h => h) (fun _ _ h => (h.mono inv.1).left.guard)
      ?_ (fun _ _ h _ => (h.mono inv.1).right)
    exact .consequence (fun _ _ h => h.1.mono inv.2) (ih L') (fun _ _ h => h)

variable {a b : Cmd w g} {R S : State w g → State w g → Prop} {L : Slots g}

/-- Switch from distribution calculations back to state relations once
the live observations agree. Private slots may still differ at the cut. -/
theorem ofView (law : ∀ s t, R s t →
    pushforward (LiveEq.view L) (a.run s) = pushforward (LiveEq.view L) (b.run t)) :
    Relates R a b (LiveEq L) := by
  intro s t h
  have fin := ne_top_of_le_ne_top ENNReal.one_ne_top (b.subprob t)
  exact ((coupled_observe_iff _ _ fin).mpr (law s t h)).mono fun _ _ e => LiveEq.of_view e

/-- Plug a local edit before a common suffix, keeping every demanded slot live. -/
theorem suffix (c : Cmd w g) (step : Relates R a b (LiveEq (c.liveIn L))) :
    Relates R (.seq a c) (.seq b c) (LiveEq L) :=
  step.seq (frame c L)

/-- A common prefix can be arbitrarily randomized. It must establish the
precondition of the edit for every pair it reaches. -/
theorem prepend (c : Cmd w g) {M : Slots g} (init : ∀ s t, LiveEq M s t → R s t)
    (step : Relates R a b S) :
    Relates (LiveEq (c.liveIn M)) (.seq c a) (.seq c b) S :=
  (frame c M).seq (.consequence init step (fun _ _ h => h))

/-- A proof of matching live outputs closes an entire fresh call. -/
theorem close {p q : Program w g} {ok : Store w g → Prop}
    (init : ∀ s, ok s → R { store := s } { store := s })
    (body : Relates R p.body q.body (LiveEq L)) :
    (Sampling.Contract.closed ok).Equivalent p q :=
  Contract.Equivalent.ofRelates init body fun _ _ h => h.closed

/-- Sequence fragments in the exact association generated by sampler notation. -/
theorem append {c d : Cmd w g} {T : State w g → State w g → Prop}
    (edit : Relates R a b S) (rest : Relates S c d T) :
    Relates R (a.append c) (b.append d) T := by
  intro s t h
  rw [Cmd.run_append, Cmd.run_append]
  exact (edit s t h).bind _ _ rest

/-- Reuse an unchanged fragment under a single live interface. -/
theorem keep (c : Cmd w g) (reads : c.liveIn L ⊆ L) : c ≃[L] c :=
  .consequence (fun _ _ h => h.mono reads) (frame c L) (fun _ _ h => h)

/-- Separate common code before the edit. Matching the shared instruction first
avoids expanding the semantics of two different command trees during search. -/
theorem beforeEdit {c : Cmd w g} (reads : c.liveIn L ⊆ L) (edit : a ≃[L] b) :
    Cmd.seq c a ≃[L] Cmd.seq c b :=
  (keep c reads).seq edit

/-- Separate a common suffix that needs only the live interface. -/
theorem afterEdit {c : Cmd w g} (reads : c.liveIn L ⊆ L) (edit : a ≃[L] b) :
    Cmd.seq a c ≃[L] Cmd.seq b c :=
  edit.seq (keep c reads)

/-- Replace either or both branches under a shared test. -/
theorem branchEdit {c d : Cmd w g} {p : Test w g} (reads : Demand.test p ⊆ L)
    (yes : a ≃[L] b) (no : c ≃[L] d) :
    Cmd.branch p a c ≃[L] Cmd.branch p b d :=
  .branch (fun _ _ h => (h.mono reads).guard)
    (.consequence (fun _ _ h => h.1) yes (fun _ _ h => h))
    (.consequence (fun _ _ h => h.1) no (fun _ _ h => h))

/-- The body must restore every live slot, including reads on the back edge. -/
theorem loopEdit {p : Test w g} (reads : Demand.test p ⊆ L) (step : a ≃[L] b) :
    Cmd.loop p a ≃[L] Cmd.loop p b :=
  .loop (LiveEq L) (fun _ _ h => h) (fun _ _ h => (h.mono reads).guard)
    (.consequence (fun _ _ h => h.1) step (fun _ _ h => h)) (fun _ _ h _ => h)

/-- Close a local proof for every store permitted by the caller. -/
theorem closed {p q : Program w g} {ok : Store w g → Prop} (edit : p.body ≃[L] q.body) :
    (Sampling.Contract.closed ok).Equivalent p q :=
  close (fun _ _ => LiveEq.refl _ _) edit

end Relates

/-- Discharge a concrete unchanged fragment by checking its computed inputs. -/
scoped macro "kuno_frame" : tactic => `(tactic| exact Relates.keep _ (of_decide_eq_true rfl))

/-- Lift a local proof through common code, synchronized tests and loops.
An unexpected read leaves an explicit frame or guard obligation. -/
scoped macro "kuno_context " edit:term : tactic =>
  `(tactic|
    (repeat' first
      | with_reducible exact $edit
      | with_reducible apply Relates.beforeEdit
      | with_reducible apply Relates.afterEdit
      | with_reducible apply Relates.branchEdit
      | with_reducible apply Relates.loopEdit
      | with_reducible apply Relates.keep
      | exact of_decide_eq_true rfl
      | apply Relates.append $edit))

end Kuno.Sampling
