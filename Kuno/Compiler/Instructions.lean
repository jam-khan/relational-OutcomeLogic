import Kuno.Compiler.Registers

/-! # Correctness of instruction selection -/

/-! ## Branch and return rules -/

namespace Kuno.Compiler

open Lang
open Kraken (WellFormedLayout)
set_option maxHeartbeats 300000
set_option maxRecDepth 800

variable {g : Shape} {pin : Pins g} {opt : Passes} {e : Env g}
  {st : State 64 g} {s : MachineData} {i j k : Nat}
  {p : Program} [WellFormedLayout p] {P : MachineState → Prop} {l : String}

/-- Concrete System V integer return. The image includes the complete
post-state of every buffer, the unread input, and the caller's frame. -/
structure Final (e : Env g) (st : State 64 g) (t : MachineData) (scratch : Bool := false) : Prop where
  stack : val t .rsp = val e.entry .rsp + 8
  direction : t.df = false
  preserved : Kraken.X64.SysV.SavedRegs e.entry t
  code : val t .rax = status g st.store.control
  cursor : val t .rdx = num st.cursor
  fields : Outputs e t.dmem 0 (payload st.store.control)
  memory : Image e st t.dmem (privateCells scratch)

def Return (e : Env g) (st : State 64 g) (P : MachineState → Prop) (scratch : Bool := false) :=
  ∀ t, Final e st t scratch → P ⟨t, e.ra⟩

def Continue (pin : Pins g) (e : Env g) (st : State 64 g)
    (p : Program) [WellFormedLayout p] (i : Nat) (P : MachineState → Prop) := ∀ t, Inv pin e st t → Go p i t P

/-- A stopped source state has already returned from the procedure. -/
def Boundary (pin : Pins g) (e : Env g) (st : State 64 g)
    (p : Program) [WellFormedLayout p] (i : Nat) (P : MachineState → Prop) :=
  if st.active then Continue pin e st p i P else Return e st P pin.scratch

theorem Boundary.move (h : Boundary pin e st p j P)
    (step : ∀ t, Inv pin e st t → Go p j t P → Go p i t P) : Boundary pin e st p i P := by
  unfold Boundary at *
  cases hs : st.active <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at h ⊢
  · exact h
  · exact fun t ht => step t ht (h t ht)

theorem Span.leave {x : W} (h : Span p i j (Compiler.leave pin x))
    (iv : Inv pin e st s) (code : x = status g st.store.control)
    (outs : Outputs e s.dmem 0 (payload st.store.control))
    (fit : (payload st.store.control).length ≤ e.cap) (next : Return e st P pin.scratch) :
    Go p i s P := by
  obtain ⟨_, flush, h⟩ := h.cut
  apply flush.finish iv
  intro t rs mem keep
  obtain ⟨_, h, hr⟩ := h.cut
  obtain ⟨_, ha, hd⟩ := h.cut
  apply ha.imm
  apply hd.mov
  obtain ⟨_, _, _, cur, sp, dir, saved⟩ := rs
  apply hr.ret (ra := e.ra)
  · change Has t.dmem (val t .rsp) _
    rw [sp]
    exact mem.ret
  · apply next
    refine ⟨congrArg (· + 8) sp, dir.trans mem.valid.direction, saved, code, cur, ?_, mem⟩
    intro n v hv
    have lt := (List.getElem?_eq_some_iff.mp hv).choose
    exact keep.out _ (by omega) v (outs n v hv)

def stop (s : State 64 g) (c : Control 64) : State 64 g :=
  { s with store := { s.store with control := c } }

theorem Span.fault {f : Fault} (h : Span p i j (Compiler.leave pin (faultId f)))
    (iv : Inv pin e st s) (next : Boundary pin e (stop st (.fault f)) p k P) : Go p i s P :=
  h.leave (iv.control (.fault f)) rfl (by simp [payload, Outputs]) (by simp [payload]) next

theorem Span.checkLT {a b : Reg64} {bad : Program}
    (h : Span p i j (Compiler.check l a (arg b) .c bad))
    (yes : (val s a).ult (val s b) = true → ∀ f, Go p j { s with status := f } P)
    (no : (val s a).ult (val s b) = false → ∀ u v, Span p u v bad →
      ∀ f, Go p u { s with status := f } P) : Go p i s P := by
  obtain ⟨_, h, hm⟩ := h.cut
  obtain ⟨_, h, hbad⟩ := h.cut
  obtain ⟨_, hc, hj⟩ := h.cut
  apply hc.cmp
  intro f _ hcf
  apply hj.jcc hm.target
  simp only [CondCode.interp, hcf]
  cases he : (val s a).ult (val s b) with
  | true => exact hm.label (yes he f)
  | false => exact no he _ _ hbad f

theorem Span.checkNZ {a : Reg64} {f : Fault}
    (h : Span p i j (Compiler.check l a (lit 0) .nz (Compiler.leave pin (faultId f))))
    (iv : Inv pin e st s)
    (yes : val s a ≠ 0 → ∀ flags, Go p j { s with status := flags } P)
    (no : val s a = 0 → Boundary pin e (stop st (.fault f)) p k P) : Go p i s P := by
  obtain ⟨_, h, hm⟩ := h.cut
  obtain ⟨_, h, hbad⟩ := h.cut
  obtain ⟨_, hc, hj⟩ := h.cut
  apply hc.cmpZero
  intro flags hz
  apply hj.jcc hm.target
  simp only [CondCode.interp, hz]
  by_cases z : val s a = 0
  · simp only [z, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact hbad.fault (s := { s with status := flags }) iv (no z)
  · simp only [beq_eq_false_iff_ne.mpr z, Bool.not_false, ↓reduceIte]
    exact hm.label (yes z flags)

private theorem base_inv (free : pin.bound = none) (iv : Inv pin e st s) (v : W) :
    Inv pin e st (set s pin.base v) := by
  unfold Pins.base
  split
  · exact iv.scratchDX free v
  · rename_i h
    simp at h
    exact ⟨iv.1, iv.2.1, ⟨iv.2.2.1.1, by simp [Mirrors, h], iv.2.2.1.2.2⟩, iv.2.2.2⟩

private theorem Span.loadLimit {a : Buffer g} (h : Span p i j (Compiler.loadLimit pin a))
    (free : pin.bound = none) (iv : Inv pin e st s)
    (next : ∀ t, Inv pin e st t → val t .rax = val s .rax → val t .rcx = val s .rcx →
      val t (pin.limit a) = num (e.size a) → Go p j t P) : Go p i s P := by
  unfold Compiler.loadLimit at h
  unfold Pins.limit at next
  split at h
  · rename_i hit
    rw [h.empty]
    exact next s iv rfl rfl (by rw [ite_eq_left hit]; exact iv.length hit)
  · rename_i miss
    apply h.frameLoad iv (iv.2.1.len a)
    rw [ite_eq_right miss] at next
    refine next _ (base_inv free iv _) ?_ ?_ ?_ <;> unfold Pins.base <;> split <;> rfl

theorem Span.loadPointer {a : Buffer g} (h : Span p i j (Compiler.loadPointer pin a))
    (ok : pin.hasPointer a = true ∨ pin.bound = none) (iv : Inv pin e st s)
    (next : ∀ t, Inv pin e st t → val t .rax = val s .rax → val t .rcx = val s .rcx →
      val t (pin.address a) = e.base a → Go p j t P) : Go p i s P := by
  unfold Compiler.loadPointer at h
  unfold Pins.address at next
  split at h
  · rename_i hit
    rw [h.empty]
    rw [ite_eq_left hit] at next
    exact next s iv rfl rfl (iv.pointer hit)
  · rename_i miss
    have free := ok.resolve_left miss
    apply h.frameLoad iv (iv.2.1.ptr a)
    rw [ite_eq_right miss] at next
    refine next _ (base_inv free iv _) ?_ ?_ ?_ <;> unfold Pins.base <;> split <;> rfl

theorem Span.bounds {a : Buffer g} (h : Span p i j (Compiler.bounds pin l a))
    (free : pin.bound = none) (iv : Inv pin e st s)
    (yes : (val s .rax).toNat < st.store.mem[a.val].size →
      ∀ t, Inv pin e st t → val t .rax = val s .rax → val t .rcx = val s .rcx →
        val t (pin.address a) = e.base a → Go p j t P)
    (no : ¬ (val s .rax).toNat < st.store.mem[a.val].size →
      Boundary pin e (stop st (.fault .bounds)) p k P) : Go p i s P := by
  obtain ⟨_, h, hp⟩ := h.cut
  obtain ⟨_, hl, hc⟩ := h.cut
  apply hl.loadLimit free iv
  intro t ht ax cx lim
  have he : (val t .rax).ult (val t (pin.limit a)) =
      decide ((val s .rax).toNat < st.store.mem[a.val].size) := by
    rw [ax, lim, BitVec.ult_eq_decide, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (iv.2.1.valid.fit a), iv.2.1.size]
  apply hc.checkLT
  · rw [he]
    intro lt f
    apply hp.loadPointer (s := {t with status := f}) (.inr free) ht
    exact fun u hu a' c' => yes (of_decide_eq_true lt) u hu (a'.trans ax) (c'.trans cx)
  · rw [he]
    intro ge u v hbad f
    exact hbad.fault (s := {t with status := f}) ht (no (of_decide_eq_false ge))

theorem Span.checkedBase {a : Buffer g} {fact : Guard g} {idx : Expr 64 g}
    (h : Span p i j (Compiler.checkedBase pin l a (guardedBy fact a idx)))
    (free : pin.bound = none) (iv : Inv pin e st s) (safe : ValidGuard fact st) (hx : val s .rax = idx.eval st.store)
    (yes : (val s .rax).toNat < st.store.mem[a.val].size →
      ∀ t, Inv pin e st t → val t .rax = val s .rax → val t .rcx = val s .rcx →
        val t (pin.address a) = e.base a → Go p j t P)
    (no : ¬ (val s .rax).toNat < st.store.mem[a.val].size →
      Boundary pin e (stop st (.fault .bounds)) p k P) : Go p i s P := by
  unfold Compiler.checkedBase at h
  split at h
  · rename_i cond
    have lt : (val s .rax).toNat < st.store.mem[a.val].size := by
      rw [hx]
      cases idx <;> try contradiction
      exact safe (.index _ a) (of_decide_eq_true cond)
    exact h.loadPointer (.inr free) iv (yes lt)
  · exact h.bounds free iv yes no

theorem Span.chooseBranch {lt fall : Bool} {y n : String} {u v : Nat}
    (h : Span p i j (Compiler.chooseBranch lt fall y n))
    (hy : Target p y u) (hn : Target p n v) (adj : fall = true → u = j)
    (next : Go p (if (if lt then s.status.cf else s.status.zf) then u else v) s P) :
    Go p i s P := by
  cases fall with
  | false =>
    change Span p i j (_ ++ jump n) at h
    obtain ⟨_, hb, hj⟩ := h.cut
    apply hb.jcc hy
    cases lt
    · cases he : s.status.zf <;> simp only [CondCode.interp, he, Bool.false_eq_true,
        ↓reduceIte] at next ⊢
      · exact hj.jmp hn next
      exact next
    · cases he : s.status.cf <;> simp only [CondCode.interp, he, Bool.false_eq_true,
        ↓reduceIte] at next ⊢
      · exact hj.jmp hn next
      exact next
  | true =>
    apply h.jcc hn
    rw [adj rfl] at next
    cases lt
    · cases hz : s.status.zf <;> simpa [CondCode.interp, hz] using next
    · cases hc : s.status.cf <;> simpa [CondCode.interp, hc] using next

theorem Span.comparison {a b : Expr 64 g}
    (h : Span p i j (Compiler.comparison pin opt a b))
    (iv : Inv pin e st s) (hd : pairDepth a b ≤ e.cap)
    (next : ∀ t, Inv pin e st t →
      t.status.zf = (a.eval st.store == b.eval st.store) →
      t.status.cf = (a.eval st.store).ult (b.eval st.store) → Go p j t P) : Go p i s P := by
  simp only [pairDepth, maxBound] at hd
  unfold Compiler.comparison at h
  split at h
  · rename_i r hr
    split at hr <;> try contradiction
    split at h
    · rename_i src hs
      apply h.compare (direct_value hs iv)
      intro f zf cf
      rw [resident_value hr iv] at zf cf
      exact next _ iv zf cf
    · obtain ⟨_, he, hc⟩ := h.cut
      apply evalExpr opt b st (by omega) he iv
      intro t ht _ hx _
      apply hc.cmp
      intro f zf cf
      rw [resident_value hr ht, hx] at zf cf
      exact next _ ht zf cf
  · apply evalBinary (b := b) (opt := opt) (d := 0) (by omega)
      (evalExpr opt a st (by omega)) (evalExpr opt b st (by omega)) h iv
    intro k t src hc ht _ hx hz _
    apply hc.compare hz
    intro f zf cf
    rw [hx] at zf cf
    exact next _ ht zf cf

theorem Span.compareTo {a b : Expr 64 g} {lt fall : Bool} {y n : String} {u v : Nat}
    (h : Span p i j (Compiler.compareTo pin opt a b lt fall y n))
    (iv : Inv pin e st s) (hd : pairDepth a b ≤ e.cap)
    (hy : Target p y u) (hn : Target p n v) (adj : fall = true → u = j)
    (next : Continue pin e st p (if (if lt then (a.eval st.store).ult (b.eval st.store)
      else a.eval st.store == b.eval st.store) then u else v) P) : Go p i s P := by
  obtain ⟨_, h, hb⟩ := h.cut
  apply h.comparison iv hd
  intro t ht zf cf
  apply hb.chooseBranch hy hn adj
  rw [zf, cf]
  exact next _ ht

theorem Span.test {q : Test 64 g} {y n : String} {u v : Nat} {fall : Bool}
    (h : Span p i j (Compiler.test pin opt fall l y n q))
    (iv : Inv pin e st s) (hd : testDepth q ≤ e.cap)
    (hy : Target p y u) (hn : Target p n v) (adj : fall = true → u = j)
    (next : Continue pin e st p (if q.eval st.store then u else v) P) : Go p i s P := by
  induction q generalizing s i j l y n u v fall with
  | eq a b => exact h.compareTo iv hd hy hn adj next
  | lt a b => exact h.compareTo iv hd hy hn adj next
  | neg q ih =>
    apply ih (l := l) (fall := false) h iv hd hn hy (by simp)
    cases he : q.eval st.store <;> simpa [Test.eval, he] using next
  | both a b ia ib =>
    simp only [testDepth, maxBound] at hd
    obtain ⟨_, h, hb⟩ := h.cut
    obtain ⟨_, ha, hm⟩ := h.cut
    apply ia ha iv hd.1 hm.target hn (fun _ => rfl)
    cases he : a.eval st.store with
    | false =>
      simpa [Test.eval, he] using next
    | true =>
      intro t ht
      apply hm.label
      apply ib hb ht hd.2 hy hn adj
      simpa [Test.eval, he] using next

/-!
## Destination registers

Destination-directed loads, copies and arithmetic for a single writable slot.
-/

theorem destination_eq {x : Slot g} {r : Reg64} (hr : destination pin opt x = some r) :
    counterReg pin x = some r := by
  unfold destination at hr
  split at hr <;> first | assumption | contradiction

theorem Span.fetchTo {x : Slot g} {b r : Reg64} {v : W}
    (h : Span p i j (Compiler.fetchTo pin opt x b r)) (iv : Inv pin e st s)
    (cell : Has s.dmem (index (val s b) (val s r)) v)
    (next : Continue pin e {st with store := st.store.put x v} p j P) : Go p i s P := by
  unfold Compiler.fetchTo at h
  split at h
  · rename_i dst hr
    exact h.fetch cell (next _ ((iv.counter (destination_eq hr)).2 _))
  · obtain ⟨_, fetch, store⟩ := h.cut
    apply fetch.fetch cell
    refine store.assign (x := x) (e := e) (st := st) ?_ rfl ?_
    · exact iv
    exact fun _ ht _ => next _ ht

private theorem Span.destructive {x y : Slot g} {b : Expr 64 g} {code : Program}
    {alu : RegOrMem .W64 → Operand .W64 → Operation .W64}
    (h : Span p i j code) (eq : Compiler.destructive pin opt x y b alu = some code)
    (iv : Inv pin e st s) (hd : depth b ≤ e.cap)
    (next : ∀ k t r src, Span p k j (one (alu (reg r) src)) → Inv pin e st t →
      x = y → counterReg pin x = some r → Source t src (b.eval st.store) → Go p k t P) :
    Go p i s P := by
  unfold Compiler.destructive at eq
  split at eq <;> try contradiction
  rename_i ok
  have same := beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).2
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp eq
  split at h
  · rename_i src hs
    exact next _ s r src h iv same hr (direct_value hs iv)
  · obtain ⟨_, eval, step⟩ := h.cut
    apply evalExpr opt b st (by simpa using hd) eval iv
    exact fun t ht _ hx _ => next _ t r _ step ht same hr (.reg .rax rfl hx)

private theorem Span.update {x : Slot g} {a : Expr 64 g} {code : Program}
    (h : Span p i j code) (eq : Compiler.update pin opt x a = some code)
    (iv : Inv pin e st s) (hd : depth a ≤ e.cap)
    (next : Continue pin e { st with store := st.store.put x (a.eval st.store) } p j P) :
    Go p i s P := by
  unfold Compiler.update at eq
  split at eq <;> try contradiction
  all_goals
    apply h.destructive eq iv (by simp only [depth] at hd; omega)
    intro _ t r src inst ht same ok input
    subst_vars
    obtain ⟨old, write⟩ := ht.counter ok
    first | apply inst.add input | apply inst.sub input | apply inst.mask input
    intro flags
    rw [old]
    exact next _ (write _)

private theorem Span.advance {x : Slot g} {a : Expr 64 g} {code : Program}
    (h : Span p i j code) (eq : Compiler.advance pin opt x a = some code)
    (iv : Inv pin e st s)
    (next : Continue pin e { st with store := st.store.put x (a.eval st.store) } p j P) :
    Go p i s P := by
  unfold Compiler.advance at eq
  split at eq <;> try contradiction
  rename_i y k
  split at eq <;> try contradiction
  rename_i ok
  have same := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  subst y
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp eq
  obtain ⟨current, update⟩ := iv.counter hr
  apply h.addImm
  intro flags
  rw [current]
  exact next _ (update _)

theorem Span.setCode {x : Slot g} {a : Expr 64 g}
    (h : Span p i j (Compiler.setCode pin opt x a)) (iv : Inv pin e st s) (hd : depth a ≤ e.cap)
    (next : Continue pin e { st with store := st.store.put x (a.eval st.store) } p j P) :
    Go p i s P := by
  unfold Compiler.setCode at h
  split at h
  · rename_i self
    subst a
    rw [h.empty]
    simp only [Expr.eval, Store.put, Vector.set_getElem_self] at next
    exact next s iv
  split at h
  · rename_i dst src hr hs
    exact h.moveSource (direct_value hs iv) (next _ ((iv.counter (destination_eq hr)).2 _))
  · cases eq : Compiler.update pin opt x a <;> rw [eq] at h
    case some => exact h.update eq iv hd next
    simp only [Option.getD_none] at h
    cases eq : Compiler.advance pin opt x a <;> rw [eq] at h
    case some => exact h.advance eq iv next
    simp only [Option.getD_none] at h
    obtain ⟨_, he, hp⟩ := h.cut
    apply evalExpr opt a st (Nat.zero_add _ ▸ hd) he iv
    intro t ht _ hx _
    apply hp.assign (x := x) ht hx
    exact fun u hu _ => next u hu

/-! ## Primitive statements -/

theorem Boundary.resume (next : Boundary pin e st p j P) (ha : st.active = true) :
    Continue pin e st p j P := by simpa [Boundary, ha] using next

theorem Span.loadAt {x : Slot g} {a : Buffer g} {idx : Expr 64 g} {fact : Guard g}
    (h : Span p i j (Compiler.loadAt pin opt fact l x a idx)) (safe : ValidGuard fact st)
    (free : pin.bound = none) (iv : Inv pin e st s) (ha : st.active = true) (hx : val s .rax = idx.eval st.store)
    (next : Boundary pin e { st with store := (Op.load x a idx).eval st.store } p j P) :
    Go p i s P := by
  obtain ⟨_, hc, hf⟩ := h.cut
  apply hc.checkedBase (k := j) free iv safe hx
  · intro bound t' ht' ax _ base
    rw [hx] at bound
    have someVal := Array.getElem?_eq_getElem bound
    simp only [Op.eval, someVal] at next
    have readCell := ht'.2.1.data a _ _ someVal
    simp only [Env.addr, BitVec.ofNat_toNat, BitVec.setWidth_eq] at readCell
    rw [← congrArg (index (e.base a)) (ax.trans hx), ← base] at readCell
    exact hf.fetchTo ht' readCell (next.resume ha)
  · intro bound
    rw [hx] at bound
    simp only [Op.eval, Array.getElem?_eq_none (Nat.le_of_not_gt bound)] at next
    exact next

private theorem directSafe {fact : Guard g} {idx : Expr 64 g} {a : Buffer g} {r : Reg64}
    (safe : ValidGuard fact st) (eq : directIndex pin opt fact a idx = some r) :
    (idx.eval st.store).toNat < st.store.mem[a.val].size ∧ resident pin opt idx = some r := by
  unfold directIndex at eq
  split at eq <;> try contradiction
  rename_i ok
  refine ⟨?_, eq⟩
  have guarded := (Bool.and_eq_true_iff.mp ok).2
  cases idx <;> try contradiction
  exact safe (.index _ a) (of_decide_eq_true guarded)

theorem Span.product {a b : Expr 64 g}
    (h : Span p i j (Compiler.product pin opt a b)) (iv : Inv pin e st s)
    (hd : pairDepth a b ≤ e.cap)
    (next : ∀ t, Inv pin e st t → ∀ f,
      let z := (a.eval st.store).toNat * (b.eval st.store).toNat
      Go p j { set (set t .rax (num z)) .rdx (num (z / 2 ^ 64)) with status := f } P) :
    Go p i s P := by
  unfold Compiler.product at h
  split at h
  · rename_i r hr
    split at hr <;> try contradiction
    obtain ⟨_, ha, hm⟩ := h.cut
    apply evalExpr opt a st (by unfold pairDepth at hd; omega) ha iv
    intro t ht _ hx _
    apply hm.mul
    intro f
    dsimp only
    rw [hx, resident_value hr ht]
    exact next t ht f
  split at h
  · rename_i r hr
    split at hr <;> try contradiction
    obtain ⟨_, hb, hm⟩ := h.cut
    apply evalExpr opt b st (by unfold pairDepth at hd; omega) hb iv
    intro t ht _ hy _
    apply hm.mul
    intro f
    dsimp only
    rw [hy, resident_value hr ht, Nat.mul_comm (b.eval st.store).toNat]
    exact next t ht f
  obtain ⟨_, hp, hm⟩ := h.cut
  apply hp.pair iv hd
  intro t ht hx hy
  apply hm.mul
  intro f
  dsimp only
  rw [hx, hy]
  exact next t ht f

private theorem Span.divisionCheck {b : Expr 64 g} {fact : Guard g}
    (h : Span p i j (Compiler.divisionCheck pin opt fact l b)) (safe : ValidGuard fact st)
    (iv : Inv pin e st s) (hy : val s .rcx = b.eval st.store)
    (yes : val s .rcx ≠ 0 → ∀ flags, Go p j { s with status := flags } P)
    (no : val s .rcx = 0 → Boundary pin e (stop st (.fault .divideZero)) p k P) : Go p i s P := by
  unfold Compiler.divisionCheck at h
  split at h
  · rename_i proven
    rw [h.empty]
    exact yes (by rw [hy]; exact divisor_ne_zero safe (Bool.and_eq_true_iff.mp proven).2) s.status
  exact h.checkNZ iv yes no

private theorem Span.coreOp {a : Op 64 g} {fact : Guard g}
    (h : Span p i j (Compiler.coreOp pin opt fact l a)) (safe : ValidGuard fact st)
    (permit : pin.bound = none ∨ keepsLimit pin opt fact a = true)
    (iv : Inv pin e st s) (ha : st.active = true) (hd : opDepth a ≤ e.cap)
    (next : Boundary pin e { st with store := a.eval st.store } p j P) : Go p i s P := by
  cases a with
  | skip =>
    rw [h.empty]
    exact next.resume ha s iv
  | set x a =>
    rw [Compiler.coreOp] at h
    exact h.setCode iv hd (next.resume ha)
  | mulWide hi lo a b =>
    have free : pin.bound = none := permit.resolve_right (by simp [keepsLimit])
    obtain ⟨_, h, hl⟩ := h.cut
    obtain ⟨_, h, hh⟩ := h.cut
    apply h.product iv hd
    intro t ht f
    dsimp only
    refine hh.assign (x := hi) (st := st) (e := e) ?_ rfl ?_
    · exact ht.scratchDX free (num ((a.eval st.store).toNat * (b.eval st.store).toNat / 2^64))
    intro u hu eq
    apply hl.assign (x := lo) hu (v := num ((a.eval st.store).toNat * (b.eval st.store).toNat))
    · rw [eq.1]
      rfl
    · exact fun z hz _ => next.resume ha z hz
  | divRem q r a b =>
    have free : pin.bound = none := permit.resolve_right (by simp [keepsLimit])
    obtain ⟨_, h, hr⟩ := h.cut
    obtain ⟨_, h, hq⟩ := h.cut
    obtain ⟨_, h, hdv⟩ := h.cut
    obtain ⟨_, h, hz⟩ := h.cut
    obtain ⟨_, hp, hc⟩ := h.cut
    apply hp.pair iv hd
    intro t ht hx hy
    apply hc.divisionCheck (k := j) safe ht hy
    · intro nz flags
      have nb : b.eval st.store ≠ 0 := hy ▸ nz
      simp only [Op.eval, beq_eq_false_iff_ne.mpr nb, Bool.false_eq_true, ↓reduceIte] at next
      apply hz.zero
      refine hdv.div ?_ ?_ ?_
      · rfl
      · exact nz
      intro f
      change Go p _ { set (set (set { t with status := flags } .rdx 0) .rax
        (val t .rax / val t .rcx)) .rdx (val t .rax % val t .rcx) with status := f } P
      rw [hx, hy]
      refine hq.assign (x := q) (e := e) (st := st) ?_ rfl ?_
      · exact ht.scratchDX free (a.eval st.store % b.eval st.store)
      intro u hu eq
      refine hr.assign (x := r) hu (v := a.eval st.store % b.eval st.store) ?_ ?_
      · rw [eq.2.1]
        rfl
      exact fun z hz' _ => next.resume ha z hz'
    · intro z
      have nb := hy.symm.trans z
      simp only [Op.eval, nb, beq_self_eq_true, ↓reduceIte] at next
      exact next
  | ctz x a =>
    obtain ⟨_, h, hp⟩ := h.cut
    obtain ⟨_, h, hz⟩ := h.cut
    obtain ⟨_, he, hc⟩ := h.cut
    apply evalExpr opt a st (Nat.zero_add _ ▸ hd) he iv
    intro t ht _ hx _
    apply hc.checkNZ (k := j) ht
    · intro nz flags
      have nb : a.eval st.store ≠ 0 := hx ▸ nz
      simp only [Op.eval, beq_eq_false_iff_ne.mpr nb, Bool.false_eq_true, ↓reduceIte] at next
      apply hz.ctz
      intro f
      refine hp.assign (x := x) (e := e) (st := st) (v := (a.eval st.store).ctz) ?_ ?_ ?_
      · exact ht
      · exact congrArg BitVec.ctz hx
      exact fun u hu _ => next.resume ha u hu
    · intro z
      have nb := hx.symm.trans z
      simp only [Op.eval, nb, beq_self_eq_true, ↓reduceIte] at next
      exact next
  | load x a idx =>
    rw [Compiler.coreOp] at h
    split at h
    · rename_i r hr
      obtain ⟨lt, resident⟩ := directSafe safe hr
      obtain ⟨_, hp, fetch⟩ := h.cut
      apply hp.loadPointer (permit.symm.imp_left (fun h => (Bool.and_eq_true_iff.mp h).1)) iv
      intro t ht _ _ base
      have idxVal := resident_value resident ht
      have hv := Array.getElem?_eq_getElem lt
      have cell := ht.2.1.data a _ _ hv
      simp only [Env.addr, BitVec.ofNat_toNat, BitVec.setWidth_eq] at cell
      rw [← congrArg (index (e.base a)) idxVal, ← base] at cell
      simp only [Op.eval, hv] at next
      exact fetch.fetchTo ht cell (next.resume ha)
    rename_i miss
    have free := permit.resolve_right (by simp [keepsLimit, miss])
    obtain ⟨_, he, hl⟩ := h.cut
    apply evalExpr opt idx st (Nat.zero_add _ ▸ hd) he iv
    exact fun _ ht _ hx _ => hl.loadAt safe free ht ha hx next
  | store a idx b =>
    cases perm : g.buffers.get a with
    | ro =>
      simp only [Compiler.coreOp, Op.eval, perm, beq_self_eq_true, ↓reduceIte] at h next
      exact h.fault iv next
    | rw =>
      have ne : (Access.rw == .ro) = false := rfl
      simp only [Compiler.coreOp, Op.eval, perm, ne, Bool.false_eq_true, ↓reduceIte] at h next
      split at h
      · rename_i r v hr hv
        obtain ⟨lt, resident⟩ := directSafe safe hr
        rw [ite_eq_left lt] at next
        obtain ⟨_, hp, hw⟩ := h.cut
        apply hp.loadPointer (permit.symm.imp_left (fun h => (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1)) iv
        intro t ht _ _ base
        have idxVal := resident_value resident ht
        have dataVal := resident_value hv ht
        rw [ht.2.1.size] at lt
        obtain ⟨old, cell⟩ := ht.2.1.space (.elt a (idx.eval st.store).toNat) lt
        have upd := ht.2.1.save perm lt (b.eval st.store)
        simp only [Env.addr, BitVec.ofNat_toNat, BitVec.setWidth_eq] at cell upd
        apply hw.save (x := old)
        · rw [base, idxVal]; exact cell
        rw [base, idxVal, dataVal]
        exact next.resume ha _ ⟨ht.1, upd, ht.2.2⟩
      rename_i miss
      have free := permit.resolve_right (by
        intro ok
        obtain ⟨pair, v⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true_iff.mp pair).2
        obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp v
        exact miss r z hr hz)
      obtain ⟨_, h, hw⟩ := h.cut
      obtain ⟨_, hp, hc⟩ := h.cut
      apply hp.pair iv hd
      intro t ht hx hy
      apply hc.checkedBase (k := j) free ht safe hx
      · intro bound t' ht' ax cx base
        rw [hx] at bound
        rw [ite_eq_left bound] at next
        rw [ht'.2.1.size] at bound
        obtain ⟨v, hv⟩ := ht'.2.1.space (.elt a (idx.eval st.store).toNat) bound
        have upd := ht'.2.1.save perm bound (b.eval st.store)
        simp only [Env.addr, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hv upd
        rw [← (ax.trans hx), ← base] at hv
        rw [← congrArg (index (e.base a)) (ax.trans hx),
          ← congrArg (write t'.dmem (index (e.base a) (val t' .rax))) (cx.trans hy)] at upd
        rw [← base] at upd
        refine hw.save (x := v) ?_ ?_
        · exact hv
        apply next.resume ha
        exact ⟨ht'.1, upd, ht'.2.2⟩
      · intro bound
        rw [hx] at bound
        rw [ite_eq_right bound] at next
        exact next
  | ret k es =>
    obtain ⟨_, hf, hr⟩ := h.cut
    rw [opDepth, maxBound] at hd
    apply hf.fields iv hd.2 (by simpa using hd.1)
    intro t ht out _
    exact hr.leave (ht.control (.done k (es.map (Expr.eval st.store)))) rfl out (by simpa [payload] using hd.1) next

theorem Span.op {a : Op 64 g} {fact : Guard g}
    (h : Span p i j (Compiler.op pin opt fact l a)) (safe : ValidGuard fact st)
    (iv : Inv pin e st s) (ha : st.active = true) (hd : opDepth a ≤ e.cap)
    (next : Boundary pin e { st with store := a.eval st.store } p j P) : Go p i s P := by
  unfold Compiler.op at h
  split at h
  · obtain ⟨_, core, restore⟩ := h.cut
    apply core.coreOp safe (.inl rfl) iv.loose ha hd
    unfold Boundary at next ⊢
    split <;> rename_i live
    · rw [ite_eq_left live] at next
      exact fun _ ht => restore.reload ht next
    · rw [ite_eq_right live] at next
      exact next
  · rename_i keep
    apply h.coreOp safe _ iv ha hd next
    by_cases free : pin.bound = none
    · exact .inl free
    · right; simpa [Option.isSome_iff_ne_none, free] using keep

theorem Image.cursor_lt {m : DataMem} {pending : Slot g → Prop} {loan : Option (Loan g)} {bank : Bank g}
    (h : Image e st m pending loan bank) : st.cursor < 2 ^ 64 := by
  have hc := h.count
  have hl : e.count < 2 ^ 64 := (val e.entry .rdx).isLt
  omega

/-- Check availability before any writes, including on a fused retry. -/
theorem Span.request {tag : String} {es : List (Expr 64 g)}
    (h : Span p i j (check l .r9 (arg .r8) .c (Compiler.fields pin opt 0 es ++ Compiler.leave pin (needId g tag))))
    (iv : Inv pin e st s) (hd : max es.length (fieldsDepth es) ≤ e.cap)
    (yes : ∀ word us, st.tape = word :: us → ∀ f : StatusFlags,
      Has s.dmem (index (val s .rsi) (val s .r9)) (.ofFin word) → Go p j { s with status := f } P)
    (empty : st.tape = [] → Return e (stop st (.need tag (es.map (Expr.eval st.store)))) P pin.scratch) :
    Go p i s P := by
  have cur : val s .r9 = num st.cursor := iv.1.2.2.2.1
  have cmp : (val s .r9).ult (val s .r8) = decide (st.cursor < e.count) := by
    rw [cur, show val s .r8 = val e.entry .rdx from iv.1.2.2.1, BitVec.ult_eq_decide, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt iv.2.1.cursor_lt]
    rfl
  have total := iv.2.1.count
  apply h.checkLT
  · rw [cmp]
    intro lt f
    have := of_decide_eq_true lt
    cases ht : st.tape with
    | nil => simp [ht] at total; omega
    | cons word us =>
      have fetch := iv.2.1.tape 0 word (by rw [ht]; rfl)
      have cell : Has s.dmem (index (val s .rsi) (val s .r9)) (.ofFin word) := by
        rw [show val s .rsi = val e.entry .rsi from iv.1.2.1, cur]
        exact fetch
      exact yes word us ht f cell
  · rw [cmp]
    intro nlt u v hbad f
    have := of_decide_eq_false nlt
    cases ht : st.tape with
    | cons word us => simp [ht] at total; omega
    | nil =>
      obtain ⟨_, hfields, hr⟩ := hbad.cut
      rw [maxBound] at hd
      refine hfields.fields (e := e) (st := st) ?_ hd.2 (by simpa using hd.1) ?_
      · exact iv
      intro t ht' outs _
      exact hr.leave (ht'.control (.need tag (es.map (Expr.eval st.store)))) rfl outs
        (by simpa [payload] using hd.1) (empty ht)

theorem Span.read {x : Slot g} {tag : String} {es : List (Expr 64 g)}
    (h : Span p i j (Compiler.read pin opt l x tag es))
    (iv : Inv pin e st s) (ha : st.active = true) (hd : max es.length (fieldsDepth es) ≤ e.cap)
    (next : Boundary pin e (st.read x tag es) p j P) : Go p i s P := by
  obtain ⟨_, hc, pull⟩ := h.cut
  have cur : val s .r9 = num st.cursor := iv.1.2.2.2.1
  simp only [State.read, ha, ↓reduceIte] at next
  apply hc.request iv hd
  · intro word us ht f cell
    rw [ht] at next
    split at pull
    · obtain ⟨_, load, bump⟩ := pull.cut
      apply load.fetchTo (s := { s with status := f }) iv cell
      intro u hu
      apply bump.inc
      intro flags
      apply next.resume ha
      obtain ⟨d, t, c, pos, sp, dir, saved⟩ := hu.1
      refine ⟨⟨d, t, c, ?_, sp, dir, saved⟩, hu.2.1.consume ht, hu.2.2⟩
      change val u .r9 + 1 = num (st.cursor+1)
      change val u .r9 = num st.cursor at pos
      rw [pos]
      exact (BitVec.ofNat_add st.cursor 1).symm
    obtain ⟨_, h, hp⟩ := pull.cut
    obtain ⟨_, hf, hi⟩ := h.cut
    apply hf.fetch (s := {s with status := f}) cell
    apply hi.inc
    intro flags
    refine hp.assign (x := x) (e := e) (st := { st with cursor := st.cursor+1, tape := us })
      (v := .ofFin word) ?_ rfl ?_
    · obtain ⟨d, t, c, _, sp, dir, saved⟩ := iv.1
      refine ⟨⟨d, t, c,?_, sp, dir, saved⟩, iv.2.1.consume ht, iv.2.2⟩
      change val s .r9 + 1 = num (st.cursor+1)
      rw [cur]
      exact (BitVec.ofNat_add st.cursor 1).symm
    exact fun u hu _ => next.resume ha u hu
  · intro ht
    rw [ht] at next
    unfold stop
    rw [ht]
    exact next

end Kuno.Compiler

/-!
## Load forwarding and conditional moves

Register forwarding for indexed loads and conditional moves for scalar updates.
-/

namespace Kuno.Compiler
open Lang
open Kraken (WellFormedLayout)
set_option maxHeartbeats 600000
set_option maxRecDepth 1000

variable {g : Shape} {pin : Pins g} {e : Env g} {st last : State 64 g} {i j : Nat}
  {p : Program} [WellFormedLayout p] {P : MachineState → Prop}

theorem Span.multiplier {s : MachineData} {opt : Passes} {c : Expr 64 g} {code : Program}
    (h : Span p i j code) (hc : Compiler.multiplier pin opt c = some code)
    (iv : Inv pin e st s) (free : pin.bound = none)
    (next : ∀ t, Inv pin e st t → let z := (val s .rax).toNat * (c.eval st.store).toNat
      val t .rax = num z → val t .rdx = num (z / 2 ^ 64) → Go p j t P) : Go p i s P := by
  unfold Compiler.multiplier at hc
  split at hc
  · rename_i r hr
    obtain rfl := Option.some.inj hc
    apply h.mul
    intro f
    dsimp only
    rw [resident_value hr iv]
    exact next _ (iv.scratchDX free _) rfl rfl
  split at hc
  · split at hc <;> try contradiction
    obtain rfl := Option.some.inj hc
    obtain ⟨_, h, hm⟩ := h.cut
    obtain ⟨_, load, inc⟩ := h.cut
    apply load.slotRead iv
    apply inc.addImm
    intro _
    apply hm.mul
    intro _
    exact next _ (iv.scratchDX free _) rfl rfl
  obtain ⟨_, hr, rfl⟩ := Option.map_eq_some_iff.mp hc
  obtain ⟨_, load, hm⟩ := h.cut
  apply load.right hr iv
  apply hm.mul
  intro _
  exact next _ (iv.scratchDX free _) rfl rfl

private theorem overwritten (s : Store 64 g) (x y : Slot g) (a b c : W) :
    ((s.put x a).put y b).put x c = (s.put y b).put x c := by
  by_cases same : x.val = y.val
  · have := Fin.ext same
    subst y
    simp [Store.put]
  simp only [Store.put, Vector.set_comm a b same, Vector.set_set]

theorem Span.productChain {opt : Passes} {a b : Stmt 64 g} {normal : Program}
    (h : Span p i j ((Compiler.productChain pin opt a b).getD normal))
    (run : Exec (.seq a b) st last) (hd : budget (.seq a b) ≤ e.cap)
    (next : Boundary pin e last p j P)
    (fallback : Span p i j normal → Boundary pin e st p i P) : Boundary pin e st p i P := by
  cases eq : Compiler.productChain pin opt a b <;> rw [eq] at h
  · exact fallback h
  unfold Compiler.productChain at eq
  split at eq <;> try contradiction
  rename_i hi lo a b y z x c
  split at eq <;> try contradiction
  rename_i ok
  obtain ⟨_, free, hx, hz, clean⟩ := ok
  subst x z
  obtain ⟨_, hc, rfl⟩ := Option.map_eq_some_iff.mp eq
  cases run with
  | seq left right =>
    cases left
    cases right
    cases hs : st.active with
    | false => simpa [Boundary, State.perform, hs] using next
    | true =>
      have ha : (st.perform (.mulWide hi lo a b)).active = true := by
        rw [State.perform, ite_eq_left hs]; exact hs
      rw [State.perform, ite_eq_left ha, State.perform, ite_eq_left hs] at next
      have low : ∀ (s : Store 64 g) (v : W), (Expr.slot lo).eval (s.put lo v) = v := by
        simp [Expr.eval, Store.put]
      simp only [Op.eval, independent clean, low, overwritten] at next
      rw [Boundary, ite_eq_left hs]
      intro s iv
      obtain ⟨_, h, outLo⟩ := h.cut
      obtain ⟨_, h, outHi⟩ := h.cut
      obtain ⟨_, h, second⟩ := h.cut
      obtain ⟨_, first, saveHi⟩ := h.cut
      rw [budget, maxBound] at hd
      apply first.product iv hd.1
      intro u hu _
      dsimp only
      let z := (a.eval st.store).toNat * (b.eval st.store).toNat
      refine saveHi.assign (x := hi) (e := e) (st := st) (v := num (z / 2^64)) ?_ rfl ?_
      · exact hu.scratchDX free _
      intro v hv same
      apply second.multiplier hc hv free
      intro w hw
      dsimp only
      rw [same.1]
      intro ax dx
      apply outHi.assign hw dx
      intro t ht keep
      apply outLo.assign ht (keep.1.trans ax)
      exact fun _ he _ => next.resume hs _ he

theorem Span.common {opt : Passes} {a b : Stmt 64 g} {normal : Program}
    (h : Span p i j ((commonCode pin opt a b).getD normal))
    (run : Exec (.seq a b) st last) (hd : budget (.seq a b) ≤ e.cap)
    (next : Boundary pin e last p j P)
    (fallback : Span p i j normal → Boundary pin e st p i P) : Boundary pin e st p i P := by
  cases eq : commonCode pin opt a b <;> rw [eq] at h
  · exact fallback h
  unfold commonCode at eq
  split at eq <;> try contradiction
  rename_i x a y b
  split at eq <;> try contradiction
  rename_i ok
  obtain ⟨_, rfl, clean⟩ := ok
  cases eq
  cases run with
  | seq left right =>
    cases left
    cases right
    cases hs : st.active with
    | false => simpa [Boundary, State.perform, hs] using next
    | true =>
      have ha : (st.perform (.set x a)).active = true := by
        rw [State.perform, ite_eq_left hs]; exact hs
      rw [State.perform, ite_eq_left ha, State.perform, ite_eq_left hs] at next
      simp only [Op.eval, independent clean] at next
      rw [Boundary, ite_eq_left hs]
      intro s iv
      obtain ⟨_, h, second⟩ := h.cut
      obtain ⟨_, eval, first⟩ := h.cut
      rw [budget, maxBound] at hd
      apply evalExpr opt a st (Nat.zero_add _ ▸ hd.1) eval iv
      intro t ht _ ax _
      apply first.assign ht ax
      intro u hu same
      apply second.assign hu (same.1.trans ax)
      exact fun _ hv _ => next.resume hs _ hv

theorem Span.indexedLoad {mode : Analysis} {fact : Guard g} {ranges enabled propagate : Bool} {a b : Stmt 64 g} {opt : Passes} {l : String} {normal : Program}
    (h : Span p i j ((Compiler.indexedLoad pin opt (nextFacts mode ranges enabled propagate fact a) l a b).getD normal))
    (safe : st.active = true → ValidGuard fact st)
    (run : Exec (.seq a b) st last) (hd : budget (.seq a b) ≤ e.cap)
    (next : Boundary pin e last p j P)
    (fallback : Span p i j normal → Boundary pin e st p i P) : Boundary pin e st p i P := by
  cases eq : Compiler.indexedLoad pin opt (nextFacts mode ranges enabled propagate fact a) l a b with
  | none => rw [eq] at h; exact fallback h
  | some code =>
    rw [eq] at h
    change Span p i j code at h
    unfold Compiler.indexedLoad at eq
    split at eq <;> try contradiction
    rename_i x value y buf idx
    split at eq <;> try contradiction
    rename_i same
    have := beq_iff_eq.mp (Bool.and_eq_true_iff.mp same).2
    have free := Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp same).1).2
    subst idx
    cases eq
    cases run with
    | seq r q =>
      have bound := guardAfter (mode := mode) (ranges := ranges) (enabled := enabled) (propagate := propagate) safe r
      cases r
      cases q
      cases hs : st.active with
      | false => simpa [Boundary, State.perform, hs] using next
      | true =>
        have active : (st.perform (.set x value)).active = true := by
          rw [State.perform, ite_eq_left hs]
          exact hs
        have valid := bound active
        rw [State.perform, ite_eq_left hs] at valid
        rw [State.perform, ite_eq_left active, State.perform, ite_eq_left hs] at next
        rw [Boundary, ite_eq_left hs]
        intro m iv
        obtain ⟨_, h, read⟩ := h.cut
        obtain ⟨_, he, store⟩ := h.cut
        rw [budget, maxBound] at hd
        apply evalExpr opt value st (Nat.zero_add _ ▸ hd.1) he iv
        intro t ht _ hx _
        apply store.assign ht hx
        intro z hz regs
        refine read.loadAt (st := { st with store := st.store.put x (value.eval st.store) })
          valid free hz (by exact hs) ?_ next
        rw [regs.1, hx]
        simp [Store.put, Expr.eval]

private theorem putSame (s : Store 64 g) (x : Slot g) : s.put x s.slot[x.val] = s := by
  simp [Store.put]

private theorem Span.slowUpdates {a b x u y v : Slot g} {k : W}
    (free : pin.bound = none) (h : Span p i j (selectUpdates pin a b x u y v k))
    (next : Continue pin e { st with store := (
      if BitVec.ult st.store.slot[a.val] st.store.slot[b.val] then st.store.put x st.store.slot[u.val]
      else st.store.put y (st.store.slot[v.val] + k)) } p j P) : Continue pin e st p i P := by
  intro s iv
  obtain ⟨_, h, sy⟩ := h.cut
  obtain ⟨_, h, cy⟩ := h.cut
  obtain ⟨_, h, ly⟩ := h.cut
  obtain ⟨_, h, sx⟩ := h.cut
  obtain ⟨_, h, cx⟩ := h.cut
  obtain ⟨_, h, lu⟩ := h.cut
  obtain ⟨_, h, lx⟩ := h.cut
  obtain ⟨_, h, cmp⟩ := h.cut
  obtain ⟨_, h, lb⟩ := h.cut
  obtain ⟨_, h, la⟩ := h.cut
  obtain ⟨_, h, mov⟩ := h.cut
  obtain ⟨_, lv, add⟩ := h.cut
  apply lv.slotRead iv
  apply add.add (v := k) (.imm rfl)
  intro flags
  apply mov.mov
  have ivd := iv.scratchDX free (st.store.slot[v.val] + k)
  apply la.slotRead (st := st) (e := e) (by exact ivd)
  apply lb.slotRead (st := st) (e := e) (by exact ivd)
  apply cmp.cmp
  intro f _ cf
  change f.cf = BitVec.ult st.store.slot[a.val] st.store.slot[b.val] at cf
  apply lx.slotRead (st := st) (e := e) (by exact ivd)
  apply lu.slotRead (st := st) (e := e) (by exact ivd)
  apply cx.cmov
  let first := if f.cf then st.store.slot[u.val] else st.store.slot[x.val]
  refine sx.assign (st := st) (e := e) (v := first) (by exact ivd) rfl ?_
  intro t ht regs
  have ry : val t .rdx = st.store.slot[v.val] + k := regs.2.1
  have fs : t.status = f := regs.2.2
  apply ly.slotRead ht
  apply cy.cmov
  let updated := st.store.put x first
  let second := if !f.cf then st.store.slot[v.val] + k else updated.slot[y.val]
  refine sy.assign (st := { st with store := updated }) (e := e) (v := second) (by exact ht) ?_ ?_
  · change (if !t.status.cf then val t .rdx else updated.slot[y.val]) = second
    rw [fs, ry]
  intro z hz _
  apply next z
  change Inv pin e { st with store := updated.put y second } z at hz
  rw [← cf]
  cases hc : f.cf <;> simpa [second, updated, first, hc, putSame] using hz

private theorem keepAccumulator {x : Slot g} {r : Reg64} (ok : counterReg pin x = some r)
    (s : MachineData) (v : W) : val (set s r v) .rax = val s .rax := by
  unfold counterReg at ok
  split at ok
  · split at ok <;> cases ok <;> rfl
  split at ok
  · split at ok <;> cases ok <;> rfl
  obtain ⟨home, _, rfl⟩ := Option.map_eq_some_iff.mp ok
  cases home <;> rfl

private theorem Span.updates {opt : Passes} {a b x u y v : Slot g} {k : W}
    (free : pin.bound = none)
    (h : Span p i j ((directUpdates pin opt a b x u y v k).getD (selectUpdates pin a b x u y v k)))
    (next : Continue pin e { st with store := (
      if BitVec.ult st.store.slot[a.val] st.store.slot[b.val] then st.store.put x st.store.slot[u.val]
      else st.store.put y (st.store.slot[v.val] + k)) } p j P) : Continue pin e st p i P := by
  cases eq : directUpdates pin opt a b x u y v k <;> rw [eq] at h
  · exact h.slowUpdates free next
  unfold directUpdates at eq
  split at eq <;> try contradiction
  split at eq <;> try contradiction
  rename_i ra rb rx ru ry ea eb ex eu ey
  cases eq
  simp only [Option.getD_some] at h
  intro s iv
  obtain ⟨_, h, cy⟩ := h.cut
  obtain ⟨_, h, cx⟩ := h.cut
  obtain ⟨_, h, cmp⟩ := h.cut
  obtain ⟨_, lv, add⟩ := h.cut
  apply lv.slotRead iv
  apply add.add (v := k) (.imm rfl)
  intro flags
  apply cmp.cmp
  intro f _ cf
  let t := { set s .rax (st.store.slot[v.val] + k) with status := f }
  have ht : Inv pin e st t := iv
  change f.cf = (val t ra).ult (val t rb) at cf
  rw [resident_value ea ht, resident_value eb ht] at cf
  change Go p _ t P
  apply cx.cmov
  let first := if f.cf then st.store.slot[u.val] else st.store.slot[x.val]
  obtain ⟨ax, wx⟩ := ht.counter ex
  have value : (if CondCode.c.interp t.status then val t ru else val t rx) = first := by
    rw [ax, resident_value eu ht]
    rfl
  rw [value]
  apply cy.cmov
  obtain ⟨ay, wy⟩ := (wx first).counter ey
  rw [keepAccumulator ex, ay]
  let updated := st.store.put x first
  let second := if !f.cf then st.store.slot[v.val] + k else updated.slot[y.val]
  have both := wy second
  change Inv pin e { st with store := updated.put y second } _ at both
  change Go p j (set (set t rx first) ry second) P
  apply next
  change f.cf = BitVec.ult st.store.slot[a.val] st.store.slot[b.val] at cf
  rw [← cf]
  cases hc : f.cf <;> simp only [hc, first, updated, second, Bool.false_eq_true,
    Bool.not_false, Bool.not_true, ↓reduceIte, putSame] at both ⊢ <;> exact both

/-- Selection leaves the generic lowering available for every other branch.
The argument applies even when source and destination slots alias. -/
theorem Span.select {opt : Passes} {enabled : Bool} {q : Test 64 g} {a b : Stmt 64 g} {normal : Program}
    (h : Span p i j ((selectCode opt enabled pin q a b).getD normal))
    (run : Exec (.branch q a b) st last) (next : Boundary pin e last p j P)
    (fallback : Span p i j normal → Boundary pin e st p i P) : Boundary pin e st p i P := by
  cases eq : selectCode opt enabled pin q a b with
  | none => rw [eq] at h; exact fallback h
  | some code =>
    rw [eq] at h
    change Span p i j code at h
    unfold selectCode at eq
    split at eq <;> try contradiction
    split at eq <;> try contradiction
    rename_i enabled
    have free := Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp enabled).1).2
    cases eq
    cases run with
    | yes hp r =>
      cases r
      obtain ⟨active, lt⟩ := Bool.and_eq_true_iff.mp hp
      rw [Boundary, ite_eq_left active]
      apply h.updates free
      simp only [Test.eval, Expr.eval] at lt
      rw [ite_eq_left lt]
      simp only [State.perform, active, ↓reduceIte] at next
      exact next.resume active
    | no hp r =>
      cases r
      cases active : st.active with
      | false => simpa [Boundary, State.perform, active] using next
      | true =>
        rw [Boundary, ite_eq_left active]
        apply h.updates free
        simp only [Test.holds, active, Bool.true_and, Test.eval, Expr.eval] at hp
        rw [hp]
        simp only [State.perform, active, ↓reduceIte] at next
        exact next.resume active

end Kuno.Compiler

/-! ## Fused draws and retries -/

namespace Kuno.Compiler
open Lang
open Kraken (WellFormedLayout)
set_option maxHeartbeats 600000
set_option maxRecDepth 1000

variable {g : Shape} {pin : Pins g} {opt : Passes} {e : Env g} {st last : State 64 g}
  {i j k : Nat} {p : Program} [WellFormedLayout p] {P : MachineState → Prop}
  {l : String} {d : Attempt g} {code : Program}

private theorem recognized {a : Stmt 64 g} (h : attempt? a = some d) : a = d.body := by
  unfold attempt? at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i eq
  obtain ⟨rfl, rfl⟩ := eq
  obtain rfl := Option.some.inj h
  rfl

private def Ready (pin : Pins g) (e : Env g) (d : Attempt g) (st : State 64 g)
    (p : Program) [WellFormedLayout p] (i : Nat) (P : MachineState → Prop) :=
  if st.active then ∀ s, Inv pin e st s → val s .rax = st.store.slot[d.lo.val] → Go p i s P
  else Return e st P pin.scratch

private theorem Span.attempt (h : Span p i j code) (eq : d.emit pin opt l = some code)
    (run : Exec d.body st last) (hd : budget d.body ≤ e.cap)
    (next : Ready pin e d last p j P) : Boundary pin e st p i P := by
  unfold Attempt.emit at eq
  split at eq <;> try contradiction
  rename_i ok
  obtain ⟨_, free, clean⟩ := ok
  obtain ⟨_, mul, rfl⟩ := Option.map_eq_some_iff.mp eq
  cases run with
  | seq read multiply =>
    cases read
    cases multiply
    cases hs : st.active with
    | false => simpa [Boundary, Ready, State.perform, State.read, hs] using next
    | true =>
      rw [Boundary, ite_eq_left hs]
      intro s iv
      obtain ⟨_, check, pull⟩ := h.cut
      rw [Attempt.body, budget, maxBound] at hd
      apply check.request iv hd.1
      · intro word us ht f cell
        obtain ⟨_, pull, writeLo⟩ := pull.cut
        obtain ⟨_, pull, writeHi⟩ := pull.cut
        obtain ⟨_, pull, product⟩ := pull.cut
        obtain ⟨_, load, inc⟩ := pull.cut
        apply load.fetch (s := {s with status := f}) cell
        apply inc.inc
        intro flags
        refine product.multiplier mul (st := {st with cursor := st.cursor+1, tape := us})
          (e := e) ?_ free ?_
        · obtain ⟨a, t, c, cur, sp, dir, saved⟩ := iv.1
          refine ⟨⟨a, t, c, ?_, sp, dir, saved⟩, iv.2.1.consume ht, iv.2.2⟩
          change val s .r9 + 1 = num (st.cursor+1)
          change val s .r9 = num st.cursor at cur
          rw [cur]
          exact (BitVec.ofNat_add st.cursor 1).symm
        intro u hu
        dsimp only
        intro ax dx
        apply writeHi.assign hu dx
        intro v hv same
        apply writeLo.assign hv (same.1.trans ax)
        intro t inv regs
        have live : (st.read d.x d.tag d.payloads).active = true := by
          simp only [State.read, hs, ht, ↓reduceIte]; exact hs
        have slot : ∀ (s : Store 64 g) (v : W), (Expr.slot d.x).eval (s.put d.x v) = v := by
          simp [Expr.eval, Store.put]
        have overwrite : ∀ (s : Store 64 g) (v w : W), (s.put d.x v).put d.x w = s.put d.x w := by
          simp [Store.put]
        rw [State.perform, ite_eq_left live] at next
        simp only [State.read, hs, ht, ↓reduceIte, State.fill, Op.eval, slot, independent clean,
          overwrite, Ready] at next
        split at next
        case isFalse dead => exact False.elim (dead hs)
        apply next t inv
        rw [regs.1, same.1, ax]
        simp [Store.put, num]
        rfl
      · intro ht
        simp only [State.read, hs, ht, ↓reduceIte] at next
        unfold stop
        rw [ht]
        exact next

theorem Span.drawCode {a b : Stmt 64 g} {normal : Program}
    (h : Span p i j ((Compiler.drawCode pin opt l a b).getD normal))
    (run : Exec (.seq a b) st last) (hd : budget (.seq a b) ≤ e.cap)
    (next : Boundary pin e last p j P)
    (fallback : Span p i j normal → Boundary pin e st p i P) : Boundary pin e st p i P := by
  cases eq : Compiler.drawCode pin opt l a b <;> rw [eq] at h
  · exact fallback h
  obtain ⟨d, ok, emit⟩ := Option.bind_eq_some_iff.mp eq
  rw [recognized ok] at hd run
  apply Span.attempt h emit run hd
  unfold Ready Boundary at *
  split <;> rename_i live
  · rw [ite_eq_left live] at next
    exact fun t inv _ => next t inv
  · rwa [ite_eq_right live] at next

private theorem retryTail {threshold : Expr 64 g} {src : Operand .W64} {start body : Nat}
    (head : Span p start body (mark (l ++ "retry")))
    (pull : Span p body i code)
    (cmp : Span p i k (one (.cmp (reg .rax) src)))
    (back : Span p k j (one (.jcc .c (l ++ "retry"))))
    (emit : d.emit pin opt l = some code)
    (source : directSource pin {opt with direct := true, foldInputs := true} threshold = some src)
    (hd : budget d.body ≤ e.cap)
    (run : Exec (.loop (.lt (.slot d.lo) threshold) d.body) st last)
    (next : Boundary pin e last p j P) : Ready pin e d st p i P := by
  generalize eq : Stmt.loop (.lt (.slot d.lo) threshold) d.body = c at run
  induction run <;> cases eq
  · rename_i s hp
    cases hs : s.active with
    | false => simpa [Ready, Boundary, hs] using next
    | true =>
      rw [Ready, ite_eq_left hs]
      intro m iv lo
      apply cmp.compare (direct_value source iv)
      intro f _ cf
      apply back.jcc head.target
      simp only [Test.holds, hs, Bool.true_and, Test.eval, Expr.eval] at hp
      simp only [CondCode.interp, cf, lo, hp, Bool.false_eq_true, ↓reduceIte]
      exact next.resume hs _ iv
  · rename_i hp step _ _ ih
    obtain ⟨live, rejected⟩ := Bool.and_eq_true_iff.mp hp
    have again := pull.attempt emit step hd (ih next rfl)
    rw [Ready, ite_eq_left live]
    intro m iv lo
    apply cmp.compare (direct_value source iv)
    intro f _ cf
    apply back.jcc head.target
    simp only [Test.eval, Expr.eval] at rejected
    simp only [CondCode.interp, cf, lo, rejected, ↓reduceIte]
    exact head.label (again.resume live _ iv)

theorem Span.retryCode {a b : Stmt 64 g} {normal : Program}
    (h : Span p i j ((Compiler.retryCode pin opt l a b).getD normal))
    (run : Exec (.seq a b) st last) (hd : budget (.seq a b) ≤ e.cap)
    (next : Boundary pin e last p j P)
    (fallback : Span p i j normal → Boundary pin e st p i P) : Boundary pin e st p i P := by
  cases eq : Compiler.retryCode pin opt l a b <;> rw [eq] at h
  · exact fallback h
  unfold Compiler.retryCode at eq
  split at eq <;> try contradiction
  simp only [bind, Option.bind_eq_some_iff] at eq
  obtain ⟨d, ok, eq⟩ := eq
  split at eq <;> try contradiction
  rename_i matchBody
  obtain ⟨same, rfl⟩ := matchBody
  obtain ⟨_, source, eq⟩ := Option.bind_eq_some_iff.mp eq
  obtain ⟨_, emit, done⟩ := Option.bind_eq_some_iff.mp eq
  cases done
  rw [recognized ok, recognized same] at run hd
  rw [budget, maxBound] at hd
  cases run with
  | seq first retries =>
    obtain ⟨_, h, back⟩ := h.cut
    obtain ⟨_, h, cmp⟩ := h.cut
    obtain ⟨_, head, pull⟩ := h.cut
    have tail := retryTail head pull cmp back emit source hd.1 retries next
    exact (pull.attempt emit first hd.1 tail).move fun _ _ => head.label

end Kuno.Compiler
