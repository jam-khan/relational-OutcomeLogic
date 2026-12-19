import Kuno.Compiler.Control

/-! Simulation of deterministic operations and finite-tape requests. -/

namespace Kuno.Compiler

open Lang
open Kraken (WellFormedLayout)
set_option maxHeartbeats 300000
set_option maxRecDepth 800

variable {g : Shape} {e : Env g} {st : State 64 g} {s : MachineData} {i j k : Nat}
  {p : Program} [WellFormedLayout p] {P : MachineState → Prop} {l : String}

theorem Boundary.resume (next : Boundary e st p j P) (ha : st.active = true) :
    Continue e st p j P := by simpa [Boundary, ha] using next

theorem Span.assign {x : Slot g} {r : Reg64} {v : W}
    (h : Span p i j (Compiler.put x.val r)) (iv : Inv e st s) (hv : val s r = v)
    (next : ∀ t, Inv e { st with store := st.store.put x v } t →
      t.regs = s.regs → Go p j t P) : Go p i s P := by
  apply h.frameStore iv (iv.2.slot x)
  rw [hv]
  apply next
  · exact ⟨iv.1, iv.2.put x v⟩
  · rfl

theorem Span.op {a : Op 64 g} (h : Span p i j (Compiler.op l a))
    (iv : Inv e st s) (ha : st.active = true) (hd : opDepth a ≤ e.cap)
    (next : Boundary e { st with store := a.eval st.store } p j P) : Go p i s P := by
  cases a with
  | skip =>
    rw [h.empty]
    exact next.resume ha s iv
  | set x a =>
    obtain ⟨_, he, hp⟩ := h.cut
    apply evalExpr a st (Nat.zero_add _ ▸ hd) he iv
    intro t ht _ hx
    apply hp.assign (x := x) ht hx
    exact fun u hu _ => next.resume ha u hu
  | mulWide hi lo a b =>
    obtain ⟨_, h, hl⟩ := h.cut
    obtain ⟨_, h, hh⟩ := h.cut
    obtain ⟨_, hp, hm⟩ := h.cut
    apply hp.pair iv hd
    intro t ht hx hy
    apply hm.mul
    intro f
    dsimp only
    rw [hx, hy]
    refine hh.assign (x := hi) (st := st) (e := e) ?_ rfl ?_
    · exact ht
    intro u hu eq
    apply hl.assign (x := lo) hu (v := num ((a.eval st.store).toNat * (b.eval st.store).toNat))
    · unfold val
      rw [eq]
      rfl
    · exact fun z hz _ => next.resume ha z hz
  | divRem q r a b =>
    obtain ⟨_, h, hr⟩ := h.cut
    obtain ⟨_, h, hq⟩ := h.cut
    obtain ⟨_, h, hdv⟩ := h.cut
    obtain ⟨_, h, hz⟩ := h.cut
    obtain ⟨_, hp, hc⟩ := h.cut
    apply hp.pair iv hd
    intro t ht hx hy
    apply hc.checkNZ (k := j) ht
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
      · exact ht
      intro u hu eq
      refine hr.assign (x := r) hu (v := a.eval st.store % b.eval st.store) ?_ ?_
      · unfold val
        rw [eq]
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
    apply evalExpr a st (Nat.zero_add _ ▸ hd) he iv
    intro t ht _ hx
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
    obtain ⟨_, h, hp⟩ := h.cut
    obtain ⟨_, h, hf⟩ := h.cut
    obtain ⟨_, he, hc⟩ := h.cut
    apply evalExpr idx st (Nat.zero_add _ ▸ hd) he iv
    intro t ht _ hx
    apply hc.bounds (k := j) ht
    · intro bound f
      rw [hx] at bound
      have someVal := Array.getElem?_eq_getElem bound
      simp only [Op.eval, someVal] at next
      have readCell := ht.2.data a _ _ someVal
      simp only [Env.addr, BitVec.ofNat_toNat, BitVec.setWidth_eq] at readCell
      rw [← congrArg (index (e.base a)) hx] at readCell
      refine hf.fetch (x := st.store.mem[a.val][(idx.eval st.store).toNat]) ?_ ?_
      · exact readCell
      refine hp.assign (x := x) (e := e) (st := st) ?_ rfl ?_
      · exact ht
      exact fun u hu _ => next.resume ha u hu
    · intro bound
      rw [hx] at bound
      simp only [Op.eval, Array.getElem?_eq_none (Nat.le_of_not_gt bound)] at next
      exact next
  | store a idx b =>
    cases perm : g.buffers.get a with
    | ro =>
      simp only [Compiler.op, Op.eval, perm, beq_self_eq_true, ↓reduceIte] at h next
      exact h.fault iv next
    | rw =>
      have ne : (Access.rw == .ro) = false := rfl
      simp only [Compiler.op, Op.eval, perm, ne, Bool.false_eq_true, ↓reduceIte] at h next
      obtain ⟨_, h, hw⟩ := h.cut
      obtain ⟨_, hp, hc⟩ := h.cut
      apply hp.pair iv hd
      intro t ht hx hy
      apply hc.bounds (k := j) ht
      · intro bound f
        rw [hx] at bound
        rw [ite_eq_left bound] at next
        rw [ht.2.size] at bound
        obtain ⟨v, hv⟩ := ht.2.space (.elt a (idx.eval st.store).toNat) bound
        have upd := ht.2.save perm bound (b.eval st.store)
        simp only [Env.addr, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hv upd
        rw [← hx] at hv
        rw [← congrArg (index (e.base a)) hx] at upd
        rw [← congrArg (write t.dmem (index (e.base a) (val t .rax))) hy] at upd
        refine hw.save (x := v) ?_ ?_
        · exact hv
        apply next.resume ha
        exact ⟨ht.1, upd⟩
      · intro bound
        rw [hx] at bound
        rw [ite_eq_right bound] at next
        exact next
  | ret k es =>
    obtain ⟨_, hf, hr⟩ := h.cut
    rw [opDepth, maxBound] at hd
    apply hf.fields iv hd.2 (by simpa using hd.1)
    intro t ht out _
    exact hr.leave (ht.control (.done k (es.map (Expr.eval st.store)))) rfl out next

theorem Image.cursor_lt {m : DataMem} (h : Image e st m) : st.cursor < 2 ^ 64 := by
  have hc := h.count
  have hl : e.count < 2 ^ 64 := (val e.entry .rdx).isLt
  omega

theorem Span.read {x : Slot g} {tag : String} {es : List (Expr 64 g)}
    (h : Span p i j (Compiler.read l x tag es))
    (iv : Inv e st s) (ha : st.active = true) (hd : max es.length (fieldsDepth es) ≤ e.cap)
    (next : Boundary e (st.read x tag es) p j P) : Go p i s P := by
  obtain ⟨_, h, hp⟩ := h.cut
  obtain ⟨_, h, hi⟩ := h.cut
  obtain ⟨_, hc, hf⟩ := h.cut
  have cmp : (val s .r9).ult (val s .r8) = decide (st.cursor < e.count) := by
    rw [iv.1.2.2.2.1, iv.1.2.2.1, BitVec.ult_eq_decide, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt iv.2.cursor_lt]
    rfl
  have total := iv.2.count
  simp only [State.read, ha, ↓reduceIte] at next
  apply hc.checkLT
  · rw [cmp]
    intro lt f
    have := of_decide_eq_true lt
    cases ht : st.tape with
    | nil => simp [ht] at total; omega
    | cons word us =>
      rw [ht] at next
      have fetch := iv.2.tape 0 word (by rw [ht]; rfl)
      refine hf.fetch (x := .ofFin word) ?_ ?_
      · change Has s.dmem (index (val s .rsi) (val s .r9)) _
        rw [iv.1.2.1, iv.1.2.2.2.1]
        exact fetch
      apply hi.inc
      intro flags
      refine hp.assign (x := x) (e := e) (st := { st with cursor := st.cursor+1, tape := us })
        (v := .ofFin word) ?_ rfl ?_
      · obtain ⟨d, t, c, cur, sp, dir, saved⟩ := iv.1
        refine ⟨⟨d, t, c,?_, sp, dir, saved⟩, iv.2.consume ht⟩
        change val s .r9 + 1 = num (st.cursor+1)
        rw [cur]
        exact (BitVec.ofNat_add st.cursor 1).symm
      exact fun u hu _ => next.resume ha u hu
  · rw [cmp]
    intro nlt u v hbad f
    have := of_decide_eq_false nlt
    cases ht : st.tape with
    | cons word us => simp [ht] at total; omega
    | nil =>
      rw [ht] at next
      obtain ⟨_, hfields, hr⟩ := hbad.cut
      rw [maxBound] at hd
      refine hfields.fields (e := e) (st := st) ?_ hd.2 (by simpa using hd.1) ?_
      · exact iv
      intro t ht' outs _
      have req : Boundary e (stop st (.need tag (es.map (Expr.eval st.store)))) p j P := by
        unfold stop
        rw [ht]
        exact next
      exact hr.leave (ht'.control (.need tag (es.map (Expr.eval st.store)))) rfl outs req

end Kuno.Compiler
