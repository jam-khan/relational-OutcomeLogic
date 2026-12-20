import Kuno.Compiler.Destination

/-! Simulation of deterministic operations and finite-tape requests. -/

namespace Kuno.Compiler

open Lang
open Kraken (WellFormedLayout)
set_option maxHeartbeats 300000
set_option maxRecDepth 800

variable {g : Shape} {pin : Pins g} {opt : Passes} {e : Env g}
  {st : State 64 g} {s : MachineData} {i j k : Nat}
  {p : Program} [WellFormedLayout p] {P : MachineState → Prop} {l : String}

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
