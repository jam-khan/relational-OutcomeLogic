import Kuno.Compiler.Operations

/-! Register forwarding for indexed loads and conditional moves for scalar updates. -/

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
