import Kuno.Compiler.Bank

/-! A register allocation can hold scalar state or immutable buffer metadata.
Region changes restore the full frame. An exit may discard private scalars
after producing the result and restoring the caller's registers. -/

namespace Kuno.Compiler
open Lang
open Kraken (WellFormedLayout)

variable {g : Shape} {pin : Pins g} {e : Env g} {st : State 64 g} {s : MachineData}
  {i j : Nat} {p : Program} [WellFormedLayout p] {P : MachineState → Prop}
  {slot : Option (Slot g)} {buf : Option (Buffer g)} {value : Buffer g → W}

private theorem hit {x : Slot g} {v : W} (h : slot = some x) :
    Mirrors slot buf value { st with store := st.store.put x v } v := by
  refine ⟨?_, by simp [h]⟩
  intro y hy
  obtain rfl := Option.some.inj (h.symm.trans hy)
  simp [Store.put]

private theorem miss {x : Slot g} {u v : W}
    (h : slot ≠ some x) (old : Mirrors slot buf value st u) :
    Mirrors slot buf value { st with store := st.store.put x v } u := by
  refine ⟨?_, old.2⟩
  intro y hy
  have ne : x.val ≠ y.val := fun eq => h ((Fin.ext eq : x = y).symm ▸ hy)
  simpa [Store.put, Vector.getElem_set_ne x.isLt y.isLt ne] using old.1 y hy

private theorem Span.commit {x : Slot g} {r : Reg64}
    (h : Span p i j (Compiler.commit pin x r)) (iv : Inv pin e st s)
    (fresh : x ∉ pin.bank.map Prod.fst)
    (next : ∀ m, Image e {st with store := st.store.put x (val s r)} m (deferred pin pin.bank) pin.loan pin.bank →
      Go p j {s with dmem := m} P) : Go p i s P := by
  unfold Compiler.commit at h
  split at h
  · rename_i defer
    rw [h.empty]
    exact next _ (iv.2.1.defer (i := x) (.inl (by simpa [Pins.pending] using defer)) _)
  · rename_i miss
    obtain ⟨_, old⟩ := iv.2.1.space (.slot x) trivial
    apply h.frameStore iv old
    have clean : ¬ pin.pending x := by simpa [Pins.pending] using miss
    exact next _ (iv.2.1.put x _ (Compatible.apart clean) fresh)

theorem Span.assign {x : Slot g} {r : Reg64} {v : W}
    (h : Span p i j (Compiler.assign pin x r)) (iv : Inv pin e st s) (hv : val s r = v)
    (next : ∀ t, Inv pin e { st with store := st.store.put x v } t →
      (val t .rax = val s .rax ∧ val t .rdx = val s .rdx ∧ t.status = s.status) → Go p j t P) :
    Go p i s P := by
  subst v
  unfold Compiler.assign at h
  split at h
  · rename_i home eq
    have mem := bank_hit eq
    have used : x ∈ pin.bank.map Prod.fst := List.mem_map_of_mem mem
    obtain ⟨a,b⟩ := pin.compatible.2.2 x used
    have img := iv.2.1.defer (i := x) (.inr used) (val s r)
    have held := iv.2.2.2.hit pin.compatible mem (val s r)
    apply h.mov
    apply next
    · cases home <;> exact ⟨iv.1, img, ⟨miss a iv.2.2.1.1, miss b iv.2.2.1.2.1, iv.2.2.1.2.2⟩, held⟩
    · cases home <;> exact ⟨rfl, rfl, rfl⟩
  rename_i eq
  have fresh : x ∉ pin.bank.map Prod.fst := by rw [bank_mem, eq]; simp
  have held := iv.2.2.2.miss fresh (val s r)
  obtain ⟨_, h, b⟩ := h.cut
  obtain ⟨_, store, a⟩ := h.cut
  apply store.commit iv fresh
  intro m mem
  split at a
  · rename_i ha
    apply a.mov
    split at b
    · rename_i hb
      apply b.mov
      refine next _ ⟨iv.1, mem, ⟨hit ha, ?_, iv.2.2.1.2.2⟩, held⟩ ⟨rfl, rfl, rfl⟩
      cases r <;> exact hit hb
    · rename_i hb
      rw [b.empty]
      exact next _ ⟨iv.1, mem, ⟨hit ha, miss hb iv.2.2.1.2.1, iv.2.2.1.2.2⟩, held⟩ ⟨rfl, rfl, rfl⟩
  · rename_i ha
    rw [a.empty]
    split at b
    · rename_i hb
      apply b.mov
      exact next _ ⟨iv.1, mem, ⟨miss ha iv.2.2.1.1, hit hb, iv.2.2.1.2.2⟩, held⟩ ⟨rfl, rfl, rfl⟩
    · rename_i hb
      rw [b.empty]
      exact next _ ⟨iv.1, mem, ⟨miss ha iv.2.2.1.1, miss hb iv.2.2.1.2.1, iv.2.2.1.2.2⟩, held⟩ ⟨rfl, rfl, rfl⟩

/-- A direct induction update has no memory effects and leaves no stale
register mirror. A repeated raw pin falls back to the ordinary assignment. -/
theorem Inv.counter {x : Slot g} {r : Reg64} (iv : Inv pin e st s)
    (ok : counterReg pin x = some r) :
    val s r = st.store.slot[x.val] ∧
    ∀ v, Inv pin e { st with store := st.store.put x v } (set s r v) := by
  have fresh (h : pin.first = some x ∨ pin.second = some x) : x ∉ pin.bank.map Prod.fst := by
    intro used
    obtain ⟨a,b⟩ := pin.compatible.2.2 x used
    exact h.elim a b
  unfold counterReg at ok
  split at ok
  · rename_i h
    split at ok <;> try contradiction
    rename_i active
    obtain ⟨wb, ne⟩ := Bool.and_eq_true_iff.mp active
    cases ok
    refine ⟨iv.2.2.1.1.1 x h, fun v => ?_⟩
    exact ⟨iv.1, iv.2.1.defer (i := x) (.inl ⟨wb, .inl h⟩) v,
      ⟨hit h, miss (bne_iff_ne.mp ne) iv.2.2.1.2.1, iv.2.2.1.2.2⟩, iv.2.2.2.miss (fresh (.inl h)) v⟩
  rename_i a
  split at ok
  · rename_i h
    split at ok <;> try contradiction
    rename_i wb
    cases ok
    refine ⟨iv.2.2.1.2.1.1 x h, fun v => ?_⟩
    exact ⟨iv.1, iv.2.1.defer (i := x) (.inl ⟨wb, .inr h⟩) v,
      ⟨miss a iv.2.2.1.1, hit h, iv.2.2.1.2.2⟩, iv.2.2.2.miss (fresh (.inr h)) v⟩
  rename_i b
  obtain ⟨home, eq, rfl⟩ := Option.map_eq_some_iff.mp ok
  refine ⟨iv.extra eq, fun v => ?_⟩
  have mem := bank_hit eq
  have img := iv.2.1.defer (i := x) (.inr (List.mem_map_of_mem mem)) v
  have held := iv.2.2.2.hit pin.compatible mem v
  cases home <;> exact ⟨iv.1, img, ⟨miss a iv.2.2.1.1, miss b iv.2.2.1.2.1, iv.2.2.1.2.2⟩, held⟩

private theorem Span.flushOne {r : Reg64} {rest : Slot g → Prop}
    (h : Span p i j (Compiler.flushOne r slot)) (rs : Regs e st.cursor s)
    (mem : Image e st s.dmem (fun x => slot = some x ∨ rest x))
    (current : Mirrors slot buf value st (val s r))
    (next : ∀ m, Image e st m rest → Stable e 0 s.dmem m → Go p j {s with dmem := m} P) :
    Go p i s P := by
  cases slot with
  | none =>
    rw [h.empty]
    exact next _ (mem.relax (by simp)) (.refl ..)
  | some x =>
    obtain ⟨_, old⟩ := mem.space (.slot x) trivial
    apply h.put
    · rw [rs.1]
      exact old
    rw [rs.1, current.1 x rfl]
    refine next _ (mem.flush x) ⟨?_, by simp⟩
    intro k hk v hv
    exact mem.valid.other (c := .out k) (d := .slot x) trivial hk (by simp) hv

private theorem Span.restore {loan : Option (Loan g)} {pending : Slot g → Prop} {bank : Bank g}
    (h : Span p i j (Compiler.restore loan))
    (rs : Regs e st.cursor s loan) (mem : Image e st s.dmem pending loan bank)
    (cache : Cached pin e st s)
    (next : ∀ t, Regs e st.cursor t → Cached pin e st t → t.dmem = s.dmem → Go p j t P) :
    Go p i s P := by
  cases loan with
  | none => rw [h.empty]; exact next _ rs cache rfl
  | some l =>
    obtain ⟨_, a, b⟩ := h.cut
    obtain ⟨hx, hy⟩ := mem.backup l rfl
    obtain ⟨d, t, c, cur, sp, dir, bx, bp, _, _, r14, r15⟩ := rs
    apply a.get (x := val e.entry .r12)
    · rw [d]; exact hx
    apply b.get (x := val e.entry .r13)
    · change Has s.dmem (offset (val s .rdi) _) _
      rw [d]; exact hy
    exact next _ ⟨d, t, c, cur, sp, dir, bx, bp, rfl, rfl, r14, r15⟩ cache rfl

/-- Flush pinned values without disturbing already materialized return fields. -/
private theorem Span.flushBase (h : Span p i j (Compiler.flushBase pin)) (iv : Base pin e st s)
    (next : ∀ t, Regs e st.cursor t → Image e st t.dmem → Stable e 0 s.dmem t.dmem →
      Go p j t P) : Go p i s P := by
  obtain ⟨_, restore, h⟩ := h.cut
  apply restore.restore iv.1 iv.2.1 iv.2.2
  intro t rs cache eq
  have mem : Image e st t.dmem pin.pending := eq.symm ▸ iv.2.1.release
  rw [← eq] at next
  split at h
  · obtain ⟨_, a, b⟩ := h.cut
    apply a.flushOne (rest := fun x => pin.second = some x ∨ False) rs
      (mem.relax (fun _ hx => hx.2.imp_right Or.inl)) cache.1
    intro m hm keep
    apply b.flushOne (s := {t with dmem := m}) (rest := fun _ => False) rs hm cache.2.1
    intro u hu keep'
    exact next _ rs hu ⟨fun n hn v hv => keep'.out n hn v (keep.out n hn v hv), by simp⟩
  · rename_i off
    rw [h.empty]
    exact next t rs (mem.relax (fun _ hx => off hx.1)) (.refl ..)

/-- Load both scalars before repurposing their frame cells. Their original
locations stay disjoint from all other live cells by `Valid.separate`. -/
private theorem Span.borrow {loan : Option (Loan g)}
    (h : Span p i j (Compiler.borrow loan)) (eq : pin.loan = loan)
    (rs : Regs e st.cursor s) (mem : Image e st s.dmem) (cache : Cached pin e st s)
    (next : ∀ t, Base pin e st t → Go p j t P) : Go p i s P := by
  unfold Base at next
  rw [eq] at next
  have base : Image e st s.dmem pin.pending := mem.relax (by simp)
  cases loan with
  | none => rw [h.empty]; exact next _ ⟨rs, base, cache⟩
  | some l =>
    obtain ⟨_, ne, px, py⟩ := Pins.loan_ok eq
    obtain ⟨_, h, len⟩ := h.cut
    obtain ⟨_, h, ptr⟩ := h.cut
    obtain ⟨_, a, b⟩ := h.cut
    obtain ⟨d, t, c, cur, sp, dir, bx, bp, r12, r13, r14, r15⟩ := rs
    have old12 : val s .r12 = val e.entry .r12 := congrArg UInt64.toBitVec r12
    have old13 : val s .r13 = val e.entry .r13 := congrArg UInt64.toBitVec r13
    have first := base.stash px (val s .r12)
    have second := first.stash py (val s .r13)
    apply a.put (x := st.store.slot[l.x.val])
    · rw [d]; exact mem.slot _ (by simp)
    rw [d]
    let u := {s with dmem := write s.dmem (e.addr (.slot l.x)) (val s .r12)}
    have d' : val u .rdi = val e.entry .rdi := d
    obtain ⟨_, old⟩ := first.space (.slot l.y) trivial
    apply b.put (s := u)
    · rw [d']; exact old
    rw [d']
    apply ptr.get (x := e.base l.buf)
    · change Has _ (offset (val s .rdi) _) _
      rw [d]; exact second.ptr l.buf
    apply len.get (x := l.value e)
    · change Has _ (offset (val s .rdi) _) _
      rw [d]
      cases he : l.peer with
      | none => simp only [Loan.pos, Loan.value, he]; exact second.len l.buf
      | some a => simp only [Loan.pos, Loan.value, he]; exact second.ptr a
    refine next _ ⟨⟨d, t, c, cur, sp, dir, bx, bp, rfl, rfl, r14, r15⟩, ?_, cache⟩
    refine { second with backup := ?_ }
    rintro z hz
    obtain rfl := Option.some.inj hz
    rw [← old12, ← old13]
    exact ⟨mem.valid.other (d := .slot l.y) (c := .slot l.x) trivial trivial
      (by simp [ne]) (written ..), written ..⟩

private theorem Span.preloadOne {r : Reg64} {pos : Buffer g → Nat}
    (h : Span p i j (Compiler.preloadOne r buf pos slot))
    (rs : Regs e st.cursor s) (mem : Image e st s.dmem)
    (cell : ∀ a, Has s.dmem (offset (val e.entry .rdi) (pos a)) (value a))
    (next : ∀ v, Mirrors slot buf value st v → Go p j (set s r v) P)
    (empty : slot = none → buf = none → Go p j s P) : Go p i s P := by
  cases slot with
  | some x =>
    apply h.get (x := st.store.slot[x.val])
    · rw [rs.1]
      exact mem.slot x (by simp)
    exact next _ (by simp [Mirrors])
  | none =>
    cases buf with
    | none => rw [h.empty]; exact empty rfl rfl
    | some a =>
      apply h.get (x := value a)
      · rw [rs.1]
        exact cell a
      exact next _ (by simp [Mirrors])

private theorem Span.preloadBase (free : pin.bound = none) (h : Span p i j (Compiler.preloadBase pin))
    (rs : Regs e st.cursor s) (mem : Image e st s.dmem)
    (next : ∀ t, Base pin e st t → Go p j t P) : Go p i s P := by
  obtain ⟨_, h, loan⟩ := h.cut
  obtain ⟨k, a, b⟩ := h.cut
  have second {u : MachineData} (rs' : Regs e st.cursor u) (mem' : Image e st u.dmem)
      (first : Mirrors pin.first pin.buffer (fun a => num (e.size a)) st (val u .r11)) :
      Go p k u P := by
    refine b.preloadOne rs' mem' mem'.ptr ?_ ?_
    · intro v cur
      exact loan.borrow (s := set u .r10 v) rfl rs' mem' ⟨first, cur, by simp [free, HoldsLimit]⟩ next
    · intro hs hb
      exact loan.borrow rfl rs' mem' ⟨first, by simp [Mirrors, hs, hb], by simp [free, HoldsLimit]⟩ next
  refine a.preloadOne rs mem (fun k => mem.len k) ?_ ?_
  · intro v cur
    exact second (u := set s .r11 v) rs mem cur
  · intro hs hb
    exact second rs mem (by simp [Mirrors, hs, hb])

theorem Span.reload (h : Span p i j (Compiler.reload pin)) (iv : Inv pin.loose e st s)
    (next : ∀ t, Inv pin e st t → Go p j t P) : Go p i s P := by
  unfold Compiler.reload at h
  split at h
  · rename_i eq
    rw [h.empty]
    exact next s ⟨iv.1, iv.2.1, ⟨iv.2.2.1.1, iv.2.2.1.2.1,
      by simp [eq, HoldsLimit]⟩, iv.2.2.2⟩
  · rename_i a eq
    apply h.frameLoad iv (iv.2.1.len a)
    exact next _ ⟨iv.1, iv.2.1, ⟨iv.2.2.1.1, iv.2.2.1.2.1,
      by rw [eq]; rfl⟩, iv.2.2.2⟩

theorem Span.preload (h : Span p i j (Compiler.preload pin))
    (rs : Regs e st.cursor s) (mem : Image e st s.dmem)
    (next : ∀ t, Inv pin e st t → Go p j t P) : Go p i s P := by
  obtain ⟨_, h, bound⟩ := h.cut
  obtain ⟨_, a, b⟩ := h.cut
  exact a.preloadBase rfl rs mem (fun _ base =>
    b.acquire pin.loose.compatible base (fun _ iv => bound.reload iv next))

theorem Span.flush (h : Span p i j (Compiler.flush pin)) (iv : Inv pin e st s)
    (next : ∀ t, Regs e st.cursor t → Image e st t.dmem → Stable e 0 s.dmem t.dmem →
      Go p j t P) : Go p i s P := by
  obtain ⟨_, a, b⟩ := h.cut
  apply a.release pin.compatible iv
  intro u base keep
  apply b.flushBase base
  intro t rs mem keep'
  exact next _ rs mem ⟨fun n hn v hv => keep'.out n hn v (keep.out n hn v hv), by simp⟩

def privateCells (scratch : Bool) : Slot g → Prop :=
  if scratch then fun _ => True else fun _ => False

theorem Span.finish (h : Span p i j (Compiler.finish pin)) (iv : Inv pin e st s)
    (next : ∀ t, Regs e st.cursor t → Image e st t.dmem (privateCells pin.scratch) →
      Stable e 0 s.dmem t.dmem → Go p j t P) : Go p i s P := by
  unfold Compiler.finish at h
  split at h
  · rename_i mode
    obtain ⟨_, drop, restore⟩ := h.cut
    apply drop.discard pin.compatible iv.1 iv.2.2.1 iv.2.2.2 iv.2.1.kept
    intro u rs c eq
    have mem := iv.2.1
    rw [← eq] at mem
    apply restore.restore rs mem c
    intro t rs _ same
    have freed := mem.relax (rest := privateCells pin.scratch) (by simp [privateCells, mode])
    refine next t rs ?_ ?_
    · rw [same]
      exact { freed with backup := by simp, kept := by simp }
    · rw [same, eq]; exact .refl ..
  · rename_i mode
    simp [privateCells, mode] at next
    exact h.flush iv next

end Kuno.Compiler
