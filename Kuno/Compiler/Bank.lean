import Kuno.Compiler.Expr

/-! A scalar in a callee-saved register lends its frame word to the caller's
original register value. The bank is disjoint from the primary pins and any
descriptor loan. Its size and contents may change at region boundaries. -/

namespace Kuno.Compiler
open Lang
open Kraken (WellFormedLayout)
set_option maxHeartbeats 450000
set_option maxRecDepth 900

variable {g : Shape} {pin : Pins g} {e : Env g} {st : State 64 g} {s : MachineData}
  {i j : Nat} {p : Program} [WellFormedLayout p] {P : MachineState → Prop}
  {b : Bank g} {x : Slot g} {r : Home} {v : W}

theorem Compatible.split (h : Compatible pin ((x,r) :: b)) :
    Compatible pin b ∧ x ∉ b.map Prod.fst ∧ r ∉ b.map Prod.snd ∧ ¬ pin.pending x := by
  obtain ⟨a, c, f⟩ := h
  obtain ⟨nx, a⟩ := List.nodup_cons.mp a
  obtain ⟨nr, c⟩ := List.nodup_cons.mp c
  obtain ⟨first, second⟩ := f x List.mem_cons_self
  exact ⟨⟨a, c, fun y hy => f y (List.mem_cons_of_mem _ hy)⟩, nx, nr,
    fun eq => eq.2.elim first second⟩

theorem Compatible.apart (hx : ¬ pin.pending x) :
    ∀ l, pin.loan = some l → l.x ≠ x ∧ l.y ≠ x := by
  intro l hl
  obtain ⟨_, _, a, b⟩ := Pins.loan_ok hl
  exact ⟨fun eq => hx (eq ▸ a), fun eq => hx (eq ▸ b)⟩

private theorem view_set (s : MachineData) (r : Home) (v : W) (u : Home) :
    view (set s r.reg v) u = if r = u then v else view s u := by
  cases r <;> cases u <;> rfl

theorem Held.miss (h : Held b e st s) (fresh : x ∉ b.map Prod.fst) (v : W) :
    Held b e {st with store := st.store.put x v} s := by
  refine ⟨?_, h.2⟩
  intro y r hy
  have ne : x.val ≠ y.val := fun eq => fresh ((Fin.ext eq : x = y).symm ▸
    (show y ∈ b.map Prod.fst from List.mem_map_of_mem hy))
  simpa [Store.put, Vector.getElem_set_ne x.isLt y.isLt ne] using h.1 y r hy

private theorem uniqueMap {α β : Type} {f : α → β} {l : List α} {x y : α}
    (nd : (l.map f).Nodup) (hx : x ∈ l) (hy : y ∈ l) (eq : f x = f y) : x = y := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact False.elim (fresh (eq.symm ▸ List.mem_map_of_mem hy'))
    · exact False.elim (fresh (eq ▸ List.mem_map_of_mem hx'))
    · exact ih tail hx' hy'

theorem Held.hit (h : Held b e st s) (ok : Compatible pin b) (hr : (x,r) ∈ b) (v : W) :
    Held b e {st with store := st.store.put x v} (set s r.reg v) := by
  constructor
  · intro y u hy
    rw [view_set]
    have same : x = y ↔ r = u := by
      have first := uniqueMap (f := Prod.fst) ok.1 hr hy
      have second := uniqueMap (f := Prod.snd) ok.2.1 hr hy
      exact ⟨fun he => congrArg Prod.snd (first he), fun he => congrArg Prod.fst (second he)⟩
    by_cases eq : x = y
    · subst y
      simp [same.mp rfl, Store.put]
    have ne : x.val ≠ y.val := fun hv => eq (Fin.ext hv)
    simpa [show r ≠ u from fun he => eq (same.mpr he), Store.put, Vector.getElem_set_ne x.isLt y.isLt ne] using h.1 y u hy
  · intro u absent
    have ne : r ≠ u := fun eq => absent (eq ▸ (show r ∈ b.map Prod.snd from List.mem_map_of_mem hr))
    rw [view_set, ite_eq_right ne, h.2 u absent]

private theorem Held.push (h : Held b e st s) (fresh : r ∉ b.map Prod.snd) :
    Held ((x,r) :: b) e st (set s r.reg st.store.slot[x.val]) := by
  constructor
  · intro y u hmem
    rw [view_set]
    rcases List.mem_cons.mp hmem with he | hy
    · cases he
      simp
    have ne : r ≠ u := fun eq => fresh (eq.symm ▸ (show u ∈ b.map Prod.snd from List.mem_map_of_mem hy))
    rw [ite_eq_right ne, h.1 y u hy]
  · intro u hu
    simp only [List.map_cons, List.mem_cons, not_or] at hu
    rw [view_set, ite_eq_right (Ne.symm hu.1), h.2 u hu.2]

private theorem Held.pop (h : Held ((x,r) :: b) e st s) (fresh : r ∉ b.map Prod.snd) :
    Held b e st (set s r.reg (val e.entry r.reg)) := by
  constructor
  · intro y u hy
    have ne : r ≠ u := fun eq => fresh (eq.symm ▸ (show u ∈ b.map Prod.snd from List.mem_map_of_mem hy))
    rw [view_set, ite_eq_right ne, h.1 y u (List.mem_cons_of_mem _ hy)]
  · intro u hu
    rw [view_set]
    split
    · subst u; exact (view_eq ..).symm
    · rename_i ne
      exact h.2 u (by simp [Ne.symm ne, hu])

/-- The state before acquiring or after releasing all extra registers. -/
def Base (pin : Pins g) (e : Env g) (st : State 64 g) (s : MachineData) :=
  Regs e st.cursor s pin.loan ∧ Image e st s.dmem pin.pending pin.loan ∧ Cached pin e st s

theorem Held.unmask (h : Held [] e st s) : masked e s = s := by
  have eq (r : Home) := congrArg UInt64.ofBitVec (h.2 r (by simp))
  have a : s.regs.r14 = e.entry.regs.r14 := eq .h14
  have b : s.regs.r15 = e.entry.regs.r15 := eq .h15
  have c : s.regs.rbx = e.entry.regs.rbx := eq .bx
  have d : s.regs.rbp = e.entry.regs.rbp := eq .bp
  simp [masked, ← a, ← b, ← c, ← d]

private theorem emptyBank : Active pin [] e st s ↔ Base pin e st s := by
  have same : deferred pin [] = pin.pending := by funext x; simp [deferred]
  unfold Active
  rw [same]
  constructor
  · rintro ⟨rs, m, c, h⟩
    rw [h.unmask] at rs
    exact ⟨rs, m, c⟩
  · rintro ⟨rs, m, c⟩
    have keep : Held [] e st s := by
      obtain ⟨_, _, _, _, _, _, bx, bp, _, _, a, b⟩ := rs
      cases eq : pin.loan <;> rw [eq] at bx bp a b <;>
        simp only [Env.expected, set, Reg64s.set64] at bx bp a b
      all_goals simp [Held, view, bx, bp, a, b]
    rw [keep.unmask]
    exact ⟨rs, m, c, keep⟩

private theorem Span.trade (h : Span p i j (Compiler.trade x r))
    (base : val s .rdi = val e.entry .rdi) (old : Has s.dmem (e.addr (.slot x)) v)
    (next : Go p j (set {set s .rax v with
      dmem := write s.dmem (e.addr (.slot x)) (val s r.reg)} r.reg v) P) : Go p i s P := by
  obtain ⟨_, h, mov⟩ := h.cut
  obtain ⟨_, read, store⟩ := h.cut
  have hm : Has s.dmem (offset (val s .rdi) x.val) v := by rw [base]; exact old
  apply read.get hm
  apply store.put (s := set s .rax v) hm
  apply mov.mov
  unfold Env.addr at next
  rw [← base] at next
  cases r <;> exact next

theorem Span.acquire (h : Span p i j (Compiler.acquire b)) (ok : Compatible pin b)
    (base : Base pin e st s) (next : ∀ t, Active pin b e st t → Go p j t P) :
    Go p i s P := by
  induction b generalizing j with
  | nil => rw [h.empty]; exact next _ (emptyBank.mpr base)
  | cons pair b ih =>
    obtain ⟨x, r⟩ := pair
    obtain ⟨tail, nx, nr, clean⟩ := ok.split
    obtain ⟨_, h, trade⟩ := h.cut
    apply ih h tail
    intro t iv
    obtain ⟨rs, m, c, held⟩ := iv
    apply trade.trade (s := t) rs.1 (m.slot x (by simp [deferred, clean, nx]))
    have stashed := m.put x (val t r.reg) (Compatible.apart clean) nx
    have changed := stashed.relax (rest := deferred pin ((x,r)::b))
      (by simp [deferred]; grind)
    have back := changed.defer (i := x) (by simp [deferred]) st.store.slot[x.val]
    simp only [Store.put, Vector.set_set, Vector.set_getElem_self] at back
    have mem : Image e st (write t.dmem (e.addr (.slot x)) (val t r.reg))
        (deferred pin ((x,r)::b)) pin.loan ((x,r)::b) := by
      refine { back with kept := ?_ }
      intro y u hy
      rcases List.mem_cons.mp hy with eq | hy
      · cases eq
        rw [← view_eq, ← view_eq, held.2 r nr]
        exact written ..
      exact back.kept y u hy
    have loaded := held.push (x := x) nr
    apply next
    cases r <;> exact ⟨rs, mem, c, loaded⟩

private theorem popImage {m : DataMem} (h : Image e st m (deferred pin ((x,r)::b)) pin.loan ((x,r)::b))
    (nx : x ∉ b.map Prod.fst) (clean : ¬ pin.pending x) :
    Image e st (write m (e.addr (.slot x)) st.store.slot[x.val]) (deferred pin b) pin.loan b := by
  have tail : Image e st m (deferred pin ((x,r)::b)) pin.loan b :=
    { h with kept := fun i u hi => h.kept i u (List.mem_cons_of_mem _ hi) }
  have upd := tail.put x st.store.slot[x.val] (Compatible.apart clean) nx
  simp only [Store.put, Vector.set_getElem_self] at upd
  refine { upd with slot := ?_ }
  intro y hy
  by_cases eq : y = x
  · subst y; exact written ..
  exact upd.slot y (by simpa only [deferred, List.map_cons, List.mem_cons, eq, false_or] using hy)

/-- Flush on a region boundary. Each restored scalar is disjoint from the
remaining borrowed words, the descriptor loan, and all result fields. -/
theorem Span.release (h : Span p i j (Compiler.release false b)) (ok : Compatible pin b)
    (iv : Active pin b e st s)
    (next : ∀ t, Base pin e st t → Stable e 0 s.dmem t.dmem → Go p j t P) :
    Go p i s P := by
  induction b generalizing i s with
  | nil => rw [h.empty]; exact next _ (emptyBank.mp iv) (.refl ..)
  | cons pair b ih =>
    obtain ⟨x, r⟩ := pair
    obtain ⟨tail, nx, nr, clean⟩ := ok.split
    obtain ⟨_, trade, rest⟩ := h.cut
    obtain ⟨rs, m, c, held⟩ := iv
    apply trade.trade (s := s) rs.1 (m.kept x r List.mem_cons_self)
    rw [← view_eq s r, held.1 x r List.mem_cons_self]
    apply ih rest tail
    · have hmem := popImage m nx clean
      have hregs := held.pop nr
      cases r <;> exact ⟨rs, hmem, c, hregs⟩
    intro t ht keep
    refine next t ht ⟨?_, by simp⟩
    intro k hk v hv
    exact keep.out k hk v (m.valid.other (c := .out k) (d := .slot x) trivial hk (by simp) hv)

/-- On a scratch exit only the original register values must be reloaded.
There are no intervening stores and all backup cells remain readable. -/
theorem Span.discard (h : Span p i j (Compiler.release true b)) (ok : Compatible pin b)
    (rs : Regs e st.cursor (masked e s) pin.loan) (c : Cached pin e st s) (held : Held b e st s)
    (kept : ∀ x r, (x,r) ∈ b → Has s.dmem (e.addr (.slot x)) (val e.entry r.reg))
    (next : ∀ t, Regs e st.cursor t pin.loan → Cached pin e st t → t.dmem = s.dmem → Go p j t P) :
    Go p i s P := by
  induction b generalizing i s with
  | nil =>
    rw [h.empty]
    rw [held.unmask] at rs
    exact next s rs c rfl
  | cons pair b ih =>
    obtain ⟨x, r⟩ := pair
    obtain ⟨tail, _, nr, _⟩ := ok.split
    obtain ⟨_, load, rest⟩ := h.cut
    apply load.get (x := val e.entry r.reg)
    · rw [show val s .rdi = val e.entry .rdi from rs.1]
      exact kept x r List.mem_cons_self
    exact ih rest tail (by cases r <;> exact rs) (by cases r <;> exact c) (held.pop nr)
      (fun i u hi => kept i u (List.mem_cons_of_mem _ hi)) next

end Kuno.Compiler
