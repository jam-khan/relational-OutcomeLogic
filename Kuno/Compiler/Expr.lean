import Kuno.Compiler.Memory

/-! Composition of instruction rules for expressions, spilled operands and exit fields. -/

namespace Kuno.Compiler

open Lang
open Kraken (WellFormedLayout)
set_option maxHeartbeats 120000
set_option maxRecDepth 650

variable {g : Shape} {pin : Pins g} {opt : Passes} {e : Env g}
  {st : State 64 g} {s : MachineData} {i j d : Nat}
  {p : Program} [WellFormedLayout p] {P : MachineState → Prop} {x y : W}

theorem maxBound {a b k : Nat} : max a b ≤ k ↔ a ≤ k ∧ b ≤ k := by omega

theorem Span.frameLoad {n : Nat} {r : Reg64} (h : Span p i j (Compiler.get r n)) (iv : Inv pin e st s)
    (old : Has s.dmem (offset (val e.entry .rdi) n) x)
    (next : Go p j (set s r x) P) : Go p i s P :=
  h.get (by rw [iv.1.1]; exact old) next

theorem Span.frameStore {n : Nat} {r : Reg64} (h : Span p i j (Compiler.put n r)) (iv : Inv pin e st s)
    (old : Has s.dmem (offset (val e.entry .rdi) n) x)
    (next : Go p j { s with dmem := write s.dmem (offset (val e.entry .rdi) n) (val s r) } P) :
    Go p i s P :=
  h.put (by rw [iv.1.1]; exact old) (by rw [iv.1.1]; exact next)

/-- Evaluation can clobber only spills starting at `d`. -/
structure Stable (e : Env g) (d : Nat) (m m' : DataMem) : Prop where
  out : ∀ i, i < e.cap → ∀ v, Has m (e.addr (.out i)) v → Has m' (e.addr (.out i)) v
  tmp : ∀ i, i < d → ∀ v, Has m (e.addr (.tmp i)) v → Has m' (e.addr (.tmp i)) v

theorem Stable.refl (e : Env g) (d : Nat) (m : DataMem) : Stable e d m m :=
  ⟨fun _ _ _ => id, fun _ _ _ => id⟩

theorem Stable.spill {m t u : DataMem} (h : Stable e d m t)
    (hd : d < e.cap) (valid : Valid e)
    (h' : Stable e (d+1) (write t (e.addr (.tmp d)) x) u) : Stable e d m u := by
  constructor
  · intro i hi v hv
    exact h'.out i hi v (valid.other (d := .tmp d) hd hi (by simp) (h.out i hi v hv))
  · intro i hi v hv
    exact h'.tmp i (by omega) v (valid.other (d := .tmp d) hd (Nat.lt_trans hi hd)
      (by simp [Nat.ne_of_lt hi]) (h.tmp i hi v hv))

def Eval (pin : Pins g) (e : Env g) (st : State 64 g)
    (d : Nat) (code : Program) (x : W) : Prop :=
  ∀ {p : Program} [WellFormedLayout p] {i j : Nat} {s : MachineData} {P : MachineState → Prop},
    Span p i j code → Inv pin e st s →
    (∀ t, Inv pin e st t → Stable e d s.dmem t.dmem → val t .rax = x → Go p j t P) → Go p i s P

theorem evalPair {l r : Program} (hd : d < e.cap) (hl : Eval pin e st (d+1) l x)
    (hr : Eval pin e st d r y) (h : Span p i j (pairCode g d l r)) (iv : Inv pin e st s)
    (next : ∀ t, Inv pin e st t → Stable e d s.dmem t.dmem → val t .rax = x →
      val t .rcx = y → Go p j t P) : Go p i s P := by
  obtain ⟨_, h, hc⟩ := h.cut
  obtain ⟨_, h, ha⟩ := h.cut
  obtain ⟨_, hb, hspill⟩ := h.cut
  apply hr hb iv
  intro t ht keep hy
  obtain ⟨_, hv⟩ := ht.2.1.space (.tmp d) hd
  apply hspill.frameStore ht hv
  rw [hy]
  have hw := ht.2.1.aux (x := y) (d := .tmp d) hd (.inl ⟨d, rfl⟩)
  refine hl ha ?_ ?_
  · exact ⟨ht.1, hw, ht.2.2⟩
  intro u hu keep' hx
  have load := keep'.tmp d (Nat.lt_succ_self _) y (written ..)
  apply hc.frameLoad hu load
  exact next _ hu (keep.spill hd ht.2.1.valid keep') hx rfl

theorem Span.slotRead {r : Reg64} {x : Slot g}
    (h : Span p i j (Compiler.slotRead pin r x)) (iv : Inv pin e st s)
    (next : Go p j (set s r st.store.slot[x.val]) P) : Go p i s P := by
  unfold Compiler.slotRead at h
  split at h
  · rename_i eq
    apply h.mov
    rwa [iv.2.2.1.1 x eq]
  split at h
  · rename_i eq
    apply h.mov
    rwa [iv.2.2.2.1 x eq]
  · rename_i h₁ h₂
    exact h.frameLoad iv (iv.2.1.slot x (fun p => p.2.elim h₁ h₂)) next

theorem Inv.length {a : Buffer g} (iv : Inv pin e st s) (h : pin.hasLength a = true) :
    val s pin.lenReg = num (e.size a) := by
  obtain ⟨alt, buf⟩ := Bool.and_eq_true_iff.mp h
  have hb : pin.buffer = some a := beq_iff_eq.mp buf
  unfold Pins.lenReg
  cases eq : pin.loan with
  | none =>
    have free : pin.first = none := by simpa [eq] using alt
    exact iv.2.2.1.2 free a hb
  | some l =>
    obtain ⟨_, _, _, _, _, _, _, _, _, saved, _, _⟩ := iv.1
    rw [eq] at saved
    have same := Option.some.inj ((Pins.loan_ok eq).1.symm.trans hb)
    subst a
    exact congrArg UInt64.toBitVec saved

theorem Inv.pointer {a : Buffer g} (iv : Inv pin e st s) (h : pin.hasPointer a = true) :
    val s pin.ptrReg = e.base a := by
  obtain ⟨alt, buf⟩ := Bool.and_eq_true_iff.mp h
  have hb : pin.buffer = some a := beq_iff_eq.mp buf
  unfold Pins.ptrReg
  cases eq : pin.loan with
  | none =>
    have free : pin.second = none := by simpa [eq] using alt
    exact iv.2.2.2.2 free a hb
  | some l =>
    obtain ⟨_, _, _, _, _, _, _, _, saved, _, _, _⟩ := iv.1
    rw [eq] at saved
    have same := Option.some.inj ((Pins.loan_ok eq).1.symm.trans hb)
    subst a
    exact congrArg UInt64.toBitVec saved

theorem Span.lengthRead {r : Reg64} {a : Buffer g}
    (h : Span p i j (Compiler.lengthRead pin r a)) (iv : Inv pin e st s)
    (next : Go p j (set s r (num (e.size a))) P) : Go p i s P := by
  unfold Compiler.lengthRead at h
  split at h
  · rename_i eq
    apply h.mov
    rwa [iv.length eq]
  exact h.frameLoad iv (iv.2.1.len a) next

theorem Span.right {b : Expr 64 g} {load : Program}
    (h : Span p i j load) (eq : Compiler.right pin b = some load) (iv : Inv pin e st s)
    (next : Go p j (set s .rcx (b.eval st.store)) P) : Go p i s P := by
  cases b <;> simp only [Compiler.right, Option.some.injEq, reduceCtorEq] at eq
  · subst load
    exact h.immRight next
  · subst load
    exact h.slotRead iv next
  · subst load
    rw [Expr.eval, iv.2.1.size] at next
    exact h.lengthRead iv next

theorem evalOperands {l r : Program} {b : Expr 64 g} (hd : d < e.cap)
    (hl : Eval pin e st (d+1) l x) (hr : Eval pin e st d r (b.eval st.store))
    (h : Span p i j (operands pin opt d b l r)) (iv : Inv pin e st s)
    (next : ∀ t, Inv pin e st t → Stable e d s.dmem t.dmem → val t .rax = x →
      val t .rcx = b.eval st.store → Go p j t P) : Go p i s P := by
  unfold operands at h
  split at h
  · rename_i load eq
    split at eq
    · obtain ⟨_, ha, hb⟩ := h.cut
      apply hl ha iv
      intro t ht keep hx
      apply hb.right eq ht
      exact next _ ht ⟨keep.out, fun i hi => keep.tmp i (by omega)⟩ hx rfl
    · contradiction
  · exact evalPair hd hl hr h iv next

theorem resident_value {b : Expr 64 g} {r : Reg64} (h : resident pin opt b = some r)
    (iv : Inv pin e st s) : val s r = b.eval st.store := by
  cases b <;> simp only [resident, reduceCtorEq] at h
  · split at h <;> try contradiction
    split at h
    · rename_i eq
      obtain rfl := Option.some.inj h
      exact iv.2.2.1.1 _ eq
    split at h
    · rename_i eq
      obtain rfl := Option.some.inj h
      exact iv.2.2.2.1 _ eq
    contradiction
  · split at h <;> try contradiction
    rename_i hr
    obtain rfl := Option.some.inj h
    rw [Expr.eval, iv.2.1.size]
    exact iv.length (Bool.and_eq_true_iff.mp hr).2

theorem evalBinary {l r : Program} {b : Expr 64 g} {alu : Operand .W64 → Operation .W64}
    (hd : d < e.cap) (hl : Eval pin e st (d+1) l x) (hr : Eval pin e st d r (b.eval st.store))
    (h : Span p i j (binary pin opt d b l r alu)) (iv : Inv pin e st s)
    (next : ∀ k t src, Span p k j (one (alu src)) → Inv pin e st t →
      Stable e d s.dmem t.dmem → val t .rax = x → Source t src (b.eval st.store) →
      Go p k t P) : Go p i s P := by
  unfold binary at h
  split at h
  · rename_i v eq
    have same : b.eval st.store = v := by
      cases b <;> simp only [immediate, reduceCtorEq] at eq
      split at eq
      · exact Option.some.inj eq
      · contradiction
    obtain ⟨_, ha, hc⟩ := h.cut
    apply hl ha iv
    intro t ht keep hx
    exact next _ t _ hc ht ⟨keep.out, fun i hi => keep.tmp i (by omega)⟩ hx
      (.inr (congrArg lit same.symm))
  · split at h
    · rename_i r eq
      obtain ⟨_, ha, hc⟩ := h.cut
      apply hl ha iv
      intro t ht keep hx
      exact next _ t _ hc ht ⟨keep.out, fun i hi => keep.tmp i (by omega)⟩ hx
        (.inl ⟨r, rfl, resident_value eq ht⟩)
    · obtain ⟨_, hab, hc⟩ := h.cut
      apply evalOperands hd hl hr hab iv
      exact fun t ht keep hx hy => next _ t _ hc ht keep hx (.inl ⟨.rcx, rfl, hy⟩)

theorem evalExpr (opt : Passes) (a : Expr 64 g) (st : State 64 g) (hd : d + depth a ≤ e.cap) :
    Eval pin e st d (expr pin opt d a) (a.eval st.store) := by
  induction a generalizing d with
  | lit x =>
    intro p wf i j s P h iv next
    exact h.imm (next _ iv (.refl ..) rfl)
  | slot x =>
    intro p wf i j s P h iv next
    exact h.slotRead iv (next _ iv (.refl ..) rfl)
  | len a =>
    intro p wf i j s P h iv next
    apply h.lengthRead iv
    exact next _ iv (.refl ..) (by rw [Expr.eval, iv.2.1.size]; rfl)
  | shr a n ih =>
    intro p wf i j s P h iv next
    obtain ⟨_, ha, hs⟩ := h.cut
    apply ih hd ha iv
    intro t ht keep hx
    apply hs.shift
    intro f
    refine next _ ?_ ?_ ?_
    · exact ht
    · exact keep
    exact congrArg (fun z : W => z >>> n.val) hx
  | add a b ia ib | sub a b ia ib | mask a b ia ib =>
    simp only [depth] at hd
    intro p wf i j s P h iv next
    simp only [expr] at h
    try
      unfold addCode at h
      split at h
      · rename_i r hr
        split at hr <;> try contradiction
        obtain ⟨_, hb, hc⟩ := h.cut
        apply ib (d := d) (by omega) hb iv
        intro t ht keep hx
        have src : Source t (arg r) (a.eval st.store) := .inl ⟨r, rfl, resident_value hr ht⟩
        apply hc.add src
        intro f
        refine next _ (by exact ht) (by exact keep) ?_
        change val t .rax + a.eval st.store = _
        rw [hx, BitVec.add_comm, Expr.eval]
    apply evalBinary (b := b) (opt := opt) (by omega)
      (ia (d := d+1) (by omega)) (ib (d := d) (by omega)) h iv
    intro k t src hc ht keep hx hy
    first | apply hc.add hy | apply hc.sub hy | apply hc.mask hy
    intro f
    refine next _ ?_ ?_ ?_
    · exact ht
    · exact keep
    rw [Expr.eval, ← hx]
    rfl

theorem Span.pair {a b : Expr 64 g} (h : Span p i j (Compiler.pair pin opt a b))
    (iv : Inv pin e st s) (hd : pairDepth a b ≤ e.cap)
    (next : ∀ t, Inv pin e st t → val t .rax = a.eval st.store →
      val t .rcx = b.eval st.store → Go p j t P) : Go p i s P := by
  simp only [pairDepth, maxBound] at hd
  apply evalOperands (b := b) (opt := opt) (d := 0) (by omega)
    (evalExpr opt a st (by omega)) (evalExpr opt b st (by omega)) h iv
  exact fun t ht _ => next t ht

def Outputs (e : Env g) (m : DataMem) (n : Nat) (vs : List W) :=
  ∀ i v, vs[i]? = some v → Has m (e.addr (.out (n+i))) v

theorem Span.fields {es : List (Expr 64 g)} {n : Nat} (h : Span p i j (Compiler.fields pin opt n es))
    (iv : Inv pin e st s) (hd : fieldsDepth es ≤ e.cap) (hn : n + es.length ≤ e.cap)
    (next : ∀ t, Inv pin e st t → Outputs e t.dmem n (es.map (Expr.eval st.store)) →
      (∀ k, k < n → ∀ v, Has s.dmem (e.addr (.out k)) v → Has t.dmem (e.addr (.out k)) v) →
      Go p j t P) : Go p i s P := by
  induction es generalizing i n s with
  | nil =>
    rw [h.empty]
    exact next s iv (by simp [Outputs]) (fun _ _ _ => id)
  | cons a es ih =>
    simp only [fieldsDepth, maxBound] at hd
    simp only [List.length_cons] at hn
    have lt : n < e.cap := by omega
    obtain ⟨_, h, htail⟩ := h.cut
    obtain ⟨_, ha, hout⟩ := h.cut
    apply evalExpr opt a st (by simpa using hd.1) ha iv
    intro t ht keep hx
    obtain ⟨_, old⟩ := ht.2.1.space (.out n) lt
    apply hout.frameStore ht old
    rw [hx]
    refine ih htail ?_ hd.2 (by omega) ?_
    · exact ⟨ht.1, ht.2.1.aux (d := .out n) lt (.inr ⟨n, rfl⟩), ht.2.2⟩
    intro u hu outs preserve
    apply next u hu
    · intro k v hv
      cases k with
      | zero =>
        simp only [List.map_cons, List.getElem?_cons_zero, Option.some.injEq] at hv
        subst v
        exact preserve n (by omega) _ (written ..)
      | succ k =>
        rw [show n + (k+1) = n+1 + k by omega]
        exact outs k v hv
    · intro k hk v hv
      have bound := Nat.lt_trans hk lt
      exact preserve k (by omega) v (ht.2.1.valid.other (d := .out n) lt bound
        (by simp [Nat.ne_of_lt hk]) (keep.out k bound v hv))

end Kuno.Compiler
