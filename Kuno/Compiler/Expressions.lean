import Kuno.Compiler.Machine

/-! # Expression correctness -/

/-! ## Operands, loads and spills -/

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
  h.get (by rw [show val s .rdi = val e.entry .rdi from iv.1.1]; exact old) next

theorem Span.frameStore {n : Nat} {r : Reg64} (h : Span p i j (Compiler.put n r)) (iv : Inv pin e st s)
    (old : Has s.dmem (offset (val e.entry .rdi) n) x)
    (next : Go p j { s with dmem := write s.dmem (offset (val e.entry .rdi) n) (val s r) } P) :
    Go p i s P :=
  h.put (by rw [show val s .rdi = val e.entry .rdi from iv.1.1]; exact old) (by rw [show val s .rdi = val e.entry .rdi from iv.1.1]; exact next)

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

theorem freeLeft {l r : Program} (h : freeRCX (l ++ r) = true) : freeRCX l = true :=
  (Bool.and_eq_true_iff.mp (by simpa only [freeRCX, List.all_append] using h :
    (freeRCX l && freeRCX r) = true)).1

theorem freeRight {l r : Program} (h : freeRCX (l ++ r) = true) : freeRCX r = true :=
  (Bool.and_eq_true_iff.mp (by simpa only [freeRCX, List.all_append] using h :
    (freeRCX l && freeRCX r) = true)).2

/-- Every expression returns its value in RAX. The optional RCX guarantee
lets the enclosing expression reuse that register without another spill. -/
def Eval (pin : Pins g) (e : Env g) (st : State 64 g)
    (d : Nat) (code : Program) (x : W) : Prop :=
  ∀ {p : Program} [WellFormedLayout p] {i j : Nat} {s : MachineData} {P : MachineState → Prop},
    Span p i j code → Inv pin e st s →
    (∀ t, Inv pin e st t → Stable e d s.dmem t.dmem → val t .rax = x →
      (freeRCX code = true → val t .rcx = val s .rcx) → Go p j t P) → Go p i s P

theorem evalPair {l r : Program} (hd : d < e.cap) (hl : Eval pin e st (d+1) l x)
    (hr : Eval pin e st d r y) (h : Span p i j (pairCode g d l r)) (iv : Inv pin e st s)
    (next : ∀ t, Inv pin e st t → Stable e d s.dmem t.dmem → val t .rax = x →
      val t .rcx = y → Go p j t P) : Go p i s P := by
  obtain ⟨_, h, hc⟩ := h.cut
  obtain ⟨_, h, ha⟩ := h.cut
  obtain ⟨_, hb, hspill⟩ := h.cut
  apply hr hb iv
  intro t ht keep hy _
  obtain ⟨_, hv⟩ := ht.2.1.space (.tmp d) hd
  apply hspill.frameStore ht hv
  rw [hy]
  have hw := ht.2.1.aux (x := y) (d := .tmp d) hd (.inl ⟨d, rfl⟩)
  refine hl ha ?_ ?_
  · exact ⟨ht.1, hw, ht.2.2⟩
  intro u hu keep' hx _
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
    rwa [iv.2.2.1.1.1 x eq]
  split at h
  · rename_i eq
    apply h.mov
    rwa [iv.2.2.1.2.1.1 x eq]
  · rename_i h₁ h₂
    split at h
    · rename_i r eq
      apply h.mov
      rwa [iv.extra eq]
    · rename_i eq
      exact h.frameLoad iv (iv.2.1.slot x (by simp [deferred, Pins.pending, h₁, h₂, bank_mem, eq])) next

theorem Inv.length {a : Buffer g} (iv : Inv pin e st s) (h : pin.hasLength a = true) :
    val s pin.lenReg = num (e.size a) := by
  unfold Pins.hasLength at h
  unfold Pins.lenReg
  cases eq : pin.loan with
  | none =>
    simp [eq] at h
    exact iv.2.2.1.1.2 h.1 a h.2
  | some l =>
    simp [eq] at h
    obtain ⟨_, _, _, _, _, _, _, _, _, saved, _, _⟩ := iv.1
    rw [eq] at saved
    have same : val s .r13 = l.value e := congrArg UInt64.toBitVec saved
    simpa [Loan.value, h.1, h.2] using same

theorem Inv.pointer {a : Buffer g} (iv : Inv pin e st s) (h : pin.hasPointer a = true) :
    val s (pin.ptrReg a) = e.base a := by
  unfold Pins.hasPointer at h
  unfold Pins.ptrReg
  cases eq : pin.loan with
  | none =>
    simp [eq] at h
    exact iv.2.2.1.2.1.2 h.1 a h.2
  | some l =>
    simp [eq] at h
    obtain ⟨_, _, _, _, _, _, _, _, saved, other, _, _⟩ := iv.1
    rw [eq] at saved other
    dsimp only
    split
    · subst a; exact congrArg UInt64.toBitVec saved
    · rename_i ne
      have same : val s .r13 = l.value e := congrArg UInt64.toBitVec other
      simpa [Loan.value, h.resolve_left ne] using same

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
      intro t ht keep hx _
      apply hb.right eq ht
      exact next _ ht ⟨keep.out, fun i hi => keep.tmp i (by omega)⟩ hx rfl
    · contradiction
  · split at h
    · rename_i free
      obtain ⟨_, h, ha⟩ := h.cut
      obtain ⟨_, hb, save⟩ := h.cut
      apply hr hb iv
      intro t ht keep hy _
      apply save.mov
      apply hl (s := set t .rcx (val t .rax)) ha ht
      intro u hu keep' hx preserved
      refine next u hu ⟨?_, ?_⟩ hx ((preserved (Bool.and_eq_true_iff.mp free).2).trans hy)
      · exact fun i hi v hv => keep'.out i hi v (keep.out i hi v hv)
      · exact fun i hi v hv => keep'.tmp i (by omega) v (keep.tmp i hi v hv)
    · exact evalPair hd hl hr h iv next

private theorem operands_busy {l r : Program} {b : Expr 64 g}
    (h : freeRCX (operands pin opt d b l r) = true) : False := by
  unfold operands at h
  split at h
  · rename_i load eq
    have free := freeRight h
    split at eq <;> try contradiction
    cases b <;> simp only [right, Option.some.injEq, reduceCtorEq] at eq
    all_goals subst load
    · contradiction
    · unfold slotRead at free
      split at free
      · contradiction
      split at free
      · contradiction
      split at free <;> contradiction
    · unfold lengthRead at free
      split at free <;> contradiction
  · split at h
    · have := freeRight (freeLeft h)
      contradiction
    · have := freeRight h
      contradiction

theorem resident_value {b : Expr 64 g} {r : Reg64} (h : resident pin opt b = some r)
    (iv : Inv pin e st s) : val s r = b.eval st.store := by
  cases b <;> simp only [resident, reduceCtorEq] at h
  · split at h <;> try contradiction
    split at h
    · rename_i eq
      obtain rfl := Option.some.inj h
      exact iv.2.2.1.1.1 _ eq
    split at h
    · rename_i eq
      obtain rfl := Option.some.inj h
      exact iv.2.2.1.2.1.1 _ eq
    obtain ⟨_, head, rfl⟩ := Option.map_eq_some_iff.mp h
    exact iv.extra head
  · split at h
    · rename_i ok
      cases h
      have eq := beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).2
      have held := iv.2.2.1.2.2
      rw [eq] at held
      rw [Expr.eval, iv.2.1.size]
      exact held
    split at h <;> try contradiction
    rename_i hr
    obtain rfl := Option.some.inj h
    rw [Expr.eval, iv.2.1.size]
    exact iv.length (Bool.and_eq_true_iff.mp hr).2

theorem direct_value {b : Expr 64 g} {src : Operand .W64}
    (h : directSource pin opt b = some src) (iv : Inv pin e st s) :
    Source s src (b.eval st.store) := by
  unfold directSource at h
  split at h
  · rename_i v eq
    obtain rfl := Option.some.inj h
    cases b <;> simp only [immediate, reduceCtorEq] at eq
    split at eq <;> try contradiction
    obtain rfl := Option.some.inj eq
    exact .imm rfl
  split at h
  · rename_i r eq
    exact .reg r (Option.some.inj h).symm (resident_value eq iv)
  split at h <;> try contradiction
  obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp h
  apply Source.cell n rfl
  rw [show val s .rdi = val e.entry .rdi from iv.1.1]
  cases b <;> simp only [frameInput, reduceCtorEq, Option.some.injEq] at hn
  · split at hn <;> try contradiction
    rename_i miss
    obtain rfl := Option.some.inj hn
    apply iv.2.1.slot
    rintro (p | p)
    · exact miss (p.2.imp_right Or.inl)
    · exact miss (.inr (.inr (bank_mem.mp p)))
  · subst n
    rw [Expr.eval, iv.2.1.size]
    exact iv.2.1.len _

theorem evalBinary {l r : Program} {b : Expr 64 g} {alu : Operand .W64 → Operation .W64}
    (hd : d < e.cap) (hl : Eval pin e st (d+1) l x) (hr : Eval pin e st d r (b.eval st.store))
    (h : Span p i j (binary pin opt d b l r alu)) (iv : Inv pin e st s)
    (next : ∀ k t src, Span p k j (one (alu src)) → Inv pin e st t →
      Stable e d s.dmem t.dmem → val t .rax = x → Source t src (b.eval st.store) →
      (freeRCX (binary pin opt d b l r alu) = true → val t .rcx = val s .rcx) →
      Go p k t P) : Go p i s P := by
  unfold binary at h next
  split at h
  · rename_i src eq
    rw [eq] at next
    obtain ⟨_, ha, hc⟩ := h.cut
    apply hl ha iv
    intro t ht keep hx preserve
    exact next _ t src hc ht ⟨keep.out, fun i hi => keep.tmp i (by omega)⟩ hx
      (direct_value eq ht) (fun h => preserve (freeLeft h))
  · rename_i miss
    rw [miss] at next
    obtain ⟨_, hab, hc⟩ := h.cut
    apply evalOperands hd hl hr hab iv
    exact fun t ht keep hx hy => next _ t _ hc ht keep hx (.reg .rcx rfl hy)
      (fun h => False.elim (operands_busy (freeLeft h)))

/-!
## Expressions and result fields

Composition of instruction rules for expressions, spilled operands and exit fields.
-/

private theorem left_value {a b : Expr 64 g} {legacy : Bool} {src : Operand .W64}
    (h : leftSource pin opt legacy a b = some src) (iv : Inv pin e st s) :
    Source s src (a.eval st.store) := by
  unfold leftSource at h
  split at h
  · split at h <;> try contradiction
    exact direct_value h iv
  split at h <;> try contradiction
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
  exact .reg r rfl (resident_value hr iv)

private theorem evalCommutative {l r : Program} {a b : Expr 64 g}
    {legacy : Bool} {alu : Operand .W64 → Operation .W64}
    (hd : d < e.cap) (hl : Eval pin e st (d+1) l (a.eval st.store))
    (hr : Eval pin e st d r (b.eval st.store))
    (h : Span p i j (commutative pin opt d legacy a b l r alu)) (iv : Inv pin e st s)
    (next : ∀ k t src u v, Span p k j (one (alu src)) → Inv pin e st t →
      Stable e d s.dmem t.dmem → val t .rax = u → Source t src v →
      (freeRCX (commutative pin opt d legacy a b l r alu) = true → val t .rcx = val s .rcx) →
      ((u = a.eval st.store ∧ v = b.eval st.store) ∨ (u = b.eval st.store ∧ v = a.eval st.store)) →
      Go p k t P) : Go p i s P := by
  unfold commutative at h next
  split at h
  · rename_i src eq
    rw [eq] at next
    obtain ⟨_, hb, hc⟩ := h.cut
    apply hr hb iv
    intro t ht keep hx preserve
    exact next _ t src _ _ hc ht keep hx (left_value eq ht)
      (fun hf => preserve (freeLeft hf)) (.inr ⟨rfl, rfl⟩)
  rename_i miss
  rw [miss] at next
  simp only at next
  split at h
  · rename_i ok
    rw [ite_eq_left ok] at next
    obtain ⟨_, h, hc⟩ := h.cut
    obtain ⟨_, h, hb⟩ := h.cut
    obtain ⟨_, ha, save⟩ := h.cut
    apply hl ha iv
    intro t ht keep hx _
    apply save.mov
    apply hr (s := set t .rcx (val t .rax)) hb ht
    intro u hu keep' hy preserved
    have rcx := (preserved (Bool.and_eq_true_iff.mp ok).2).trans hx
    refine next _ u _ _ _ hc hu ?_ hy (.reg .rcx rfl rcx) ?_ (.inr ⟨rfl, rfl⟩)
    · exact ⟨fun i hi v hv => keep'.out i hi v (keep.out i hi v hv),
        fun i hi v hv => keep'.tmp i hi v (keep.tmp i (by omega) v hv)⟩
    · intro hf
      have := freeRight (freeLeft (freeLeft hf))
      contradiction
  · rename_i nope
    rw [ite_eq_right nope] at next
    apply evalBinary hd hl hr h iv
    exact fun k t src hc ht keep hx hy preserve =>
      next k t src _ _ hc ht keep hx hy preserve (.inl ⟨rfl, rfl⟩)

theorem evalExpr (opt : Passes) (a : Expr 64 g) (st : State 64 g) (hd : d + depth a ≤ e.cap) :
    Eval pin e st d (expr pin opt d a) (a.eval st.store) := by
  induction a generalizing d with
  | lit x =>
    intro p wf i j s P h iv next
    exact h.imm (next _ iv (.refl ..) rfl (fun _ => rfl))
  | slot x =>
    intro p wf i j s P h iv next
    exact h.slotRead iv (next _ iv (.refl ..) rfl (fun _ => rfl))
  | len a =>
    intro p wf i j s P h iv next
    apply h.lengthRead iv
    exact next _ iv (.refl ..) (by rw [Expr.eval, iv.2.1.size]; rfl) (fun _ => rfl)
  | shr a n ih =>
    intro p wf i j s P h iv next
    obtain ⟨_, ha, hs⟩ := h.cut
    apply ih hd ha iv
    intro t ht keep hx preserve
    apply hs.shift
    intro f
    refine next _ ?_ ?_ ?_ (fun h => preserve (freeLeft h))
    · exact ht
    · exact keep
    exact congrArg (fun z : W => z >>> n.val) hx
  | add a b ia ib | mask a b ia ib =>
    simp only [depth] at hd
    intro p wf i j s P h iv next
    simp only [expr] at h next
    apply evalCommutative (a := a) (b := b) (opt := opt) (by omega)
      (ia (d := d+1) (by omega)) (ib (d := d) (by omega)) h iv
    intro k t src u v hc ht keep hx hy preserve order
    first | apply hc.add hy | apply hc.mask hy
    intro f
    refine next _ (by exact ht) (by exact keep) ?_ preserve
    rcases order with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [Expr.eval, ← hx]; rfl
    · rw [Expr.eval, ← hx]
      first | exact BitVec.add_comm .. | exact BitVec.and_comm ..
  | sub a b ia ib =>
    simp only [depth] at hd
    intro p wf i j s P h iv next
    simp only [expr] at h next
    apply evalBinary (b := b) (opt := opt) (by omega)
      (ia (d := d+1) (by omega)) (ib (d := d) (by omega)) h iv
    intro k t src hc ht keep hx hy preserve
    apply hc.sub hy
    intro f
    refine next _ (by exact ht) (by exact keep) ?_ preserve
    rw [Expr.eval, ← hx]
    rfl

private theorem Span.parallelPair {a b : Expr 64 g} {code : Program}
    (h : Span p i j code) (hc : Compiler.parallelPair pin a b = some code)
    (iv : Inv pin e st s)
    (next : ∀ t, Inv pin e st t → val t .rax = a.eval st.store →
      val t .rcx = b.eval st.store → Go p j t P) : Go p i s P := by
  unfold Compiler.parallelPair at hc
  split at hc <;> try contradiction
  split at hc <;> try contradiction
  obtain rfl := Option.some.inj hc
  obtain ⟨_, h, hb⟩ := h.cut
  obtain ⟨_, h, ha⟩ := h.cut
  obtain ⟨_, hx, hy⟩ := h.cut
  apply hx.slotRead iv
  apply hy.slotRead (e := e) (st := st) (by exact iv)
  apply ha.addImm
  intro _
  apply hb.addImm
  intro _
  exact next _ iv rfl rfl

theorem Span.pair {a b : Expr 64 g} (h : Span p i j (Compiler.pair pin opt a b))
    (iv : Inv pin e st s) (hd : pairDepth a b ≤ e.cap)
    (next : ∀ t, Inv pin e st t → val t .rax = a.eval st.store →
      val t .rcx = b.eval st.store → Go p j t P) : Go p i s P := by
  unfold Compiler.pair at h
  cases eq : (if opt.pipeline then Compiler.parallelPair pin a b else none) <;> rw [eq] at h
  case some =>
    split at eq <;> try contradiction
    exact h.parallelPair eq iv next
  simp only [pairDepth, maxBound] at hd
  apply evalOperands (b := b) (opt := opt) (d := 0) (by omega)
    (evalExpr opt a st (by omega)) (evalExpr opt b st (by omega)) h iv
  exact fun t ht _ => next t ht

def Outputs (e : Env g) (m : DataMem) (n : Nat) (vs : List W) :=
  ∀ i v, vs[i]? = some v → Has m (e.addr (.out (n+i))) v

private theorem Span.output {a : Expr 64 g} {n : Nat}
    (h : Span p i j (Compiler.output pin opt n a)) (iv : Inv pin e st s)
    (hd : depth a ≤ e.cap)
    (next : ∀ t r, Inv pin e st t → Stable e 0 s.dmem t.dmem → val t r = a.eval st.store →
      ∀ k, Span p k j (Compiler.put (outPos g n) r) → Go p k t P) : Go p i s P := by
  unfold Compiler.output at h
  split at h
  · rename_i r hr
    split at hr <;> try contradiction
    exact next s r iv (.refl ..) (resident_value hr iv) _ h
  · obtain ⟨_, ha, hout⟩ := h.cut
    apply evalExpr opt a st (by simpa using hd) ha iv
    exact fun _ ht keep hx _ => next _ _ ht keep hx _ hout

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
    apply h.output iv hd.1
    intro t r ht keep hx k hout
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
