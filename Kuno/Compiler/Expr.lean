import Kuno.Compiler.Memory

/-! Composition of instruction rules for expressions, spilled operands and exit fields. -/

namespace Kuno.Compiler

open Lang
open Kraken (WellFormedLayout)
set_option maxHeartbeats 120000
set_option maxRecDepth 650

variable {g : Shape} {e : Env g} {st : State 64 g} {s : MachineData} {i j d : Nat}
  {p : Program} [WellFormedLayout p] {P : MachineState → Prop} {x y : W}

theorem maxBound {a b k : Nat} : max a b ≤ k ↔ a ≤ k ∧ b ≤ k := by omega

theorem Span.frameLoad {n : Nat} {r : Reg64} (h : Span p i j (Compiler.get r n)) (iv : Inv e st s)
    (old : Has s.dmem (offset (val e.entry .rdi) n) x)
    (next : Go p j (set s r x) P) : Go p i s P :=
  h.get (by rw [iv.1.1]; exact old) next

theorem Span.frameStore {n : Nat} {r : Reg64} (h : Span p i j (Compiler.put n r)) (iv : Inv e st s)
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

def Eval (e : Env g) (st : State 64 g) (d : Nat) (code : Program) (x : W) : Prop :=
  ∀ {p : Program} [WellFormedLayout p] {i j : Nat} {s : MachineData} {P : MachineState → Prop},
    Span p i j code → Inv e st s →
    (∀ t, Inv e st t → Stable e d s.dmem t.dmem → val t .rax = x → Go p j t P) → Go p i s P

theorem evalPair {l r : Program} (hd : d < e.cap) (hl : Eval e st (d+1) l x)
    (hr : Eval e st d r y) (h : Span p i j (pairCode g d l r)) (iv : Inv e st s)
    (next : ∀ t, Inv e st t → Stable e d s.dmem t.dmem → val t .rax = x →
      val t .rcx = y → Go p j t P) : Go p i s P := by
  obtain ⟨_, h, hc⟩ := h.cut
  obtain ⟨_, h, ha⟩ := h.cut
  obtain ⟨_, hb, hspill⟩ := h.cut
  apply hr hb iv
  intro t ht keep hy
  obtain ⟨_, hv⟩ := ht.2.space (.tmp d) hd
  apply hspill.frameStore ht hv
  rw [hy]
  have hw := ht.2.aux (x := y) (d := .tmp d) hd (.inl ⟨d, rfl⟩)
  refine hl ha ?_ ?_
  · exact ⟨ht.1, hw⟩
  intro u hu keep' hx
  have load := keep'.tmp d (Nat.lt_succ_self _) y (written ..)
  apply hc.frameLoad hu load
  exact next _ hu (keep.spill hd ht.2.valid keep') hx rfl

theorem evalExpr (a : Expr 64 g) (st : State 64 g) (hd : d + depth a ≤ e.cap) :
    Eval e st d (expr d a) (a.eval st.store) := by
  induction a generalizing d with
  | lit x =>
    intro p wf i j s P h iv next
    exact h.imm (next _ iv (.refl ..) rfl)
  | slot x =>
    intro p wf i j s P h iv next
    exact h.frameLoad iv (iv.2.slot x) (next _ iv (.refl ..) rfl)
  | len a =>
    intro p wf i j s P h iv next
    apply h.frameLoad iv (iv.2.len a)
    exact next _ iv (.refl ..) (by rw [Expr.eval, iv.2.size]; rfl)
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
    obtain ⟨_, hab, hc⟩ := h.cut
    apply evalPair (by omega) (ia (d := d+1) (by omega)) (ib (d := d) (by omega)) hab iv
    intro t ht keep hx hy
    first | apply hc.add | apply hc.sub | apply hc.mask
    intro f
    refine next _ ?_ ?_ ?_
    · exact ht
    · exact keep
    rw [Expr.eval, ← hx, ← hy]
    rfl

theorem Span.pair {a b : Expr 64 g} (h : Span p i j (Compiler.pair a b))
    (iv : Inv e st s) (hd : pairDepth a b ≤ e.cap)
    (next : ∀ t, Inv e st t → val t .rax = a.eval st.store →
      val t .rcx = b.eval st.store → Go p j t P) : Go p i s P := by
  simp only [pairDepth, maxBound] at hd
  apply evalPair (d := 0) (by omega) (evalExpr a st (by omega)) (evalExpr b st (by omega)) h iv
  exact fun t ht _ => next t ht

def Outputs (e : Env g) (m : DataMem) (n : Nat) (vs : List W) :=
  ∀ i v, vs[i]? = some v → Has m (e.addr (.out (n+i))) v

theorem Span.fields {es : List (Expr 64 g)} {n : Nat} (h : Span p i j (Compiler.fields n es))
    (iv : Inv e st s) (hd : fieldsDepth es ≤ e.cap) (hn : n + es.length ≤ e.cap)
    (next : ∀ t, Inv e st t → Outputs e t.dmem n (es.map (Expr.eval st.store)) →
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
    apply evalExpr a st (by simpa using hd.1) ha iv
    intro t ht keep hx
    obtain ⟨_, old⟩ := ht.2.space (.out n) lt
    apply hout.frameStore ht old
    rw [hx]
    refine ih htail ?_ hd.2 (by omega) ?_
    · exact ⟨ht.1, ht.2.aux (d := .out n) lt (.inr ⟨n, rfl⟩)⟩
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
      exact preserve k (by omega) v (ht.2.valid.other (d := .out n) lt bound
        (by simp [Nat.ne_of_lt hk]) (keep.out k bound v hv))

end Kuno.Compiler
