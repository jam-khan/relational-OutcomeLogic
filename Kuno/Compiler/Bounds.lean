import Kuno.Compiler.Facts

/-! Soundness of the bounds analysis, including induction over loop back edges. -/

namespace Kuno.Compiler
open Lang

variable {g : Shape} {st t : State 64 g} {enabled propagate ranges : Bool}
  {facts : Guard g} {c : Stmt 64 g} {q : Test 64 g}

def Bound.holds (s : State 64 g) : Bound g → Prop
  | .index x a => s.store.slot[x.val].toNat < s.store.mem[a.val].size
  | .cap x a => s.store.slot[x.val].toNat ≤ s.store.mem[a.val].size
  | .below x y => s.store.slot[x.val].toNat < s.store.slot[y.val].toNat
  | .covers a b => (BitVec.ofNat 64 s.store.mem[a.val].size).toNat ≤
      (BitVec.ofNat 64 s.store.mem[b.val].size).toNat

def ValidGuard (facts : Guard g) (st : State 64 g) : Prop :=
  ∀ f ∈ facts, f.holds st

theorem noGuard : st.active = true → ValidGuard [] st := by intro _ _ _; contradiction

private theorem guardSingle (h : q.holds st = true) :
    ValidGuard (guardOf enabled q) st := by
  intro f mem
  unfold guardOf at mem
  split at mem <;> try contradiction
  all_goals
    split at mem <;> try contradiction
    cases List.mem_singleton.mp mem
    simp only [Test.holds, Bool.and_eq_true_iff, Test.eval, Expr.eval, BitVec.ult_eq_decide,
      decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at h
  · exact Nat.lt_of_lt_of_le h.2 (by rw [BitVec.toNat_ofNat]; exact Nat.mod_le _ _)
  · exact h.2
  · exact h.2

theorem ValidGuard.append {a b : Guard g} (h : ValidGuard a st) (k : ValidGuard b st) :
    ValidGuard (a ++ b) st :=
  fun f mem => (List.mem_append.mp mem).elim (h f) (k f)

theorem ValidGuard.inherited (h : ValidGuard facts st) :
    ValidGuard (Compiler.inherited propagate facts) st := by
  unfold Compiler.inherited
  split
  · exact h
  · simp [ValidGuard]

theorem guardTrue (h : q.holds st = true) :
    ValidGuard (testFacts enabled propagate q) st := by
  induction q with
  | both p q hp hq =>
    rw [testFacts]
    split
    · simp only [Test.holds, Test.eval, Bool.and_eq_true] at h
      exact (hp (Bool.and_eq_true_iff.mpr ⟨h.1, h.2.1⟩)).append
        (hq (Bool.and_eq_true_iff.mpr ⟨h.1, h.2.2⟩))
    · simp [ValidGuard]
  | _ => exact guardSingle h

private theorem keep (safe : ValidGuard facts st) (run : Exec c st t) :
    ValidGuard (unchanged facts c) t := by
  intro f mem
  obtain ⟨old, clean⟩ := List.mem_filter.mp mem
  have stable (x : Slot g) (hx : x ∈ f.deps) : t.store.slot[x.val] = st.store.slot[x.val] := by
    have ne : x ∉ writes c := by simpa using List.all_eq_true.mp clean _ hx
    exact run.stable (e := .slot x) fun y hy mem => ne ((List.mem_singleton.mp mem) ▸ hy)
  have prev := safe f old
  cases f <;> simp only [Bound.deps, List.mem_cons, List.not_mem_nil, or_false] at stable
  all_goals simp only [Bound.holds, run.bufferSize] at prev ⊢
  · rwa [stable _ rfl]
  · rwa [stable _ rfl]
  · rwa [stable _ (.inl rfl), stable _ (.inr rfl)]
  · exact prev

private theorem loaded {x i : Slot g} {a : Buffer g}
    (run : Exec (.op (.load x a (.slot i))) st t) (ht : t.active = true) :
    ValidGuard (learned x a i) t := by
  have hs := run.active_start ht
  intro f mem
  unfold learned at mem
  split at mem <;> try contradiction
  rename_i ne
  cases List.mem_singleton.mp mem
  cases run
  have diff : x.val ≠ i.val := fun eq => ne (Fin.ext eq.symm)
  cases hv : st.store.mem[a.val][st.store.slot[i.val].toNat]? with
  | some v =>
    simp only [Bound.holds, State.perform, hs, ↓reduceIte, Op.eval, Expr.eval, hv, Store.put,
      Vector.getElem_set_ne x.isLt i.isLt diff]
    exact (Array.getElem?_eq_some_iff.mp hv).choose
  | none =>
    simp only [State.perform, hs, ↓reduceIte, Op.eval, Expr.eval, hv] at ht
    contradiction

private theorem legacy (safe : ValidGuard facts st) (run : Exec c st t)
    (ht : t.active = true) : ValidGuard (after enabled propagate facts c) t := by
  unfold after
  split
  · split
    · exact (loaded run ht).append (keep safe run)
    · exact noGuard ht
  · have old := keep safe run
    exact fun f h => old _ (List.mem_filter.mpr ⟨h, List.all_eq_true.mpr (by simp [writes])⟩)
  · split
    · exact keep safe run
    · exact noGuard ht

/-- The nonwrapping distance to the upper bound is positive. Halving
it and adding back the lower endpoint stays strictly below the upper one. -/
theorem midpoint_lt {lo hi : BitVec 64} (h : lo.toNat < hi.toNat) :
    (lo + ((hi - lo) >>> (1 : Nat))).toNat < hi.toNat := by
  rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_sub_of_le (Nat.le_of_lt h),
    Nat.shiftRight_eq_div_pow]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)

private theorem generate (safe : ValidGuard facts st) (run : Exec c st t)
    (ht : t.active = true) : ValidGuard (generated facts c) t := by
  have hs := run.active_start ht
  unfold generated
  split
  · exact loaded run ht
  · intro f mem
    cases List.mem_singleton.mp mem
    cases run
    simp [Bound.holds, State.perform, hs, Op.eval, Expr.eval, Store.put, Nat.mod_le]
  · rename_i x y
    intro f mem
    obtain ⟨b, hb, eq⟩ := List.mem_filterMap.mp mem
    have old := safe _ hb
    cases b <;> simp only at eq <;> try contradiction
    all_goals
      split at eq <;> try contradiction
      subst_vars
      cases eq
      cases run
      simp only [Bound.holds, State.perform, hs, ↓reduceIte, Op.eval, Expr.eval,
        Store.put, Vector.getElem_set_self] at old ⊢
      omega
  · rename_i x l hi l' k
    split
    · rename_i ok
      obtain ⟨rfl, hk, lt⟩ := ok
      intro f mem
      obtain ⟨b, hb, eq⟩ := List.mem_filterMap.mp mem
      have old := safe _ hb
      cases b <;> simp only at eq <;> try contradiction
      split at eq <;> try contradiction
      subst_vars
      cases eq
      cases run
      simp only [Bound.holds, State.perform, hs, ↓reduceIte, Op.eval, Expr.eval, Store.put,
        Vector.getElem_set_self, hk]
      exact Nat.lt_of_lt_of_le (midpoint_lt (safe _ lt)) old
    · exact noGuard ht
  · exact noGuard ht

private theorem postSafe (safe : ValidGuard facts st) (run : Exec c st t)
    (ht : t.active = true) : ValidGuard (postFacts facts c) t := by
  induction c generalizing facts st t with
  | seq a b ia ib =>
    cases run with
    | seq ra rb => exact ib (ia safe ra (rb.active_start ht)) rb ht
  | branch p a b ia ib =>
    intro f h
    rw [postFacts] at h
    obtain ⟨yes, no⟩ := List.mem_filter.mp h
    cases run with
    | yes _ r => exact ia safe r ht f yes
    | no _ r => exact ib safe r ht f (by simpa using no)
  | _ => exact (generate safe run ht).append (keep safe run)

theorem guardAfter (safe : st.active = true → ValidGuard facts st) (run : Exec c st t)
    (ht : t.active = true) : ValidGuard (nextFacts ranges enabled propagate facts c) t := by
  unfold nextFacts
  split
  · exact postSafe (safe (run.active_start ht)) run ht
  · exact legacy (safe (run.active_start ht)) run ht

private theorem pairedSafe (safe : ValidGuard facts st) (hp : q.holds st = true) :
    ValidGuard (paired q facts) st := by
  unfold paired
  split
  · rename_i x a
    intro f mem
    obtain ⟨b, hb, eq⟩ := List.mem_filterMap.mp mem
    have old := safe _ hb
    cases b <;> simp only at eq <;> try contradiction
    split at eq <;> try contradiction
    subst_vars
    cases eq
    simp only [Test.holds, Bool.and_eq_true_iff, Test.eval, Expr.eval, BitVec.ult_eq_decide,
      decide_eq_true_eq] at hp
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hp.2 old)
      (by rw [BitVec.toNat_ofNat]; exact Nat.mod_le _ _)
  · simp [ValidGuard]

theorem loopSafe (safe : ValidGuard facts st) (hp : q.holds st = true) :
    ValidGuard (bodyFacts ranges enabled propagate q c facts) st := by
  have inv : ValidGuard (header ranges q c facts) st := by
    unfold header
    split
    · exact fun f h => safe f (List.mem_filter.mp h).1
    · simp [ValidGuard]
  exact ((guardTrue hp).append (pairedSafe inv hp)).append inv

theorem backEdge (safe : ValidGuard facts st) (hp : q.holds st = true) (body : Exec c st t)
    (ht : t.active = true) : ValidGuard (header ranges q c facts) t := by
  unfold header
  split
  · intro f mem
    obtain ⟨old, checked⟩ := List.mem_filter.mp mem
    have one : ValidGuard [f] st := by simpa [ValidGuard] using safe f old
    exact postSafe ((guardTrue hp (enabled := true) (propagate := true)).append one) body ht f
      (by simpa using checked)
  · exact noGuard ht

theorem bodyFacts_header :
    bodyFacts ranges enabled propagate q c (header ranges q c facts) =
    bodyFacts ranges enabled propagate q c facts := by
  have idem : header ranges q c (header ranges q c facts) = header ranges q c facts := by
    cases ranges <;> simp [header, List.filter_filter]
  simp only [bodyFacts, idem]

end Kuno.Compiler
