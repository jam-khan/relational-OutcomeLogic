import Kuno.Compiler.Range
import Kuno.Compiler.Facts

/-! Soundness of the bounds analysis, including induction over loop back edges. -/

namespace Kuno.Compiler
open Lang

variable {g : Shape} {st t : State 64 g} {mode : Analysis} {enabled propagate ranges : Bool}
  {facts : Guard g} {c : Stmt 64 g} {q : Test 64 g}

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

theorem branchSafe (h : q.holds st = true) :
    ValidGuard (branchFacts mode enabled propagate q) st := by
  apply (guardTrue h).append
  split
  · exact fun _ h => by contradiction
  · exact observed h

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
  all_goals first
    | exact prev
    | rwa [stable _ rfl]
    | rwa [stable _ (.inl rfl), stable _ (.inr rfl)]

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

/-- After a retry, the unchanged inputs still establish the bounds
of the most recent successful body. A zero-trip loop uses the entry facts. -/
private theorem retried {a : Stmt 64 g}
    (body : ∀ {s u : State 64 g}, ValidGuard (unchanged facts a) s → Exec a s u →
      u.active = true → ValidGuard (postFacts mode (unchanged facts a) a) u)
    (run : Exec (.loop q a) st t) (ht : t.active = true)
    (fixed : ValidGuard (unchanged facts a) st)
    (entry : ValidGuard (facts.filter (postFacts mode (unchanged facts a) a).contains) st) :
    q.holds t = false ∧ ValidGuard (facts.filter (postFacts mode (unchanged facts a) a).contains) t := by
  generalize eq : Stmt.loop q a = prog at run
  induction run <;> cases eq
  · exact ⟨by assumption, entry⟩
  · rename_i _ step _ again ih
    have latest := body fixed step (again.active_start ht)
    have stable := keep fixed step
    rw [unchanged, unchanged, List.filter_filter] at stable
    simp only [Bool.and_self] at stable
    refine ih ht stable ?_ rfl
    exact fun f mem => latest f (by simpa using (List.mem_filter.mp mem).2)

private theorem postSafe (safe : ValidGuard facts st) (run : Exec c st t)
    (ht : t.active = true) : ValidGuard (postFacts mode facts c) t := by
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
  | loop p a ih =>
    have fixed : ValidGuard (unchanged facts a) t := keep (c := .loop p a) safe run
    rw [postFacts]
    split
    · exact fixed
    obtain ⟨exit, latest⟩ := retried (mode := mode) (facts := facts) ih run ht
      (fun f mem => safe f (List.mem_filter.mp mem).1)
      (fun f mem => safe f (List.mem_filter.mp mem).1)
    apply (exited exit ht).append
    intro f mem
    obtain ⟨prior, seen⟩ := List.mem_filter.mp mem
    rcases Bool.or_eq_true_iff.mp seen with h | h
    · exact fixed f (by simpa using h)
    · exact latest f (List.mem_filter.mpr ⟨prior, h⟩)
  | op | read =>
    simp only [postFacts]
    apply ((generate safe run ht).append (keep safe run)).append
    split
    · exact noGuard ht
    · exact sampleSafe safe run ht

theorem guardAfter (safe : st.active = true → ValidGuard facts st) (run : Exec c st t)
    (ht : t.active = true) : ValidGuard (nextFacts mode ranges enabled propagate facts c) t := by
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
    ValidGuard (bodyFacts mode ranges enabled propagate q c facts) st := by
  have inv : ValidGuard (header mode ranges q c facts) st := by
    unfold header
    split
    · exact fun f h => safe f (List.mem_filter.mp h).1
    · simp [ValidGuard]
  exact ((branchSafe hp).append (pairedSafe inv hp)).append inv

theorem backEdge (safe : ValidGuard facts st) (hp : q.holds st = true) (body : Exec c st t)
    (ht : t.active = true) : ValidGuard (header mode ranges q c facts) t := by
  unfold header
  split
  · intro f mem
    obtain ⟨old, checked⟩ := List.mem_filter.mp mem
    have one : ValidGuard [f] st := by simpa [ValidGuard] using safe f old
    exact postSafe ((branchSafe hp (mode := mode) (enabled := true) (propagate := true)).append one) body ht f
      (by simpa using checked)
  · exact noGuard ht

theorem bodyFacts_header :
    bodyFacts mode ranges enabled propagate q c (header mode ranges q c facts) =
    bodyFacts mode ranges enabled propagate q c facts := by
  have idem : header mode ranges q c (header mode ranges q c facts) = header mode ranges q c facts := by
    cases ranges <;> simp [header, List.filter_filter]
  simp only [bodyFacts, idem]

end Kuno.Compiler
