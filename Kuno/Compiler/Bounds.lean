import Kuno.Compiler.Emit

/-! Facts that justify deleting buffer checks on the active path. -/

namespace Kuno.Compiler
open Lang

variable {g : Shape} {st t : State 64 g} {enabled propagate : Bool}

def ValidGuard (facts : Guard g) (st : State 64 g) : Prop :=
  ∀ x a, (x, a) ∈ facts → st.store.slot[x.val].toNat < st.store.mem[a.val].size

theorem noGuard : st.active = true → ValidGuard [] st := by intro _ _ _ h; contradiction

private theorem guardSingle {q : Test 64 g} (h : q.holds st = true) :
    ValidGuard (guardOf enabled q) st := by
  intro x a mem
  unfold guardOf at mem
  split at mem
  · split at mem
    · cases List.mem_singleton.mp mem
      simp only [Test.holds, Bool.and_eq_true_iff, Test.eval, Expr.eval, BitVec.ult_eq_decide,
        decide_eq_true_eq, BitVec.toNat_ofNat] at h
      exact Nat.lt_of_lt_of_le h.2 (Nat.mod_le _ _)
    · contradiction
  · contradiction

theorem ValidGuard.append {a b : Guard g} (h : ValidGuard a st) (k : ValidGuard b st) :
    ValidGuard (a ++ b) st :=
  fun x buf mem => (List.mem_append.mp mem).elim (h x buf) (k x buf)

theorem ValidGuard.inherited {a : Guard g} (h : ValidGuard a st) :
    ValidGuard (Compiler.inherited propagate a) st := by
  unfold Compiler.inherited
  split
  · exact h
  · simp [ValidGuard]

theorem guardTrue {q : Test 64 g} (h : q.holds st = true) :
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

theorem guardAfter {fact : Guard g} {c : Stmt 64 g}
    (safe : st.active = true → ValidGuard fact st) (run : Exec c st t)
    (ht : t.active = true) : ValidGuard (after enabled propagate fact c) t := by
  unfold after
  split
  · rename_i dst a idx
    cases run
    split
    · intro x b mem
      obtain ⟨alt, ne⟩ := List.mem_filter.mp mem
      have diff : dst.val ≠ x.val := fun eq => (bne_iff_ne.mp ne) (Fin.ext eq.symm)
      cases hs : st.active
      · simp [State.perform, hs] at ht
      cases someVal : st.store.mem[a.val][st.store.slot[idx.val].toNat]? with
      | some v =>
        simp only [State.perform, hs, ↓reduceIte, Op.eval, Expr.eval, someVal,
          Store.put, Vector.getElem_set_ne dst.isLt x.isLt diff]
        rcases List.mem_cons.mp alt with eq | prev
        · cases eq
          exact (Array.getElem?_eq_some_iff.mp someVal).choose
        exact safe hs x b prev
      | none =>
        simp only [State.perform, hs, ↓reduceIte, Op.eval, Expr.eval, someVal] at ht
        contradiction
    · exact noGuard ht
  · rename_i a idx value
    cases run
    cases hs : st.active
    · simp [State.perform, hs] at ht
    intro x b mem
    have old := safe hs x b mem
    simp only [State.perform, hs, ↓reduceIte, Op.eval]
    split
    · exact old
    split
    · by_cases eq : a.val = b.val
      · simpa [eq] using old
      · simp [Vector.getElem_set_ne a.isLt b.isLt eq, old]
    · exact old
  · split
    · intro x a mem
      obtain ⟨prev, clean⟩ := List.mem_filter.mp mem
      have unmodified : x ∉ writes c := by simpa using clean
      have same := run.stable (e := .slot x) (by
        intro y hy
        simp only [inputs, List.mem_singleton]
        exact fun eq => unmodified (eq ▸ hy))
      change t.store.slot[x.val] = st.store.slot[x.val] at same
      rw [same, run.bufferSize]
      exact safe (run.active_start ht) x a prev
    · exact noGuard ht

end Kuno.Compiler
