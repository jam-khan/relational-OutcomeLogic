import Kuno.Compiler.Domain

/-! Soundness of sampler range facts. All bounds concern individual words,
including words that will be rejected. No distribution assumption is needed. -/

namespace Kuno.Compiler
open Lang
set_option maxHeartbeats 450000
variable {g : Shape} {st t : State 64 g} {facts : Guard g} {c : Stmt 64 g}
  {mode : Analysis} {q : Test 64 g}

def Bound.holds (s : State 64 g) : Bound g → Prop
  | .index x a => s.store.slot[x.val].toNat < s.store.mem[a.val].size
  | .cap x a => s.store.slot[x.val].toNat ≤ s.store.mem[a.val].size
  | .below x y => s.store.slot[x.val].toNat < s.store.slot[y.val].toNat
  | .covers a b => (BitVec.ofNat 64 s.store.mem[a.val].size).toNat ≤
      (BitVec.ofNat 64 s.store.mem[b.val].size).toNat
  | .positive x => 0 < s.store.slot[x.val].toNat
  | .narrow x => s.store.slot[x.val].toNat < 2^32
  | .zero x => s.store.slot[x.val] = 0
  | .front i a => s.store.slot[i.val].toNat < (BitVec.ofNat 64 s.store.mem[a.val].size).toNat
  | .gap i a k => let n := (BitVec.ofNat 64 s.store.mem[a.val].size).toNat
                  s.store.slot[i.val].toNat < n → (n - s.store.slot[i.val].toNat) % 2 = k
  | .span x a => 0 < s.store.slot[x.val].toNat ∧
      s.store.slot[x.val].toNat ≤ s.store.mem[a.val].size
  | .factor x y => 0 < s.store.slot[x.val].toNat → s.store.slot[y.val] ≠ 0
  | .scale x i => s.store.slot[x.val].toNat ≤ (s.store.slot[i.val].toNat + 1) *
      (s.store.slot[i.val].toNat + 2)
  | .rank x i => s.store.slot[x.val].toNat < (s.store.slot[i.val].toNat + 1) *
      (s.store.slot[i.val].toNat + 2)

def ValidGuard (facts : Guard g) (st : State 64 g) : Prop :=
  ∀ f ∈ facts, f.holds st

theorem noGuard : st.active = true → ValidGuard [] st := by intro _ _ _; contradiction

theorem ValidGuard.append {a b : Guard g} (h : ValidGuard a st) (k : ValidGuard b st) :
    ValidGuard (a ++ b) st :=
  fun f mem => (List.mem_append.mp mem).elim (h f) (k f)

private theorem evenGap {i : Slot g} {a : Buffer g}
    (h : ((BitVec.ofNat 64 st.store.mem[a.val].size - st.store.slot[i.val]) &&& 1) = 0) :
    (Bound.gap i a 0).holds st := by
  intro lt
  have eq := congrArg BitVec.toNat h
  rw [BitVec.toNat_and, BitVec.toNat_sub_of_le (Nat.le_of_lt lt)] at eq
  exact (Nat.and_one_is_mod _).symm.trans eq

private theorem observedOne (h : q.holds st = true) : ValidGuard (observation mode q) st := by
  intro f mem
  unfold observation at mem
  split at mem <;> try contradiction
  all_goals
    try split at mem <;> try contradiction
    cases List.mem_singleton.mp mem
    simp only [Test.holds, Bool.and_eq_true, Test.eval, Expr.eval, BitVec.ult_eq_decide,
      decide_eq_true_eq, beq_iff_eq] at h
  · exact Nat.zero_lt_of_lt h.2
  · exact h.2
  · exact Nat.lt_of_lt_of_le h.2 (by assumption)
  · rename_i ok
    obtain ⟨_, rfl, rfl⟩ := ok
    exact evenGap h.2

theorem observed (h : q.holds st = true) : ValidGuard (observations mode q) st := by
  induction q with
  | both p q ih jh =>
    simp only [Test.holds, Test.eval, Bool.and_eq_true] at h
    exact (ih (Bool.and_eq_true_iff.mpr ⟨h.1, h.2.1⟩)).append
      (jh (Bool.and_eq_true_iff.mpr ⟨h.1, h.2.2⟩))
  | _ => exact observedOne h

theorem exited (h : q.holds st = false) (hs : st.active = true) :
    ValidGuard (exitFacts mode q) st := by
  intro f mem
  unfold exitFacts at mem
  split at mem <;> try contradiction
  split at mem <;> try contradiction
  rename_i ok
  obtain ⟨_, rfl, rfl, rfl, rfl⟩ := ok
  cases List.mem_singleton.mp mem
  intro lt
  simp only [Test.holds, hs, Test.eval, Expr.eval, BitVec.ult_eq_decide, decide_eq_true lt,
    Bool.true_and, Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq] at h
  exact evenGap (st := st) h.2 lt

private theorem room {i : Slot g} {a : Buffer g} (safe : ValidGuard facts st)
    (h : twoLeft facts i a = true) :
    st.store.slot[i.val].toNat + 2 ≤ (BitVec.ofNat 64 st.store.mem[a.val].size).toNat := by
  simp only [twoLeft, Bool.and_eq_true, List.contains_iff_mem] at h
  have lt := safe _ h.1
  have parity := safe _ h.2 lt
  simp only [Bound.holds] at lt
  omega

private theorem offsetRange {i : Slot g} {a : Buffer g} {k : Word 64} (safe : ValidGuard facts st)
    (h : ((k == 1 && facts.contains (.front i a)) || (k == 2 && twoLeft facts i a)) = true) :
    0 < (st.store.slot[i.val] + k).toNat ∧
    (st.store.slot[i.val] + k).toNat ≤ st.store.mem[a.val].size := by
  have fit := (BitVec.ofNat 64 st.store.mem[a.val].size).isLt
  have le : (BitVec.ofNat 64 st.store.mem[a.val].size).toNat ≤ st.store.mem[a.val].size :=
    Nat.mod_le _ _
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
  rcases h with ⟨rfl, hi⟩ | ⟨rfl, hi⟩
  · have lt := safe _ hi
    rw [Bound.holds] at lt
    rw [BitVec.toNat_add, show (1 : Word 64).toNat = 1 from rfl]
    omega
  · have lt := room safe hi
    rw [BitVec.toNat_add, show (2 : Word 64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
    omega

theorem divisor_ne_zero {e : Expr 64 g} (safe : ValidGuard facts st)
    (h : positive facts e = true) : e.eval st.store ≠ 0 := by
  unfold positive at h
  split at h <;> try contradiction
  · rcases Bool.or_eq_true_iff.mp h with direct | indirect
    · have lt := safe _ (List.contains_iff_mem.mp direct)
      simp only [Bound.holds] at lt
      exact fun eq => Nat.ne_of_gt lt (congrArg BitVec.toNat eq)
    obtain ⟨f, mem, ok⟩ := List.any_eq_true.mp indirect
    cases f <;> simp only at ok <;> try contradiction
    simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at ok
    obtain ⟨rfl, pos⟩ := ok
    exact safe _ mem (safe _ pos)
  · exact bne_iff_ne.mp h
  · obtain ⟨a, _, ok⟩ := List.any_eq_true.mp h
    exact fun eq => Nat.ne_of_gt (offsetRange safe ok).1 (congrArg BitVec.toNat eq)

private theorem fits {a : Buffer g} {e : Expr 64 g} (safe : ValidGuard facts st)
    (h : fitsRange facts a e = true) :
    0 < (e.eval st.store).toNat ∧ (e.eval st.store).toNat ≤ st.store.mem[a.val].size := by
  unfold fitsRange at h
  split at h <;> try contradiction
  · exact safe _ (List.contains_iff_mem.mp h)
  · exact offsetRange safe h

private theorem half {e : Expr 64 g} (safe : ValidGuard facts st)
    (h : narrow facts e = true) : (e.eval st.store).toNat < 2^32 := by
  unfold narrow at h
  split at h <;> try contradiction
  · exact safe _ (List.contains_iff_mem.mp h)
  · exact of_decide_eq_true h

/-- A high product is less than any positive upper bound on the multiplier.
This applies to the entire candidate stream, before testing the low half. -/
theorem high_lt (u v : Word 64) {n : Nat} (pos : 0 < n) (le : v.toNat ≤ n) :
    (BitVec.ofNat 64 (u.toNat * v.toNat / 2^64)).toNat < n := by
  apply Nat.lt_of_le_of_lt (Nat.mod_le _ _)
  apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2^64)).mpr
  rw [Nat.mul_comm n]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ le) (Nat.mul_lt_mul_of_pos_right u.isLt pos)

private theorem high_zero {u v : Word 64} (a : u.toNat < 2^32) (b : v.toNat < 2^32) :
    BitVec.ofNat 64 (u.toNat * v.toNat / 2^64) = 0 := by
  have small : u.toNat * v.toNat < 2^64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt b))
      (Nat.mul_lt_mul_of_pos_right a (by decide))
  rw [Nat.div_eq_of_lt small]
  rfl

private theorem onBuffers {f : Buffer g → Guard g} (each : ∀ a, ValidGuard (f a) st) :
    ValidGuard (withBuffers f) st := by
  intro b mem
  obtain ⟨a, _, hv⟩ := List.mem_flatMap.mp mem
  exact each a b hv

private theorem increment {x i : Slot g} {a : Buffer g} (safe : ValidGuard facts st) :
    ValidGuard (stepFacts facts x i a)
      {st with store := st.store.put x (st.store.slot[i.val] + 1)} := by
  intro f mem
  unfold stepFacts at mem
  split at mem <;> try contradiction
  rename_i ok
  obtain ⟨rfl, idx⟩ := ok
  have lt := safe _ idx
  simp only [Bound.holds] at lt
  have fit := (BitVec.ofNat 64 st.store.mem[a.val].size).isLt
  have le : (BitVec.ofNat 64 st.store.mem[a.val].size).toNat ≤ st.store.mem[a.val].size :=
    Nat.mod_le _ _
  split at mem
  · rename_i even
    have := safe _ even lt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl <;>
      simp only [Bound.holds, Store.put, Vector.getElem_set_self, BitVec.toNat_add,
        show (1 : Word 64).toNat = 1 from rfl] <;> omega
  · split at mem <;> try contradiction
    rename_i odd
    have := safe _ odd lt
    cases List.mem_singleton.mp mem
    simp only [Bound.holds, Store.put, Vector.getElem_set_self, BitVec.toNat_add,
      show (1 : Word 64).toNat = 1 from rfl]
    omega

private theorem rankProduct {hi lo : Slot g} {u v : Expr 64 g}
    (safe : ValidGuard facts st) (ne : hi ≠ lo)
    (run : Exec (.op (.mulWide hi lo u v)) st t) (hs : st.active = true) :
    ValidGuard (productFacts facts hi lo u v) t := by
  intro f mem
  unfold productFacts at mem
  split at mem <;> try contradiction
  · rename_i i k j l
    split at mem <;> try contradiction
    rename_i ok
    obtain ⟨rfl, rfl, rfl, h, k⟩ := ok
    cases List.mem_singleton.mp mem
    cases run
    have nh : hi.val ≠ i.val := fun e => h (Fin.ext e.symm)
    have nl : lo.val ≠ i.val := fun e => k (Fin.ext e.symm)
    simp only [Bound.holds, State.perform, hs, ↓reduceIte, Op.eval, Expr.eval, Store.put,
      Vector.getElem_set_self, Vector.getElem_set_ne lo.isLt i.isLt nl,
      Vector.getElem_set_ne hi.isLt i.isLt nh, BitVec.toNat_ofNat, BitVec.toNat_add]
    exact Nat.le_trans (Nat.mod_le ..) (Nat.mul_le_mul (Nat.mod_le ..) (Nat.mod_le ..))
  · obtain ⟨b, hb, eq⟩ := List.mem_filterMap.mp mem
    cases b <;> simp only at eq <;> try contradiction
    rename_i y i
    split at eq <;> try contradiction
    rename_i ok
    obtain ⟨rfl, h, k⟩ := ok
    cases eq
    cases run
    have nh : hi.val ≠ i.val := fun e => k (Fin.ext e.symm)
    have nl : lo.val ≠ i.val := fun e => h (Fin.ext e.symm)
    have diff : lo.val ≠ hi.val := fun e => ne (Fin.ext e.symm)
    simp only [Bound.holds, State.perform, hs, ↓reduceIte, Op.eval, Expr.eval, Store.put,
      Vector.getElem_set_self, Vector.getElem_set_ne lo.isLt i.isLt nl,
      Vector.getElem_set_ne hi.isLt i.isLt nh, Vector.getElem_set_ne lo.isLt hi.isLt diff]
    exact high_lt _ _ (Nat.mul_pos (by omega) (by omega)) (safe _ hb)

private theorem factorSafe {hi lo : Slot g} {u v : Expr 64 g}
    (run : Exec (.op (.mulWide hi lo u v)) st t) (hs : st.active = true) :
    ValidGuard (factorFact hi lo v) t := by
  intro f mem
  unfold factorFact at mem
  split at mem <;> try contradiction
  rename_i y
  split at mem <;> try contradiction
  rename_i ok
  cases List.mem_singleton.mp mem
  cases run
  have nh : hi.val ≠ y.val := fun e => ok.1 (Fin.ext e.symm)
  have nl : lo.val ≠ y.val := fun e => ok.2 (Fin.ext e.symm)
  simp only [Bound.holds, State.perform, hs, ↓reduceIte, Op.eval, Expr.eval, Store.put,
    Vector.getElem_set_self, Vector.getElem_set_ne lo.isLt y.isLt nl,
    Vector.getElem_set_ne hi.isLt y.isLt nh]
  intro pos zero
  simp [zero] at pos

private theorem mulBounds {hi lo : Slot g} {u v : Expr 64 g}
    (safe : ValidGuard facts st) (run : Exec (.op (.mulWide hi lo u v)) st t)
    (hs : st.active = true) : ValidGuard (sampleFacts facts (.op (.mulWide hi lo u v))) t := by
  rw [sampleFacts]
  split
  · exact fun _ h => by contradiction
  rename_i ne
  have diff : lo.val ≠ hi.val := fun e => ne (Fin.ext e.symm)
  refine ((ValidGuard.append ?_ (rankProduct safe ne run hs)).append (factorSafe run hs)).append
    (onBuffers ?_)
  · intro f mem
    split at mem <;> try contradiction
    rename_i ok
    cases List.mem_singleton.mp mem
    cases run
    simp only [Bound.holds, State.perform, hs, ↓reduceIte, Op.eval, Store.put,
      Vector.getElem_set_ne lo.isLt hi.isLt diff, Vector.getElem_set_self]
    exact high_zero (half safe (Bool.and_eq_true_iff.mp ok).1) (half safe (Bool.and_eq_true_iff.mp ok).2)
  · intro a f mem
    split at mem <;> try contradiction
    rename_i ok
    cases List.mem_singleton.mp mem
    cases run
    simp only [Bound.holds, State.perform, hs, ↓reduceIte, Op.eval, Store.put,
      Vector.getElem_set_ne lo.isLt hi.isLt diff, Vector.getElem_set_self]
    have fit := fits safe ok
    exact Nat.lt_of_lt_of_le (high_lt _ _ fit.1 (Nat.le_refl _)) fit.2

private theorem splitRank {q r : Slot g} {u v : Expr 64 g} {a : Buffer g}
    (safe : ValidGuard facts st)
    (left : t.store.slot[q.val].toNat = (u.eval st.store).toNat / (v.eval st.store).toNat)
    (right : t.store.slot[r.val].toNat = (u.eval st.store).toNat % (v.eval st.store).toNat)
    (size : t.store.mem[a.val].size = st.store.mem[a.val].size) :
    ValidGuard (quotientFacts facts q r u v a) t := by
  intro f mem
  unfold quotientFacts at mem
  split at mem <;> try contradiction
  rename_i x i k
  split at mem <;> try contradiction
  rename_i ok
  obtain ⟨rfl, two, rank⟩ := ok
  have hl := room safe two
  have fit := (BitVec.ofNat 64 st.store.mem[a.val].size).isLt
  have le : (BitVec.ofNat 64 st.store.mem[a.val].size).toNat ≤ st.store.mem[a.val].size :=
    Nat.mod_le _ _
  have nowrap : st.store.slot[i.val].toNat + 2 < 2^64 := Nat.lt_of_le_of_lt hl fit
  simp only [Expr.eval, BitVec.toNat_add, show (2 : Word 64).toNat = 2 from rfl,
    Nat.mod_eq_of_lt nowrap] at left right
  rcases List.mem_cons.mp mem with h | h
  · cases h
    rw [Bound.holds, left, size]
    exact Nat.lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul (y := st.store.slot[i.val].toNat + 1) (by omega)).mpr (safe _ rank)) (by omega)
  · cases List.mem_singleton.mp h
    rw [Bound.holds, right, size]
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)

private theorem divBounds {q r : Slot g} {u v : Expr 64 g}
    (safe : ValidGuard facts st) (run : Exec (.op (.divRem q r u v)) st t)
    (hs : st.active = true) (ht : t.active = true) :
    ValidGuard (sampleFacts facts (.op (.divRem q r u v))) t := by
  rw [sampleFacts]
  split
  · exact noGuard ht
  rename_i ne
  have diff : r.val ≠ q.val := fun e => ne (Fin.ext e.symm)
  have size := run.bufferSize
  have values : t.store.slot[q.val].toNat = (u.eval st.store).toNat / (v.eval st.store).toNat ∧
      t.store.slot[r.val].toNat = (u.eval st.store).toNat % (v.eval st.store).toNat := by
    cases run
    simp only [State.perform, hs, ↓reduceIte, Op.eval] at ht ⊢
    split at ht
    · contradiction
    · rename_i nz
      simp only [nz, Bool.false_eq_true, ↓reduceIte, Store.put, Vector.getElem_set_ne r.isLt q.isLt diff, Vector.getElem_set_self,
        BitVec.toNat_udiv, BitVec.toNat_umod, and_self]
  apply onBuffers
  intro a
  refine (ValidGuard.append (splitRank safe values.1 values.2 (size a)) ?_).append ?_
  · intro f mem
    split at mem <;> try contradiction
    rename_i ok
    cases List.mem_singleton.mp mem
    rw [Bound.holds, values.2, size]
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (fits safe ok).1) (fits safe ok).2
  · intro f mem
    split at mem <;> try contradiction
    split at mem <;> try contradiction
    rename_i idx
    rcases List.mem_cons.mp mem with h | h
    · cases h
      rw [Bound.holds, values.1, size]
      exact Nat.lt_of_le_of_lt (Nat.div_le_self ..) (safe _ idx)
    · cases List.mem_singleton.mp h
      rw [Bound.holds, values.2, size]
      exact Nat.lt_of_le_of_lt (Nat.mod_le ..) (safe _ idx)

theorem sampleSafe (safe : ValidGuard facts st) (run : Exec c st t) (ht : t.active = true) :
    ValidGuard (sampleFacts facts c) t := by
  have hs := run.active_start ht
  unfold sampleFacts
  split
  · apply onBuffers
    intro a
    apply ValidGuard.append
    · intro f mem
      split at mem <;> try contradiction
      rename_i ok
      have hr := fits safe ok
      cases run
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;>
        simp only [Bound.holds, State.perform, hs, ↓reduceIte, Op.eval, Expr.eval, Store.put,
          Vector.getElem_set_self] at hr ⊢
      · exact hr
      · exact hr.1
    · split
      · subst_vars
        cases run
        rw [State.perform, ite_eq_left hs]
        exact increment safe
      · exact noGuard ht
  · exact mulBounds safe run hs
  · exact divBounds safe run hs ht
  · exact noGuard ht

end Kuno.Compiler
