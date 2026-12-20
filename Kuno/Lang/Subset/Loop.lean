import Kuno.Lang.Subset.Search

/-! Exact finite-tape execution, including the original transfer entry. -/

namespace Kuno.Subset
open Lang Lang.Programs
open Expr (lit)
local macro:max "i%" n:num : term => `(⟨$n, by decide⟩)
local macro:max "v%" n:num : term => `(Expr.slot i%$n)

variable {s : Stage} {t u z : S} {n r j : ℕ} {b : Data} {f : Bool}

private theorem writeAt (ok : Ready n b s t) (e : Expr 64 sig) (idx : (e.eval t.store).toNat = j)
    (lt : j < (pack s.a b).size) {a : List ℕ}
    (mem : (pack s.a b).setIfInBounds j (word s.i) = pack a b) :
    ∃ z, Exec (.op (.store i%0 e v%1)) t z ∧ Ready n b ⟨s.i,a⟩ z ∧
      z.tape = t.tape ∧ z.cursor = t.cursor := by
  refine ⟨_, .op .., ⟨?_,?_,?_,?_⟩,?_,?_⟩ <;>
    simp only [State.perform, State.active, ok.live, BEq.rfl, ↓reduceIte, Op.eval,
      List.length_cons, List.length_nil, Nat.reduceAdd, Fin.zero_eta, Fin.isValue,
      List.get_eq_getElem, Fin.val_eq_zero, List.getElem_cons_zero, beq_iff_eq, reduceCtorEq,
      idx, ok.row, lt, Expr.eval, asWord ok.idx, mem, Vector.eq_mk, Vector.toArray_set,
      ok.count]
  · rw [ok.mem]
    rfl
  · exact Nat.mod_eq_of_lt (by rw [← ok.idx]; exact t.store.slot[1].isLt)

private theorem reservoir_commit (ok : Ready n b s t) (h : Sized false n b.length s)
    (len : b.length < M) (rank : t.store.slot[2].toNat = r) :
    ∃ z, Exec (Code.commit false) t z ∧ Ready n b ⟨s.i,(update false s r).a⟩ z ∧
      z.tape = t.tape ∧ z.cursor = t.cursor := by
  have cap : s.a.length = b.length := h.quota
  have guard : (Test.lt v%2 (.len i%0) : Test 64 sig).holds t = true ↔ r < s.a.length := by
    simp [Test.holds, Test.eval, Expr.eval, State.active, ok.live, ok.row, rank, cap,
      pack_size cap.le, BitVec.ult_iff_lt, BitVec.lt_def, Nat.mod_eq_of_lt len]
  by_cases lt : r < s.a.length
  · obtain ⟨z,run,post,ht,hc⟩ := writeAt ok v%2 rank (by rw [pack_size cap.le, ← cap]; exact lt)
      (pack_set lt b s.i)
    exact ⟨z,.yes (guard.mpr lt) run,post,ht,hc⟩
  · refine ⟨t,.no (Bool.eq_false_iff.mpr (mt guard.mp lt)) ?_,?_,rfl,rfl⟩
    · simpa [State.perform, Op.eval] using Exec.op .skip t
    · simpa [update, List.set_eq_of_length_le (not_lt.mp lt)] using ok

theorem inc (ok : Ready n b s t) (fit : s.i + 1 < M) :
    ∃ z, Exec Code.inc t z ∧ Ready n b ⟨s.i + 1,s.a⟩ z ∧
      z.tape = t.tape ∧ z.cursor = t.cursor := by
  refine ⟨_, .op .., ⟨?_,?_,?_,?_⟩,?_,?_⟩ <;>
    simp [State.perform, State.active, Op.eval, Expr.eval, Store.put, ok.live, ok.mem, ok.count,
      ok.idx, Nat.mod_eq_of_lt fit]

private theorem init (len : b.length < M) {j : ℕ} {t : S} (le : j ≤ b.length)
    (ok : Ready n b ⟨j, List.range j⟩ t) :
    ∃ z, Exec Code.init t z ∧ Ready n b (initial false n b.length) z ∧
      z.tape = t.tape ∧ z.cursor = t.cursor := by
  have cap : (List.range j).length ≤ b.length := by simpa
  have guard : (Test.lt v%1 (.len i%0) : Test 64 sig).holds t = true ↔ j < b.length := by
    simp [Test.holds, Test.eval, State.active, Expr.eval, ok.live, ok.idx, ok.row,
      pack_size cap, BitVec.ult_iff_lt, BitVec.lt_def, Nat.mod_eq_of_lt len]
  by_cases lt : j < b.length
  · have push := pack_push (a := List.range j) (b := b) (by simpa) j
    rw [List.length_range, ← List.range_succ] at push
    obtain ⟨u,first,post,ut,uc⟩ := writeAt ok v%1 (j := j) ok.idx
      (by rw [pack_size cap]; exact lt) push
    obtain ⟨v,second,ready,vt,vc⟩ := inc post (by dsimp; omega)
    obtain ⟨z,rest,out,zt,zc⟩ := init len lt ready
    exact ⟨z,.step (guard.mpr lt) (.seq first second) rest, out,
      zt.trans (vt.trans ut), zc.trans (vc.trans uc)⟩
  · have eq := le_antisymm le (not_lt.mp lt)
    subst j
    exact ⟨t,.stop (Bool.eq_false_iff.mpr (mt guard.mp lt)),ok,rfl,rfl⟩
termination_by b.length - j

theorem fits_next (ok : Fits s) (f : Bool) (fit : s.i < M) (h : r < s.i + 1) :
    Fits (update f s r) := by
  intro x hx
  cases f
  · rcases List.mem_or_eq_of_mem_set hx with mem | eq
    · exact ok _ mem
    · exact eq ▸ fit
  · simp only [update, ite_true, List.mem_append, List.mem_singleton] at hx
    rcases hx with mem | eq
    · exact ok _ mem
    · split at eq <;> omega

private def program (f : Bool) : Cmd :=
  .seq (Code.loop f) (done "Sample" [v%1])

private theorem loop (le : b.length ≤ n) (fit : n < M) {s : Stage} {t : S}
    (ok : Ready n b s t) (sz : Sized f n b.length s) (good : Fits s) :
    ∃ z, Exec (program f) t z ∧ z.result = target f n b s t := by
  have guard : Code.more.holds t = true ↔ s.i < n := by
    simp [Code.more, Test.holds, Test.eval, State.active, Expr.eval, ok.live, ok.count,
      ok.idx, BitVec.ult_iff_lt, BitVec.lt_def]
  by_cases lt : s.i < n
  · obtain ⟨u,read,out⟩ := ticket f fit lt ok
    rcases out with ⟨off,eq⟩ | ⟨r,hr,post,rank,short,eq⟩
    · have off' : Code.more.holds u = false := by simp [Test.holds,off]
      exact ⟨u, .seq (.step (guard.mpr lt) (.seq read (inert _ off)) (.stop off'))
        (inert _ off), eq⟩
    · have commit : ∃ v, Exec (Code.commit f) u v ∧ Ready n b ⟨s.i,(update f s r).a⟩ v ∧
          v.tape = u.tape ∧ v.cursor = u.cursor := by
        cases f
        · exact reservoir_commit post sz (le.trans_lt fit) rank
        · exact floyd_commit post sz (le.trans_lt fit) lt good rank
      obtain ⟨v,write,p,vt,vc⟩ := commit
      obtain ⟨w,add,ready,wt,wc⟩ := inc p (by dsimp; omega)
      have tape := wt.trans vt
      have cursor := wc.trans vc
      obtain ⟨z,run,res⟩ := loop le fit (s := update f s r) ready (sz.next lt r)
        (fits_next good f (lt.trans fit) hr)
      cases run with
      | seq rest last =>
        refine ⟨z, .seq (.step (guard.mpr lt) (.seq read (.seq write add)) rest) last, ?_⟩
        exact res.trans ((show target f n b (update f s r) w = target f n b (update f s r) u
          by simp [target,tape,cursor]).trans eq)
  · refine ⟨_,.seq (.stop (Bool.eq_false_iff.mpr (mt guard.mp lt))) (.op ..),?_⟩
    simp [State.perform, State.result, State.active, Op.eval, Expr.eval, ok.live, ok.mem,
      asWord ok.idx, target, stopped _ _ _ _ (not_lt.mp lt), reply, lt]
termination_by t.tape.length
decreasing_by rw [tape]; exact short
private def prep (f : Bool) : Cmd :=
  if f then Code.start else .seq (.op (.set i%1 (lit 0))) Code.init

private theorem run_init (f : Bool) (fit : n < M) (le : b.length ≤ n) (xs : Tape 64) :
    ∃ z, Exec (prep f) {store := input n b, tape := xs} z ∧
      Ready n b (initial f n b.length) z ∧ z.tape = xs ∧ z.cursor = 0 := by
  have len := le.trans_lt fit
  cases f
  · have ok : Ready n b ⟨0, List.range 0⟩
        (({store := input n b, tape := xs} : S).perform (.set i%1 (lit 0))) := by
      exact ⟨rfl,rfl,Nat.mod_eq_of_lt fit,rfl⟩
    obtain ⟨z,run,ready,ht,hc⟩ := init len (Nat.zero_le _) ok
    exact ⟨z,.seq (.op ..) run,ready,ht,hc⟩
  · have h : BitVec.ofNat 64 b.length ≤ word n := by
      simpa [word, BitVec.le_def, Nat.mod_eq_of_lt len, Nat.mod_eq_of_lt fit]
    refine ⟨_, .op .., ⟨rfl,rfl,Nat.mod_eq_of_lt fit,?_⟩,rfl,rfl⟩
    change (word n - BitVec.ofNat 64 b.length).toNat = n - b.length
    rw [BitVec.toNat_sub_of_le h]
    simp [word, Nat.mod_eq_of_lt fit, Nat.mod_eq_of_lt len]

private def check : Test 64 sig := .lt v%0 (.len i%0)

private theorem join (no : check.holds t = false) (start : Exec (prep f) t u)
    (run : Exec (program f) u z) : Exec (kernel f).body t z := by
  cases f
  · change Exec (.seq _ _) t u at start
    cases start with
    | seq one two => exact .no no (.seq one (.seq two run))
  · exact .no no (.seq start run)

private theorem test_size (fit : n < M) (len : b.length < M) (xs : Tape 64) :
    check.holds {store := input n b, tape := xs} = true ↔ n < b.length := by
  simp [check, Test.holds, Test.eval, Expr.eval, State.active, input, BitVec.ult_iff_lt,
    BitVec.lt_def, word, Nat.mod_eq_of_lt fit, Nat.mod_eq_of_lt len]

theorem execute (f : Bool) (fit : n < M) (le : b.length ≤ n) (xs : Tape 64) :
    ∃ z, Exec (kernel f).body {store := input n b, tape := xs} z ∧
      z.result = answer f n b xs := by
  obtain ⟨t,start,ok,ht,hc⟩ := run_init f fit le xs
  have good : Fits (initial f n b.length) := by
    intro x hx
    cases f <;> simp [initial] at hx
    omega
  obtain ⟨z,run,res⟩ := loop le fit ok (init_sized f le) good
  have no := Bool.eq_false_iff.mpr (mt (test_size fit (le.trans_lt fit) xs).mp (not_lt.mpr le))
  exact ⟨z,join no start run,by simpa [target,ht,hc,answer] using res⟩

/-- Both reject k > n before consuming any tape or changing the buffer. -/
theorem invalid (f : Bool) (fit : n < M) (len : b.length < M) (lt : n < b.length)
    (xs : Tape 64) :
    ∃ z, Exec (kernel f).body {store := input n b, tape := xs} z ∧
      z.result = ⟨.done "Invalid" [], #[b.toArray], 0⟩ := by
  have yes := (test_size fit len xs).mpr lt
  cases f <;> exact ⟨_, .yes yes (.op ..), rfl⟩

end Kuno.Subset
