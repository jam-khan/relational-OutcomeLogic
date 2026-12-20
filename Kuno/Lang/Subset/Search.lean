import Kuno.Lang.Subset.Draw

/-! The search stops at the first collision, scanning the initialized
prefix backwards. Contents of the rest of the caller buffer are immaterial. -/

namespace Kuno.Subset
open Lang Lang.Programs
open Expr (lit)
local macro:max "i%" n:num : term => `(⟨$n, by decide⟩)
local macro:max "v%" n:num : term => `(Expr.slot i%$n)

variable {s : Stage} {t u z : S} {n r j : ℕ} {b : Data} {f : Bool}

theorem pack_size {a : List ℕ} (h : a.length ≤ b.length) : (pack a b).size = b.length := by
  simp [pack]
  omega

theorem pack_push {a : List ℕ} (h : a.length < b.length) (x : ℕ) :
    (pack a b).setIfInBounds a.length (word x) = pack (a ++ [x]) b := by
  apply Array.ext'
  simp only [Array.toList_setIfInBounds, pack, List.toList_toArray, List.map_append,
    List.length_append, List.length_cons, List.length_nil]
  rw [List.set_append_right _ _ (by simp)]
  rw [List.drop_eq_getElem_cons h]
  simp only [List.length_map, Nat.sub_self, List.set_cons_zero, List.map_singleton,
    List.append_assoc, List.singleton_append]

theorem pack_set {a : List ℕ} (h : j < a.length) (b : Data) (x : ℕ) :
    (pack a b).setIfInBounds j (word x) = pack (a.set j x) b := by
  apply Array.ext'
  simp only [Array.toList_setIfInBounds, pack, List.toList_toArray, List.map_set, List.length_set]
  rw [List.set_append_left _ _ (by simpa)]

private theorem pack_get {a : List ℕ} (h : j < a.length) (b : Data) :
    (pack a b)[j]? = some (word a[j]) := by
  simp [pack, List.getElem?_append_left (show j < (a.map word).length by simpa), h]

theorem Ready.row (ok : Ready n b s t) : t.store.mem[0] = pack s.a b := by
  rw [ok.mem]
  rfl

def Fits (s : Stage) : Prop := ∀ x ∈ s.a, x < M

private structure Window (n : ℕ) (b : Data) (s : Stage) (r j : ℕ) (t : S) : Prop
    extends Ready n b s t where
  rank : t.store.slot[2].toNat = r
  out : t.store.slot[3].toNat = s.a.length
  left : t.store.slot[4].toNat = j

private def dec : Op 64 sig := .set i%4 (.sub v%4 (lit 1))
private def load : Op 64 sig := .load i%5 i%0 v%4
private def found : Test 64 sig := .eq v%2 v%5
private def look (t : S) := (t.perform dec).perform load
private def pick (t : S) := (t.perform (.set i%2 v%1)).perform (.set i%4 (lit 0))
private def remaining : Test 64 sig := .lt (lit 0) v%4

private theorem readBack (ok : Window n b s r (j + 1) t) (h : j < s.a.length) (fit : Fits s) :
    Window n b s r j (look t) ∧ (look t).store.slot[5].toNat = s.a[j] ∧
    (look t).tape = t.tape ∧ (look t).cursor = t.cursor := by
  have pos : 1#64 ≤ t.store.slot[4] := by simp [BitVec.le_def, ok.left]
  have lt := fit _ (List.getElem_mem h)
  refine ⟨⟨⟨?_,?_,?_,?_⟩,?_,?_,?_⟩,?_,?_,?_⟩ <;>
    simp only [look, State.perform, State.active, ok.live, BEq.rfl, ↓reduceIte, Op.eval, dec,
      Fin.reduceFinMk, Fin.isValue, BitVec.ofNat_eq_ofNat, Store.put, Fin.coe_ofNat_eq_mod,
      Nat.reduceMod, Expr.eval, load, List.length_cons, List.length_nil, Nat.reduceAdd,
      Fin.zero_eta, ok.row, Vector.getElem_set_self, BitVec.toNat_sub_of_le
      pos, ok.left, BitVec.toNat_ofNat, Nat.reducePow, Nat.one_mod, add_tsub_cancel_right,
      pack_get h, word, Nat.mod_succ, Vector.eq_mk, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, Vector.getElem_set_ne, ok.count, OfNat.ofNat_ne_one, ok.idx,
      OfNat.ofNat_eq_ofNat, Nat.reduceEqDiff, ok.rank, Nat.succ_ne_self, ok.out,
      Nat.mod_eq_of_lt lt]
  rw [ok.mem]

private theorem remaining_iff (ok : Window n b s r j t) :
    remaining.holds t = true ↔ 0 < j := by
  simp [remaining, Test.holds, Test.eval, Expr.eval, State.active, ok.live,
    BitVec.ult_iff_lt, BitVec.lt_def, ok.left]

private theorem selected (ok : Window n b s r j t) :
    Window n b s s.i 0 (pick t) ∧ (pick t).tape = t.tape ∧ (pick t).cursor = t.cursor := by
  refine ⟨⟨⟨?_,?_,?_,?_⟩,?_,?_,?_⟩,?_,?_⟩ <;>
    simp [pick, State.perform, State.active, Op.eval, Expr.eval, Store.put, ok.live,
      ok.count, ok.idx, ok.out, ok.mem]

private theorem scanBack (fit : Fits s) (h : j ≤ s.a.length) (ok : Window n b s r j t) :
    ∃ z, Exec Code.search t z ∧
      Window n b s (if r ∈ s.a.take j then s.i else r) 0 z ∧
      z.tape = t.tape ∧ z.cursor = t.cursor := by
  induction j generalizing t with
  | zero =>
    exact ⟨t,.stop (Bool.eq_false_iff.mpr (mt (remaining_iff ok).mp (by simp))), by simpa, rfl,rfl⟩
  | succ j ih =>
    obtain ⟨next,value,ht,hc⟩ := readBack ok h fit
    have test : found.holds (look t) = true ↔ r = s.a[j] := by
      simp [found, Test.holds, State.active, next.live, Test.eval, Expr.eval, BitVec.toNat_eq,
        next.rank, value]
    have more := (remaining_iff ok).mpr (Nat.succ_pos j)
    rw [List.take_succ_eq_append_getElem h]
    by_cases hit : r = s.a[j]
    · obtain ⟨win,wt,wc⟩ := selected next
      have off := Bool.eq_false_iff.mpr (mt (remaining_iff win).mp (by simp))
      refine ⟨pick (look t), .step more (.seq (.op ..) (.seq (.op ..)
        (.yes (test.mpr hit) (.seq (.op ..) (.op ..))))) (.stop off), ?_,wt.trans ht,wc.trans hc⟩
      simpa only [List.mem_append, List.mem_singleton, hit, eq_self, or_true, or_false,
        ite_true, not_false_eq_true] using win
    · obtain ⟨z,run,win,wt,wc⟩ := ih (by omega) next
      have skip : Exec (.op .skip) (look t) (look t) := by
        simpa [State.perform, Op.eval] using Exec.op .skip (look t)
      refine ⟨z, .step more (.seq (.op ..) (.seq (.op ..)
        (.no (Bool.eq_false_iff.mpr (mt test.mp hit)) skip))) run, ?_,wt.trans ht,wc.trans hc⟩
      simpa only [List.mem_append, List.mem_singleton, hit, eq_self, or_true, or_false,
        ite_true, not_false_eq_true] using win
private def prepare (t : S) :=
  (t.perform (.set i%3 Code.pos)).perform (.set i%4 v%3)

private theorem prepared (ok : Ready n b s t) (h : Sized true n b.length s)
    (len : b.length < M) (rank : t.store.slot[2].toNat = r) :
    Window n b s r s.a.length (prepare t) ∧ (prepare t).tape = t.tape ∧
      (prepare t).cursor = t.cursor := by
  have cap : s.a.length + (n-s.i) = b.length := h.quota
  have size := pack_size (b := b) (a := s.a) (by omega)
  have le : t.store.slot[1] ≤ t.store.slot[0] := by
    rw [BitVec.le_def, ok.idx, ok.count]
    exact h.le
  have ge : t.store.slot[0] - t.store.slot[1] ≤ BitVec.ofNat 64 b.length := by
    simp [BitVec.le_def, BitVec.toNat_sub_of_le le, ok.idx, ok.count, Nat.mod_eq_of_lt len]
    omega
  have eq : (Code.pos.eval t.store).toNat = s.a.length := by
    simp [Code.pos, Expr.eval, ok.row, size, BitVec.toNat_sub_of_le ge, BitVec.toNat_sub_of_le le,
      ok.idx, ok.count, Nat.mod_eq_of_lt len]
    omega
  refine ⟨⟨⟨?_,?_,?_,?_⟩,?_,?_,?_⟩,?_,?_⟩ <;>
    simp [prepare, State.perform, State.active, Op.eval, Expr.eval, Store.put, ok.live,
      ok.idx, ok.count, ok.mem, rank, eq]

private def write (t : S) : S := t.perform (.store i%0 v%3 v%2)

private theorem written (ok : Window n b s r 0 t) (room : s.a.length < b.length) :
    Ready n b ⟨s.i,s.a ++ [r]⟩ (write t) ∧
      (write t).tape = t.tape ∧ (write t).cursor = t.cursor := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩ <;>
    simp only [write, State.perform, State.active, ok.live, BEq.rfl, ↓reduceIte, Op.eval,
      List.length_cons, List.length_nil, Nat.reduceAdd, Fin.zero_eta, Fin.isValue,
      List.get_eq_getElem, Fin.val_eq_zero, List.getElem_cons_zero, beq_iff_eq, reduceCtorEq,
      Expr.eval, ok.out, ok.row, pack_size room.le, room, asWord ok.rank, pack_push room,
      Vector.eq_mk, Vector.toArray_set, ok.count, ok.idx]
  rw [ok.mem]
  rfl

theorem floyd_commit (ok : Ready n b s t) (h : Sized true n b.length s)
    (len : b.length < M) (lt : s.i < n) (fit : Fits s) (rank : t.store.slot[2].toNat = r) :
    ∃ z, Exec (Code.commit true) t z ∧ Ready n b ⟨s.i,(update true s r).a⟩ z ∧
      z.tape = t.tape ∧ z.cursor = t.cursor := by
  have cap : s.a.length + (n-s.i) = b.length := h.quota
  obtain ⟨w,wt,wc⟩ := prepared ok h len rank
  obtain ⟨u,run,win,ut,uc⟩ := scanBack fit le_rfl w
  rw [List.take_length] at win
  obtain ⟨post,ht,hc⟩ := written win (by omega)
  exact ⟨_, .seq (.op ..) (.seq (.op ..) (.seq run (.op ..))), post,
    ht.trans (ut.trans wt), hc.trans (uc.trans wc)⟩

end Kuno.Subset
