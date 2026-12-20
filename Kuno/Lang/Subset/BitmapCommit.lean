import Kuno.Lang.Subset.BitmapLookup

/-! A successful draw commits one fresh bit and one new output. -/

namespace Kuno.Subset.Bits
open Lang Lang.Programs
open Expr (lit)
local macro:max "i%" n:num : term => `(⟨$n, by decide⟩)
local macro:max "v%" n:num : term => `(Expr.slot i%$n)

variable {s : Stage} {t u z : S} {n r j : ℕ} {b w : Data} {v : Word 64}

private def mark : Cmd := .op (.store i%0 index (.add v%5 v%4))
private def write : Cmd := .op (.store i%0 position v%2)

private theorem marked (p : Params n b) (sz : Sized true n b.length s)
    (lt : r < n) (fresh : r ∉ s.a) (h : MapOk n s.a w) (ok : Loaded n b w s r v t) :
    ∃ z w', Exec mark t z ∧ AtRank n b w' s r z ∧ MapOk n (s.a ++ [r]) w' ∧
      z.tape = t.tape ∧ z.cursor = t.cursor := by
  have quota : s.a.length + (n-s.i) = b.length := sz.quota
  have cap : s.a.length ≤ b.length := by omega
  have valid : b.length + (64 + r/64) < (pack s.a (b ++ w)).size := by
    rw [pack_size (by simp; omega), List.length_append, h.len]
    omega
  refine ⟨_,_,.op ..,⟨⟨?_,?_,?_,?_⟩,?_,?_⟩,h.mark lt fresh ok.read,?_,?_⟩ <;>
    simp only [State.perform, State.active, ok.live, BEq.rfl, ↓reduceIte, Op.eval,
      List.length_cons, List.length_nil, Nat.reduceAdd, Fin.zero_eta, Fin.isValue,
      List.get_eq_getElem, Fin.val_eq_zero, List.getElem_cons_zero, beq_iff_eq, reduceCtorEq,
      ok.loc p lt, ok.row, valid, Expr.eval, ok.value, ok.key, aux_write cap, Vector.eq_mk,
      Vector.toArray_set, ok.count, ok.idx, ok.rank, ok.out]
  rw [ok.mem]
  rfl

private theorem output (sz : Sized true n b.length s) (lt : s.i < n)
    (ok : AtRank n b w s r t) :
    ∃ z, Exec write t z ∧ Ready n (b ++ w) ⟨s.i,s.a ++ [r]⟩ z ∧
      z.tape = t.tape ∧ z.cursor = t.cursor := by
  have quota : s.a.length + (n-s.i) = b.length := sz.quota
  have cap : s.a.length < (b ++ w).length := by simp; omega
  have le : t.store.slot[1] ≤ t.store.slot[0] := by
    rw [BitVec.le_def, ok.idx, ok.count]
    exact lt.le
  have ge : t.store.slot[0] - t.store.slot[1] ≤ t.store.slot[3] := by
    rw [BitVec.le_def, BitVec.toNat_sub_of_le le, ok.idx, ok.count, ok.out]
    omega
  have pos : (position.eval t.store).toNat = s.a.length := by
    simp [position, Expr.eval, BitVec.toNat_sub_of_le ge, BitVec.toNat_sub_of_le le,
      ok.idx, ok.count, ok.out]
    omega
  refine ⟨_,.op ..,⟨?_,?_,?_,?_⟩,?_,?_⟩ <;>
    simp only [State.perform, State.active, ok.live, BEq.rfl, ↓reduceIte, Op.eval,
      List.length_cons, List.length_nil, Nat.reduceAdd, Fin.zero_eta, Fin.isValue,
      List.get_eq_getElem, Fin.val_eq_zero, List.getElem_cons_zero, beq_iff_eq, reduceCtorEq,
      pos, ok.row, pack_size cap.le, cap, Expr.eval, asWord ok.rank, pack_push cap,
      Vector.eq_mk, Vector.toArray_set, ok.count, ok.idx]
  rw [ok.mem]
  rfl

theorem commit_ok (p : Params n b) (sz : Sized true n b.length s) (lt : s.i < n)
    (fresh : s.i ∉ s.a) (h : MapOk n s.a w) (ok : Ready n (b ++ w) s t)
    (rank : t.store.slot[2].toNat = r) (hr : r < s.i + 1) :
    ∃ z w', Exec commit t z ∧ Ready n (b ++ w') ⟨s.i,(update true s r).a⟩ z ∧
      MapOk n (update true s r).a w' ∧ z.tape = t.tape ∧ z.cursor = t.cursor := by
  obtain ⟨u,v,run,live,hx,miss',ut,uc⟩ := resolve_position p sz lt fresh h ok rank hr
  obtain ⟨y,w',put,next,post,yt,yc⟩ := marked p sz hx miss' h live
  obtain ⟨z,out,done,zt,zc⟩ := output sz lt next
  cases run with
  | seq first rest =>
    cases rest with
    | seq read choose =>
      exact ⟨z,w',.seq first (.seq read (.seq choose (.seq put out))),done,post,
        zt.trans (yt.trans ut), zc.trans (yc.trans uc)⟩

end Kuno.Subset.Bits
