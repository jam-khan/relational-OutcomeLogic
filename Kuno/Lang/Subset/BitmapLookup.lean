import Kuno.Lang.Subset.BitmapInvariant

/-! Address arithmetic and collision resolution for the packed table. -/

namespace Kuno.Subset.Bits
open Lang Lang.Programs
open Expr (lit)
local macro:max "i%" n:num : term => `(⟨$n, by decide⟩)
local macro:max "v%" n:num : term => `(Expr.slot i%$n)

variable {s : Stage} {t u z : S} {n r j : ℕ} {b w : Data} {v : Word 64}

structure Params (n : ℕ) (b : Data) : Prop where
  fit : n < M
  le : b.length ≤ n
  room : b.length + (64 + (n / 64 + 1)) < M

theorem layout (room : b.length + (64 + (n / 64 + 1)) < M)
    (h : MapOk n s.a w) (cap : s.a.length ≤ b.length)
    (ok : Ready n (b ++ w) s t) :
    (capacity.eval t.store).toNat = w.length ∧ (size.eval t.store).toNat = b.length := by
  have sm : b.length + w.length < M := h.len.symm ▸ room
  have len := pack_size (a := s.a) (b := b ++ w) (by simp; omega)
  have aux : (capacity.eval t.store).toNat = w.length := by
    have hc : n / 64 + 65 < M := by omega
    simp [capacity, Expr.eval, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ok.count,
      Nat.mod_eq_of_lt hc, h.len]
    omega
  have big : ((Expr.len i%0 : Expr 64 sig).eval t.store).toNat = b.length + w.length := by
    simp [Expr.eval, ok.row, len, Nat.mod_eq_of_lt sm]
  have lt : capacity.eval t.store ≤ (Expr.len i%0 : Expr 64 sig).eval t.store := by
    rw [BitVec.le_def, aux, big]
    omega
  exact ⟨aux, by rw [size, Expr.eval, BitVec.toNat_sub_of_le lt, big, aux, Nat.add_sub_cancel]⟩

structure AtRank (n : ℕ) (b w : Data) (s : Stage) (r : ℕ) (t : S) : Prop
    extends Ready n (b ++ w) s t where
  rank : t.store.slot[2].toNat = r
  out : t.store.slot[3].toNat = b.length

theorem AtRank.loc (ok : AtRank n b w s r t) (p : Params n b) (lt : r < n) :
    (index.eval t.store).toNat = b.length + (64 + r/64) := by
  have := p.room
  have sm : b.length + 64 < M := by omega
  have sm' : b.length + (64 + r/64) < M := by omega
  simp [index, Expr.eval, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    ok.out, ok.rank, Nat.mod_eq_of_lt sm, Nat.mod_eq_of_lt sm', Nat.add_assoc]

private theorem AtRank.key (ok : AtRank n b w s r t) (p : Params n b) :
    (maskIndex.eval t.store).toNat = b.length + r%64 := by
  have := p.room
  have mask : r &&& 63 = r%64 := Nat.and_two_pow_sub_one_eq_mod r 6
  have sm : b.length + r%64 < M := by omega
  simp [maskIndex, Expr.eval, ok.rank, ok.out, BitVec.toNat_and, mask, Nat.mod_eq_of_lt sm]

structure Loaded (n : ℕ) (b w : Data) (s : Stage) (r : ℕ) (v : Word 64) (t : S) : Prop
    extends AtRank n b w s r t where
  key : t.store.slot[4] = one r
  value : t.store.slot[5] = v
  read : w[64 + r/64]? = some v

private theorem load (ok : AtRank n b w s r t) (p : Params n b)
    (cap : s.a.length ≤ b.length) (h : MapOk n s.a w) (lt : r < n) :
    ∃ z v, Exec lookup t z ∧ Loaded n b w s r v z ∧
      (miss.holds z = true ↔ r ∉ s.a) ∧ z.tape = t.tape ∧ z.cursor = t.cursor := by
  obtain ⟨v,hv,flag⟩ := h.flag _ lt
  have hk := aux_read cap (h.mask r)
  have hv' := aux_read cap hv
  let u := t.perform (.load i%4 i%0 maskIndex)
  have uok : AtRank n b w s r u ∧ u.store.slot[4] = one r ∧
      u.tape = t.tape ∧ u.cursor = t.cursor := by
    refine ⟨⟨⟨?_,?_,?_,?_⟩,?_,?_⟩,?_,?_,?_⟩ <;>
      simp [u, State.perform, State.active, Op.eval, Store.put, ok.live, ok.mem, hk,
        ok.count, ok.idx, ok.out, ok.rank, ok.key p]
  obtain ⟨live,key,ut,uc⟩ := uok
  let z := u.perform (.load i%5 i%0 index)
  have post : Loaded n b w s r v z ∧ z.tape = u.tape ∧ z.cursor = u.cursor := by
    refine ⟨⟨⟨⟨?_,?_,?_,?_⟩,?_,?_⟩,?_,?_,hv⟩,?_,?_⟩ <;>
      simp [z, State.perform, State.active, Op.eval, Store.put, live.live, live.mem, hv',
        live.count, live.idx, live.out, live.rank, live.loc p lt, key]
  refine ⟨z,v, .seq (.op ..) (.op ..),post.1,?_,post.2.1.trans ut,post.2.2.trans uc⟩
  simp only [miss, Test.holds, Test.eval, State.active, post.1.live, Expr.eval,
    post.1.value, post.1.key, BEq.rfl, Bool.true_and, beq_iff_eq]
  rw [test, Bool.eq_false_iff]
  exact not_congr flag
/-- The selected position is absent before the write, so adding its mask
cannot carry into an adjacent bit. -/
theorem resolve_position (p : Params n b) (sz : Sized true n b.length s) (lt : s.i < n)
    (fresh : s.i ∉ s.a) (h : MapOk n s.a w) (ok : Ready n (b ++ w) s t)
    (rank : t.store.slot[2].toNat = r) (hr : r < s.i + 1) :
    let x := if r ∈ s.a then s.i else r
    ∃ z v, Exec (.seq (.op (.set i%3 size)) (.seq lookup resolve)) t z ∧
      Loaded n b w s x v z ∧ x < n ∧ x ∉ s.a ∧ z.tape = t.tape ∧ z.cursor = t.cursor := by
  have quota : s.a.length + (n-s.i) = b.length := sz.quota
  have cap : s.a.length ≤ b.length := by omega
  let u := t.perform (.set i%3 size)
  have sizeEq := (layout p.room h cap ok).2
  have pre : AtRank n b w s r u ∧ u.tape = t.tape ∧ u.cursor = t.cursor := by
    refine ⟨⟨⟨?_,?_,?_,?_⟩,?_,?_⟩,?_,?_⟩ <;>
      simp [u, State.perform, State.active, Op.eval, Store.put, ok.live, ok.mem, ok.count,
        ok.idx, rank, sizeEq]
  obtain ⟨pre,ut,uc⟩ := pre
  obtain ⟨z,v,run,ready,guard,zt,zc⟩ := load pre p cap h (by omega)
  dsimp only
  split
  · rename_i hit
    let y := z.perform (.set i%2 v%1)
    have post : AtRank n b w s s.i y ∧ y.tape = z.tape ∧ y.cursor = z.cursor := by
      refine ⟨⟨⟨?_,?_,?_,?_⟩,?_,?_⟩,?_,?_⟩ <;>
        simp [y, State.perform, State.active, Op.eval, Expr.eval, Store.put, ready.live,
          ready.mem, ready.idx, ready.count, ready.out]
    obtain ⟨post,yt,yc⟩ := post
    obtain ⟨q,a,run',win,_,qt,qc⟩ := load post p cap h lt
    have no := Bool.eq_false_iff.mpr (mt guard.mp (not_not.mpr hit))
    exact ⟨q,a,.seq (.op ..) (.seq run (.no no (.seq (.op ..) run'))),win,lt,fresh,
      qt.trans (yt.trans (zt.trans ut)),qc.trans (yc.trans (zc.trans uc))⟩
  · rename_i absent
    have skip : Exec (.op .skip) z z := by simpa [State.perform, Op.eval] using Exec.op .skip z
    exact ⟨z,v,.seq (.op ..) (.seq run (.yes (guard.mpr absent) skip)),ready,
      by omega,absent,zt.trans ut,zc.trans uc⟩

end Kuno.Subset.Bits
