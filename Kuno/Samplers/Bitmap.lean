import Kuno.Samplers.Subset

/-! # Floyd sampling with a membership bitmap -/

/-!
## Buffer layout

Floyd with packed membership. The single buffer contains the output,
a table of 64 one-hot masks and a zeroed bitmap. One guard word makes the
size calculation safe for the entire 64-bit population range.
-/

namespace Kuno.Subset.Bits
open Lang Lang.Programs
open Expr (lit)
open scoped Kuno.Lang.Slots

def capacity : Expr 64 sig := .add (.shr v%0 i%6) (lit 65)
def size : Expr 64 sig := .sub (.len i%0) capacity
def invalid : Test 64 sig := .neg (.both (.neg (.lt (.len i%0) capacity)) (.neg (.lt v%0 size)))
def index : Expr 64 sig := .add (.add v%3 (lit 64)) (.shr v%2 i%6)
def maskIndex : Expr 64 sig := .add v%3 (.mask v%2 (lit 63))
def lookup : Cmd := .seq (.op (.load i%4 i%0 maskIndex)) (.op (.load i%5 i%0 index))
def miss : Test 64 sig := .eq (.mask v%5 v%4) (lit 0)
def resolve : Cmd :=
  .branch miss (.op .skip) (.seq (.op (.set i%2 v%1)) lookup)
def position : Expr 64 sig := .sub v%3 (.sub v%0 v%1)
def commit : Cmd := block [
  .op (.set i%3 size), lookup, resolve,
  .op (.store i%0 index (.add v%5 v%4)), .op (.store i%0 position v%2)]
def start : Cmd := .op (.set i%1 (.sub v%0 size))
def loop : Cmd := .loop Code.more (block [Code.ticket, commit, Code.inc])

def floydBits : Entry 64 sig where
  body := .branch invalid (done "Invalid" [])
    (block [start, loop, done "Sample" [v%1]])
  checked := by rfl

def masks : Data := (List.range 64).map fun i => word (2^i)

def buffer (n : Nat) (b : Data) : Data := b ++ masks ++ List.replicate (n / 64+1) 0

/-!
## Membership invariant

The membership table is a private suffix. Its first 64 words are
read-only masks. Every subsequent word records a group of 64 positions.
-/

variable {s : Stage} {t u z : S} {n r j : ℕ} {b w : Data} {v : Word 64}

def one (x : ℕ) := word (2^(x%64))

structure MapOk (n : ℕ) (a : List ℕ) (w : Data) : Prop where
  len : w.length = 64 + (n / 64 + 1)
  mask : ∀ x : ℕ, w[x%64]? = some (one x)
  flag : ∀ x < n, ∃ v, w[64+x/64]? = some v ∧ (v.getLsbD (x%64) = true ↔ x ∈ a)

theorem zero (n : ℕ) : MapOk n [] (masks ++ List.replicate (n / 64+1) 0) := by
  constructor
  · simp [masks]
  · intro x
    have h : x%64 < 64 := by omega
    rw [List.getElem?_append_left (by simpa [masks])]
    simp [masks, one, h]
  · intro x h
    refine ⟨0, ?_, by simp⟩
    rw [List.getElem?_append_right (by simp [masks])]
    simp [masks, show x/64 < n / 64 + 1 by omega]

private theorem one_bit (r j : ℕ) (h : j < 64) :
    (one r).getLsbD j = decide (r%64 = j) := by
  rw [one, word, BitVec.getLsbD_ofNat, Nat.testBit_two_pow, decide_eq_true h, Bool.true_and]

theorem test (v : Word 64) (x : ℕ) :
    v &&& one x = 0 ↔ v.getLsbD (x%64) = false := by
  constructor
  · intro h
    have eq := congrArg (fun z : Word 64 => z.getLsbD (x%64)) h
    rw [BitVec.getLsbD_and, one_bit _ _ (by omega)] at eq
    simpa using eq
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro j lt
    by_cases hj : x%64 = j
    · subst j
      simp [h]
    · rw [BitVec.getLsbD_and, one_bit _ _ lt]
      simp [hj]

variable {a : List ℕ}

theorem MapOk.mark (ok : MapOk n a w) (lt : r < n) (fresh : r ∉ a)
    (read : w[64 + r / 64]? = some v) :
    MapOk n (a ++ [r]) (w.set (64 + r / 64) (v + one r)) := by
  have cap : 64 + r / 64 < w.length := by rw [ok.len]; omega
  obtain ⟨z,hz,hbit⟩ := ok.flag r lt
  rw [read, Option.some.injEq] at hz
  subst z
  have free := (test v r).mpr (Bool.eq_false_iff.mpr (mt hbit.mp fresh))
  constructor
  · simpa using ok.len
  · intro x
    rw [List.getElem?_set, ite_eq_right (by omega : 64 + r / 64 ≠ x%64), ok.mask]
  · intro x hx
    obtain ⟨u,hu,bit⟩ := ok.flag x hx
    by_cases same : 64 + r / 64 = 64+x/64
    · rw [← same, read, Option.some.injEq] at hu
      subst u
      refine ⟨_, by rw [List.getElem?_set, ite_eq_left same, ite_eq_left cap], ?_⟩
      have eq : r%64 = x%64 ↔ x = r := by omega
      rw [BitVec.add_eq_or_of_and_eq_zero _ _ free, BitVec.getLsbD_or,
        one_bit _ _ (by omega), Bool.or_eq_true, bit, decide_eq_true_eq, eq]
      simp
    · refine ⟨u, by rw [List.getElem?_set, ite_eq_right same, hu], ?_⟩
      simp [bit, show x ≠ r by omega]

theorem pack_split (h : a.length ≤ b.length) (w : Data) :
    (pack a (b ++ w)).toList = (pack a b).toList ++ w := by
  simp [pack, List.drop_append_of_le_length h]

theorem aux_read (h : a.length ≤ b.length) (hit : w[j]? = some v) :
    (pack a (b ++ w))[b.length+j]? = some v := by
  rw [← Array.getElem?_toList, pack_split h, List.getElem?_append_right
    (by simp [pack_size h])]
  simpa [pack_size h]

theorem aux_write (h : a.length ≤ b.length) (w : Data) (j : ℕ) (v : Word 64) :
    (pack a (b ++ w)).setIfInBounds (b.length+j) v = pack a (b ++ w.set j v) := by
  apply Array.ext'
  rw [Array.toList_setIfInBounds, pack_split h, pack_split h,
    List.set_append_right _ _ (by simp [pack_size h])]
  simp [pack_size h]

/-! ## Resolving collisions -/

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
    simp [-Nat.reducePow, capacity, Expr.eval, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, ok.count,
      Nat.mod_eq_of_lt hc, h.len]
    omega
  have big : ((Expr.len i%0 : Expr 64 sig).eval t.store).toNat = b.length + w.length := by
    simp [-Nat.reducePow, Expr.eval, ok.row, len, Nat.mod_eq_of_lt sm]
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
  simp [-Nat.reducePow, index, Expr.eval, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    ok.out, ok.rank, Nat.mod_eq_of_lt sm, Nat.mod_eq_of_lt sm', Nat.add_assoc]

private theorem AtRank.key (ok : AtRank n b w s r t) (p : Params n b) :
    (maskIndex.eval t.store).toNat = b.length + r%64 := by
  have := p.room
  have mask : r &&& 63 = r%64 := Nat.and_two_pow_sub_one_eq_mod r 6
  have sm : b.length + r%64 < M := by omega
  simp [-Nat.reducePow, maskIndex, Expr.eval, ok.rank, ok.out, BitVec.toNat_and, mask,
    Nat.mod_eq_of_lt sm]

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

/-! ## Committing a position -/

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

/-!
## Agreement with linear search

Forgetting the private suffix recovers the scan implementation on
every finite tape. No restrictions on the old contents of the k slots.
-/

/-- A bitmap caller owns the first k entries of the returned array. -/
def visible (k : ℕ) (out : Result 64) : Result 64 :=
  { out with memory := #[((out.memory[0]?.getD #[]).toList.take k).toArray] }

private theorem prefix_bound (sz : Sized true n b.length s) (xs : Tape 64) :
    (feed true n s xs).1.a.length ≤ b.length := by
  induction xs generalizing s with
  | nil =>
    have : s.a.length + (n-s.i) = b.length := sz.quota
    simp [feed]
    omega
  | cons x xs ih =>
    by_cases h : s.i < n
    · simp only [feed, ite_eq_left h]
      apply ih
      unfold step
      split
      · exact sz
      · exact sz.next h _
    · have : s.a.length + (n-s.i) = b.length := sz.quota
      simp [feed, h]
      omega

private theorem project (sz : Sized true n b.length s) (w : Data) (t : S) :
    visible b.length (target true n (b ++ w) s t) = target true n b s t := by
  have cap := prefix_bound sz t.tape
  have take (a : List ℕ) (ha : a.length ≤ b.length) :
      ((pack a (b ++ w)).toList.take b.length).toArray = pack a b := by
    rw [pack_split ha]
    have eq : b.length = (pack a b).toList.length := by simp [pack_size ha]
    rw [eq, List.take_left, Array.toArray_toList]
  simp [visible, target, reply, take _ cap]

private def program : Cmd := .seq loop (done "Sample" [v%1])

private theorem run (p : Params n b) {s : Stage} {w : Data} {t : S}
    (sz : Sized true n b.length s) (h : MapOk n s.a w) (ok : Ready n (b ++ w) s t)
    (small : ∀ x ∈ s.a, x < s.i) :
    ∃ z, Exec program t z ∧ visible b.length z.result = target true n b s t := by
  have guard : Code.more.holds t = true ↔ s.i < n := by
    simp [Code.more, Test.holds, Test.eval, State.active, Expr.eval, ok.live, ok.count,
      ok.idx, BitVec.ult_iff_lt, BitVec.lt_def]
  by_cases lt : s.i < n
  · obtain ⟨u,read,out⟩ := ticket true p.fit lt ok
    rcases out with ⟨off,eq⟩ | ⟨r,hr,post,rank,short,eq⟩
    · have off' : Code.more.holds u = false := by simp [Test.holds,off]
      exact ⟨u, .seq (.step (guard.mpr lt) (.seq read (inert _ off)) (.stop off'))
        (inert _ off),by rw [eq, project sz]⟩
    · have fresh : s.i ∉ s.a := fun mem => (Nat.lt_irrefl _) (small _ mem)
      obtain ⟨v,w',write,q,h',vt,vc⟩ := commit_ok p sz lt fresh h post rank hr
      obtain ⟨y,add,ready,yt,yc⟩ := inc q (Nat.lt_of_le_of_lt lt p.fit)
      have tape := yt.trans vt
      have cursor := yc.trans vc
      have next : ∀ x ∈ (update true s r).a, x < (update true s r).i := by
        intro x hx
        simp only [update, ite_true, List.mem_append, List.mem_singleton] at hx
        change x < s.i + 1
        rcases hx with mem | he
        · exact Nat.lt_succ_of_lt (small _ mem)
        · split at he <;> omega
      obtain ⟨z,ex,hz⟩ := run p (s := update true s r) (sz.next lt r) h' ready next
      cases ex with
      | seq rest last =>
        refine ⟨z,.seq (.step (guard.mpr lt) (.seq read (.seq write add)) rest) last, ?_⟩
        have same := congrArg (visible b.length) eq
        rw [project (sz.next lt r), project sz] at same
        exact hz.trans ((show target true n b (update true s r) y =
          target true n b (update true s r) u by simp [target,tape,cursor]).trans same)
  · refine ⟨_,.seq (.stop (Bool.eq_false_iff.mpr (mt guard.mp lt))) (.op ..),?_⟩
    rw [← project sz w t]
    simp [State.perform, State.result, State.active, Op.eval, Expr.eval, ok.live, ok.mem,
      asWord ok.idx, target, stopped _ _ _ _ (not_lt.mp lt), reply, lt]
termination_by t.tape.length
decreasing_by rw [tape]; exact short

private theorem check (room : b.length + (64 + (n / 64 + 1)) < M)
    (init : MapOk n [] w) (ok : Ready n (b ++ w) ⟨0, []⟩ t) :
    (invalid.holds t = true ↔ n < b.length) ∧ (size.eval t.store).toNat = b.length := by
  have len : b.length + w.length < M := by rw [init.len]; exact room
  obtain ⟨sz,out⟩ := layout room init (s := ⟨0, []⟩) (by simp) ok
  refine ⟨?_, out⟩
  simp [-Nat.reducePow, invalid, Test.holds, Test.eval, State.active, ok.live,
    BitVec.ult_iff_lt, BitVec.lt_def,
    Expr.eval, ok.row, pack_size (show ([] : List Nat).length ≤ (b ++ w).length by simp),
    Nat.mod_eq_of_lt len, sz, out, ok.count]

theorem reject (fit : n < M) (room : b.length + (64 + (n / 64 + 1)) < M)
    (lt : n < b.length) (xs : Tape 64) :
    ∃ z, Exec floydBits.body {store := input n (buffer n b), tape := xs} z ∧
      z.result = ⟨.done "Invalid" [], #[(buffer n b).toArray], 0⟩ := by
  let w := masks ++ List.replicate (n / 64+1) (0 : Word 64)
  let t : S := {store := input n (b ++ w), tape := xs}
  have ok : Ready n (b ++ w) ⟨0, []⟩ t := ⟨rfl,rfl,Nat.mod_eq_of_lt fit,rfl⟩
  simp only [buffer, List.append_assoc]
  exact ⟨_, .yes ((check room (zero n) ok).1.mpr lt) (.op ..), rfl⟩

theorem execute (p : Params n b) (xs : Tape 64) :
    ∃ z, Exec floydBits.body {store := input n (buffer n b), tape := xs} z ∧
      visible b.length z.result = answer true n b xs := by
  let w := masks ++ List.replicate (n / 64+1) (0 : Word 64)
  have init : MapOk n [] w := zero n
  let t : S := {store := input n (b ++ w), tape := xs}
  have ok : Ready n (b ++ w) ⟨0, []⟩ t := ⟨rfl,rfl,Nat.mod_eq_of_lt p.fit,rfl⟩
  obtain ⟨valid,out⟩ := check p.room init ok
  have guard : invalid.holds t = false := Bool.eq_false_iff.mpr (mt valid.mp (not_lt.mpr p.le))
  let u := t.perform (.set i%1 (.sub v%0 size))
  have startOk : Ready n (b ++ w) (initial true n b.length) u ∧ u.tape = xs ∧ u.cursor = 0 := by
    have lt : size.eval t.store ≤ t.store.slot[0] := by
      rw [BitVec.le_def, ok.count, out]
      exact p.le
    refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩ <;>
      simp [u, State.perform, State.active, Op.eval, Expr.eval, Store.put, ok.live,
        ok.count, ok.mem, initial, BitVec.toNat_sub_of_le lt, out]
    all_goals rfl
  obtain ⟨z,ex,eq⟩ := run p (init_sized true p.le) init startOk.1 (by simp [initial])
  rw [buffer, List.append_assoc]
  exact ⟨z,.no guard (.seq (.op ..) ex),by simpa [answer,target,startOk.2.1,startOk.2.2] using eq⟩

end Kuno.Subset.Bits

/-! ## Compiled bitmap and client contract -/

namespace Kuno.Subset
open Lang RelOL RelOL.Prob Compiler Schedule
variable {n : ℕ} {b : Data}

namespace Bits

/-- Any client that computes its result from the final set, including
an integer count of correct predictions, can use bitmap Floyd. -/
theorem client {α : Type} (p : Params n b) (use : Finset ℕ → α) :
    pushforward (fun r => use (observe r).2)
      (freshLaw Lang.Programs.Transfer.reservoir.body (input n b)) =
    pushforward (fun r => use (observe (visible b.length r)).2)
      (freshLaw floydBits.body (input n (buffer n b))) := by
  have law := projected (e := floydBits) true p.fit p.le (visible b.length)
    (fun _ => rfl) (execute p)
  have eq := congrArg (pushforward (fun x : Exit => use x.2))
    ((fresh false p.fit p.le).trans law.symm)
  rw [pushforward_pushforward, pushforward_pushforward] at eq
  exact eq

theorem invalid_compiled (a : Artifact floydBits) (fit : n < M)
    (room : b.length + (64 + (n / 64 + 1)) < M) (lt : n < b.length) (xs : Tape 64) :
    Returns a n (buffer n b) xs ⟨.done "Invalid" [], #[(buffer n b).toArray], 0⟩ :=
  machine a (reject fit room lt xs)

/-- An independent choice of scratch schedule is allowed for the bitmap.
The decoded result retains the same public prefix, tag, fields and cursor
as linear Floyd, even when the tape ends part way through. -/
theorem compiled (a : Artifact floydBits) (p : Params n b) :
    (∀ xs, ∃ r, Returns a n (buffer n b) xs r ∧ visible b.length r = answer true n b xs) ∧
    (⨆ k, Weight.bind (pushforward (answer true n b) (iid (uniform M) k))
      (fun r => delivered (observe r))) = pushforward (complete n) (uniformSet n b.length) := by
  refine ⟨?_, limit true p.fit p.le⟩
  intro xs
  obtain ⟨t,run,eq⟩ := execute p xs
  exact ⟨t.result, machine a ⟨t,run,rfl⟩, eq⟩

end Bits
end Kuno.Subset
