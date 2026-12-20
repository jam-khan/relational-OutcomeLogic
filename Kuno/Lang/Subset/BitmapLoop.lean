import Kuno.Lang.Subset.BitmapCommit
import Kuno.Lang.Subset.Loop

/-! Forgetting the private suffix recovers the scan implementation on
every finite tape. No restrictions on the old contents of the k slots. -/

namespace Kuno.Subset.Bits
open Lang Lang.Programs
open Expr (lit)
local macro:max "i%" n:num : term => `(⟨$n, by decide⟩)
local macro:max "v%" n:num : term => `(Expr.slot i%$n)

variable {s : Stage} {t u z : S} {n r j : ℕ} {b w : Data} {v : Word 64}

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
  simp [invalid, Test.holds, Test.eval, State.active, ok.live, BitVec.ult_iff_lt, BitVec.lt_def,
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
