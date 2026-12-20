import Kuno.Lang.ShuffleStep

/-! Loop equivalence, including the checkpoint and all committed writes. -/

namespace Kuno.Shuffle
open Lang Lang.Programs
open Expr (lit)
local macro:max "i%" n:num : term => `(⟨$n, by decide +revert⟩)
local macro:max "v%" n:num : term => `(Expr.slot i%$n)

def entry (fast : Bool) : Entry 64 gccShuffleSig := if fast then Tuned.mulShuffle else gccShuffle

private def more : Test 64 gccShuffleSig := .lt v%0 (.len i%0)
private def even : Test 64 gccShuffleSig :=
  .both (.lt (.len i%0) (lit 4294967296))
    (.eq (.mask (.sub (.len i%0) v%0) (lit 1)) (lit 0))
private def single : Test 64 gccShuffleSig := .both more (.neg even)

private def program (fast : Bool) : Cmd :=
  let finish := done "Complete" [] (g := gccShuffleSig) (w := 64)
  if fast then
    .seq (.loop single (turnCode true false)) (.seq (.loop more (turnCode true true)) finish)
  else
    .seq (.loop more (.branch even (turnCode false true) (turnCode false false))) finish

private theorem program_eq (fast : Bool) : (entry fast).body = program fast := by
  cases fast <;> rfl

variable {s : Stage} {t u z : S}

private theorem guard_more (ok : Ready s t) (fit : s.a.size < M) :
    more.holds t = true ↔ s.i < s.a.size := by
  have row : t.store.mem[0] = s.a := by rw [ok.mem]; rfl
  simp [more, Test.holds, State.active, ok.live, Test.eval, Expr.eval, BitVec.ult_iff_lt,
    BitVec.lt_def, ok.idx, row, Nat.mod_eq_of_lt fit]

private theorem guard_even (ok : Ready s t) (fit : s.a.size < M) (lt : s.i < s.a.size) :
    even.holds t = paired s.i s.a.size := by
  have row : t.store.mem[0] = s.a := by rw [ok.mem]; rfl
  have le : t.store.slot[0] ≤ BitVec.ofNat 64 s.a.size := by
    rw [BitVec.le_def, ok.idx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
    exact lt.le
  apply Bool.eq_iff_iff.mpr
  simp [even, Test.holds, Test.eval, Expr.eval, State.active, ok.live, row, ok.idx,
    BitVec.ult_iff_lt, BitVec.lt_def, BitVec.toNat_eq, BitVec.toNat_and, BitVec.toNat_sub_of_le le,
    Nat.mod_eq_of_lt fit, paired, Nat.and_one_is_mod]

private theorem single_guard (t : S) :
    single.holds t = (more.holds t && !even.holds t) := by
  simp only [single, Test.holds, Test.eval]
  cases t.active <;> simp

private theorem prepend (fast p : Bool) (lt : more.holds t = true) (hp : even.holds t = p)
    (first : Exec (turnCode fast p) t u) (rest : Exec (program fast) u z)
    (stable : p → single.holds u = false) : Exec (program fast) t z := by
  cases fast with
  | false =>
    change Exec (.seq (.loop more _) _) u z at rest
    cases rest with
    | seq loop last =>
      refine .seq (.step lt ?_ loop) last
      cases p
      · exact .no hp first
      · exact .yes hp first
  | true =>
    change Exec (.seq (.loop single _) (.seq (.loop more _) _)) u z at rest
    cases rest with
    | seq singles pairs =>
      cases p with
      | false => exact .seq (.step (by rw [single_guard,lt,hp]; rfl) first singles) pairs
      | true =>
        have same := singles.deterministic (.stop (stable rfl))
        subst_vars
        cases pairs with
        | seq loop last =>
          exact .seq (.stop (by rw [single_guard,lt,hp]; rfl)) (.seq (.step lt first loop) last)

private theorem leave (fast : Bool) (ok : Ready s t) (fit : s.a.size < M)
    (stop : s.a.size ≤ s.i) :
    ∃ z, Exec (program fast) t z ∧ z.result = target true s t := by
  have off := Bool.eq_false_iff.mpr (mt (guard_more ok fit).mp (not_lt.mpr stop))
  refine ⟨t.perform (.ret "Complete" []), ?_, ?_⟩
  · cases fast
    · exact .seq (.stop off) (.op ..)
    · exact .seq (.stop (by rw [single_guard,off]; rfl)) (.seq (.stop off) (.op ..))
  · simp [State.perform, State.active, State.result, Op.eval, ok.live, ok.mem, target,
      stopped true s _ stop, reply, not_lt.mpr stop]

private theorem loop (fast : Bool) {s : Stage} {t : S} (ok : Ready s t) (fit : s.a.size < M) :
    ∃ z, Exec (program fast) t z ∧ z.result = target true s t := by
  by_cases lt : s.i < s.a.size
  · obtain ⟨u,first,out⟩ := turn (duo := true) (p := paired s.i s.a.size) fast ⟨lt,fit,by simp⟩ ok
    have beginStep {z : S} := prepend (z := z) fast _ ((guard_more ok fit).mpr lt)
      (guard_even ok fit lt) first
    rcases out with ⟨off,eq⟩ | ⟨r,next,short,eq⟩
    · exact ⟨u, beginStep (inert _ off) (fun _ => by simp [Test.holds,off]), eq⟩
    · have good : (s.draw (paired s.i s.a.size) r).a.size < M := by simpa
      obtain ⟨z,run,hz⟩ := loop fast next good
      refine ⟨z,beginStep run ?_,hz.trans eq⟩
      intro yes
      rw [single_guard]
      rw [yes] at next good
      by_cases cont : more.holds u = true
      · rw [guard_even next good ((guard_more next good).mp cont)]
        have hh : paired (s.i+2) s.a.size := by
          simp only [paired, decide_eq_true_eq] at yes ⊢
          omega
        simp [Stage.draw, hh]
      · simp [cont]
  · exact leave fast ok fit (not_lt.mp lt)
termination_by t.tape.length

/-- Both shuffle bodies realize the same total transition on arbitrary tapes.
Only the position and the mutable row buffer are inputs to a resumed call. -/
theorem execute (fast : Bool) (fit : s.a.size < M) (idx : s.i < M) (xs : Tape 64) :
    ∃ z, Exec (entry fast).body { store := input s, tape := xs } z ∧
      z.result = answer s xs := by
  have ok : Ready s {store := input s, tape := xs} := by
    refine ⟨rfl,rfl,?_⟩
    exact Nat.mod_eq_of_lt idx
  obtain ⟨z,run,eq⟩ := loop fast ok fit
  rw [program_eq]
  exact ⟨z,run,by simpa [target,answer,outcome] using eq⟩

/-- Forward Fisher–Yates with one bounded draw per swap and the same
resumable interface as the paired entries. -/
def singleShuffle : Entry 64 gccShuffleSig where
  body := .seq (.loop more (turnCode false false)) (done "Complete" [])
  checked := by rfl

private theorem lone {s : Stage} {t : S} (ok : Ready s t) (fit : s.a.size < M) :
    ∃ z, Exec singleShuffle.body t z ∧ z.result = target false s t := by
  by_cases lt : s.i < s.a.size
  · obtain ⟨u,first,out⟩ := turn (duo := false) (p := false) false ⟨lt,fit,rfl⟩ ok
    have beginStep {z : S} (tail : Exec singleShuffle.body u z) : Exec singleShuffle.body t z := by
      change Exec (.seq (.loop more _) _) u z at tail
      cases tail with
      | seq rest last => exact .seq (.step ((guard_more ok fit).mpr lt) first rest) last
    rcases out with ⟨off,eq⟩ | ⟨r,next,short,eq⟩
    · exact ⟨u,beginStep (inert _ off),eq⟩
    · obtain ⟨z,run,hz⟩ := lone next (by simpa)
      exact ⟨z,beginStep run,hz.trans eq⟩
  · have off := Bool.eq_false_iff.mpr (mt (guard_more ok fit).mp lt)
    refine ⟨t.perform (.ret "Complete" []), .seq (.stop off) (.op ..), ?_⟩
    simp [State.perform, State.active, State.result, Op.eval, ok.live, ok.mem, target,
      stopped false s _ (not_lt.mp lt), reply, lt]
termination_by t.tape.length

def kernel (duo fast : Bool) : Entry 64 gccShuffleSig :=
  if duo then entry fast else singleShuffle

theorem runs (duo fast : Bool) (fit : s.a.size < M) (idx : s.i < M) (xs : Tape 64) :
    ∃ z, Exec (kernel duo fast).body { store := input s, tape := xs } z ∧
      z.result = outcome duo s xs := by
  cases duo
  · have ok : Ready s {store := input s, tape := xs} :=
      ⟨rfl,rfl,Nat.mod_eq_of_lt idx⟩
    obtain ⟨z,run,eq⟩ := lone ok fit
    exact ⟨z,run,by simpa [target,outcome] using eq⟩
  · exact execute fast fit idx xs


end Kuno.Shuffle
