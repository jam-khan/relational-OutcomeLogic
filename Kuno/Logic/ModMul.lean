import Kuno.Logic.Draw
import Kuno.Logic.Trial
import Kuno.Lang.Programs

/-!
# Replace remainder rejection with multiply-high rejection

Each paired trial either retries on both sides or returns the same integer.
The finite proof couples unread suffixes. The fresh proof couples only the
next words. The public result includes the cursor and the Restart checkpoint.
-/

namespace Kuno.Logic.ModMul
open Lang Lang.Programs RelOL RelOL.Prob
open Expr (slot)
local macro:max "i%" n:num : term => `(⟨$n, by decide⟩)
local macro:max "v%" n:num : term => `(Expr.slot i%$n)

private abbrev S (w : ℕ) := State w drawSig
private abbrev U (w : ℕ) := Fin (2 ^ w)
variable {w n : ℕ}

/-- The caller supplies a positive bound and the size of the incomplete prefix. -/
structure Valid (s : Store w drawSig) : Prop where
  live : s.control = .running
  pos : 0 < s.slot[0].toNat
  threshold : s.slot[1].toNat = 2 ^ w % s.slot[0].toNat

/-- All capacities and fresh draws, with the entire exit record observable. -/
def contract (w : ℕ) := Contract.buffered (w := w) id (fun s _ => Valid s)

private def paired (n : ℕ) (i j : U w) : Prop :=
  modTrial (2 ^ w) n i.val = trial (2 ^ w) n j.val

private structure Ready (n : ℕ) (s t : S w) : Prop where
  left : Valid s.store
  right : Valid t.store
  lval : s.store.slot[0].toNat = n
  rval : t.store.slot[0].toNat = n
  cursor : s.cursor = t.cursor
  mem : s.store.mem = t.store.mem
  tapes : List.Forall₂ (paired n) s.tape t.tape

private def word : Stmt w drawSig := .read i%2 "Restart" []
private def mulOp : Op w drawSig := .mulWide i%2 i%3 v%2 v%0
private def remOp : Op w drawSig := .divRem i%3 i%2 v%2 v%0
private def ret : Op w drawSig := .ret "Sample" [v%2]
private def low : Test w drawSig := .lt v%2 v%1
private def reject : Test w drawSig := .lt v%3 v%1

private def finish (s t : S w) : Prop :=
  ((s.perform remOp).perform ret).result = (t.perform ret).result

private def progress (n : ℕ) (s t : S w) : Prop :=
  (low.guard s ↔ reject.guard t) ∧ (low.guard s → Ready n s t) ∧ (¬ low.guard s → finish s t)

private theorem filled {s t : S w} (h : Ready n s t) {i j : U w} (ij : paired n i j) :
    progress n (s.fill i%2 i) ((t.fill i%2 j).perform mulOp) := by
  have l : low.guard (s.fill i%2 i) ↔ i.val < 2 ^ w % n := by
    simp [low, Test.guard, Test.holds, Test.eval, Expr.eval, State.active, State.fill,
      Store.put, h.left.live, BitVec.ult_iff_lt, BitVec.lt_def, h.left.threshold, h.lval]
  have r : reject.guard ((t.fill i%2 j).perform mulOp) ↔ j.val * n % 2 ^ w < 2 ^ w % n := by
    simp [reject, Test.guard, Test.holds, Test.eval, Expr.eval, State.active, State.fill,
      State.perform, mulOp, Op.eval, Store.put, h.right.live, BitVec.ult_iff_lt, BitVec.lt_def,
      h.right.threshold, h.rval]
  unfold paired modTrial trial at ij
  rw [progress, l, r]
  split at ij <;> split at ij
  · refine ⟨by tauto, fun _ => ?_, fun h => (h (by assumption)).elim⟩
    have hn : 0 < n := h.lval ▸ h.left.pos
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [State.fill, State.perform, State.active, mulOp, Op.eval, Store.put,
        h.left.live, h.right.live, hn, h.left.threshold, h.right.threshold,
        h.lval, h.rval, h.cursor, h.mem, h.tapes]
  · contradiction
  · contradiction
  · refine ⟨by tauto, fun h => (by contradiction), fun _ => ?_⟩
    have nz : s.store.slot[0] ≠ 0#w := by
      intro eq
      have := h.left.pos
      simp [eq] at this
    have rem : BitVec.ofFin i % s.store.slot[0] = BitVec.ofNat w (j.val * n / 2 ^ w) := by
      rw [BitVec.toNat_eq]
      simp only [BitVec.toNat_umod, BitVec.toNat_ofFin, h.lval, BitVec.toNat_ofNat,
        ← Option.some.inj ij, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) i.isLt)]
    simp [finish, ret, mulOp, remOp, State.fill, State.perform, State.active, State.result,
      Op.eval, Store.put, Expr.eval, h.left.live, h.right.live, h.cursor, h.mem, h.rval, nz, rem]

private theorem attempt (p : Policy) (hn : 0 < n) :
    Align p (Ready n) (word (w := w)) (.seq word (.op mulOp)) (progress n) := by
  cases p with
  | tape =>
    apply Align.update (Update.read _ _ _) (Update.seq (Update.read _ _ _) (Update.op _))
    intro s t h
    have tapes := h.tapes
    generalize hs : s.tape = xs, ht : t.tape = ys at tapes
    cases tapes with
    | nil =>
      simp [progress, finish, State.read, State.perform, State.active, State.result,
        h.left.live, h.right.live, hs, ht, low, reject, Test.guard, Test.holds, h.cursor, h.mem]
    | @cons i j xs ys ij tail =>
      have next : Ready n { s with tape := xs } { t with tape := ys } :=
        { h with tapes := tail }
      have left : s.active = true := by simp [State.active, h.left.live]
      have right : t.active = true := by simp [State.active, h.right.live]
      simp only [State.read, left, right, hs, ht, ite_true]
      exact filled next ij
  | fresh =>
    apply Generic.Executes.coupling (read_exec _ _ _) (read_update _ _ _ (Update.op _))
    intro s t h
    have left : s.active = true := by simp [State.active, h.left.live]
    have right : t.active = true := by simp [State.active, h.right.live]
    rw [ite_eq_left left, ite_eq_left right]
    exact (trial_pair (by positivity : 0 < 2 ^ w) hn).pushforward _ _ fun _ _ ij => filled h ij

variable [NeZero w]

private theorem aligned (p : Policy) (hn : 0 < n) :
    Align p (Ready n) (Programs.mod w).body (Programs.mul w).body
      (fun s t => s.result = t.result) :=
  Align.seq (Align.retry (l := low) (r := reject) (S := finish) (attempt p hn))
    (Align.update (Update.seq (Update.op remOp) (Update.op ret)) (Update.op ret)
      (fun _ _ h => h))

/-- The two checked entries agree even on exhausted calls and on the
distribution of the exact number of words consumed. -/
theorem proof : Proves (contract w) (Programs.mod w).body (Programs.mul w).body := by
  intro s u ok
  have valid : Valid s := by
    cases u with
    | replay => exact False.elim ok
    | finite => exact ok
    | fresh =>
      obtain ⟨_, k, good⟩ := ok
      exact good k le_rfl
  refine Claim.of_align ?_ (aligned (policy u) valid.pos) (fun _ _ h => h)
  cases u with
  | replay => exact False.elim ok
  | finite =>
    apply inputs_iid (trial_pair (by positivity : 0 < 2 ^ w) valid.pos)
    exact fun _ _ h => ⟨valid, valid, rfl, rfl, rfl, rfl, h⟩
  | fresh => exact Coupled.pure ⟨valid, valid, rfl, rfl, rfl, rfl, .nil⟩

/-- The full exit law agrees, including fields that a projection might hide. -/
theorem law (s : Store w drawSig) (u : Supply w) (ok : (contract w).allowed s u) :
    u.law (Programs.mod w).body s = u.law (Programs.mul w).body s :=
  coupled_eq_iff.mp ((proof s u ok).sound)

omit [NeZero w] in
/-- Finite rejection cannot diverge. At an active back edge a nonempty
tape shrinks, and an empty read forces the Restart exit. -/
private theorem retry_total (s : S w) :
    ∃ t, Exec (.loop reject (.seq word (.op mulOp))) s t := by
  by_cases again : reject.holds s = true
  · have active : s.active = true := (Bool.and_eq_true_iff.mp again).1
    let next := (s.read i%2 "Restart" []).perform mulOp
    have step : Exec (.seq word (.op mulOp)) s next := .seq (.read ..) (.op ..)
    cases tape : s.tape with
    | nil =>
      exact ⟨next, .step again step (.stop (by
        simp only [next, State.read, active, tape, ite_true]
        simp [State.perform, Test.holds, State.active]))⟩
    | cons x xs =>
      have shorter : next.tape.length < s.tape.length := by
        simp only [next, State.read, active, tape, ite_true, State.perform]
        split <;> simp
      obtain ⟨t, run⟩ := retry_total next
      exact ⟨t, .step again step run⟩
  · exact ⟨s, .stop (Bool.eq_false_iff.mpr again)⟩
termination_by s.tape.length

/-- The compiler's target-tape totality obligation for this rewrite. -/
theorem target_total (s : S w) : ∃ t, Exec (Programs.mul w).body s t := by
  obtain ⟨t, run⟩ := retry_total ((s.read i%2 "Restart" []).perform mulOp)
  exact ⟨_, .seq (.seq (.seq (.read ..) (.op ..)) run) (.op ..)⟩

end Kuno.Logic.ModMul
