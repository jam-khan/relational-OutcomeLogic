import Kuno.Samplers.Programs
import Kuno.Scheduling.Word

/-! # Optimizing bounded integer programs -/

/-!
## Replacing modulo rejection

Each paired trial either retries on both sides or returns the same integer.
The finite proof couples unread suffixes. The fresh proof couples only the
next words. The public result includes the cursor and the Restart checkpoint.
-/

namespace Kuno.Logic.ModMul
open Lang Lang.Programs RelOL RelOL.Prob
open Expr (slot)
open scoped Kuno.Lang.Slots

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

/-!
## Eliminating rank division on each tape

Compare a product-rank draw followed by division with the two successive
wide products. The simulation includes every retry, even the attempt that
discovers that the tape is empty.
-/

namespace Kuno.Lang.Programs.Pair

open RelOL RelOL.Prob
open Expr (slot)
open scoped Kuno.Lang.Slots

private abbrev S (w : ℕ) := State w pairSig

variable {w : ℕ} {a b : ℕ}

private def advance (fast : Bool) (s : S w) : S w :=
  let t := s.read i%3 "PairStart" []
  if fast then (t.perform (.mulWide i%3 i%4 v%3 v%0)).perform (.mulWide i%5 i%4 v%4 v%1)
  else t.perform (.mulWide i%3 i%4 v%3 v%6)

private def emit (fast : Bool) (s : S w) : S w :=
  let t := if fast then s else s.perform (.divRem i%3 i%5 v%3 v%1)
  t.perform (.ret "Pair" [v%3, v%5])

private theorem exec_attempt (fast : Bool) (s : S w) : Exec (attempt fast) s (advance fast s) := by
  cases fast
  · exact .seq (.read ..) (.op ..)
  · exact .seq (.read ..) (.seq (.op ..) (.op ..))

private theorem last (fast : Bool) (s : S w) (h : reject.holds (advance fast s) = false) :
    Exec (retry fast) s (emit fast (advance fast s)) := by
  refine .seq (.seq (exec_attempt fast s) (.stop h)) ?_
  cases fast
  · exact .seq (.op ..) (.op ..)
  · exact .op ..

private theorem more (fast : Bool) (s t : S w) (h : reject.holds (advance fast s) = true)
    (tail : Exec (retry fast) (advance fast s) t) : Exec (retry fast) s t := by
  change Exec (.seq (.seq _ _) _) _ _ at tail
  cases tail with
  | seq first rest =>
    cases first with
    | seq body loop => exact .seq (.seq (exec_attempt fast s) (.step h body loop)) rest

private structure Ready (a b : ℕ) (s : S w) : Prop where
  live : s.store.control = .running
  left : s.store.slot[0].toNat = a
  right : s.store.slot[1].toNat = b
  cut : s.store.slot[2].toNat = 2 ^ w % (a * b)
  product : s.store.slot[6].toNat = a * b

private def decision (fast : Bool) (t : S w) : Option (ℕ × ℕ) :=
  if reject.holds t then none
  else
    let x := t.store.slot[3].toNat
    let y := t.store.slot[5].toNat
    let n := t.store.slot[1].toNat
    if fast then some (x,y) else some (x/n, x%n)

private theorem next (fast : Bool) (s : S w) (hs : Ready a b s)
    (x : Fin (2 ^ w)) (xs : Tape w) (he : s.tape = x :: xs) :
    Ready a b (advance fast s) ∧ (advance fast s).cursor = s.cursor + 1 ∧
      (advance fast s).tape = xs ∧ (advance fast s).store.mem = s.store.mem := by
  cases fast <;> refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp [advance, State.read, State.fill, State.perform, State.active, Op.eval, Store.put,
      he, hs.live, hs.left, hs.right, hs.cut, hs.product]

private theorem advance_decision (fast : Bool) (s : S w) (hs : Ready a b s)
    (ha : 0 < a) (hb : 0 < b) (x : Fin (2 ^ w)) (xs : Tape w) (he : s.tape = x :: xs) :
    decision fast (advance fast s) =
      (trial (2 ^ w) (a * b) x.val).map (fun r => (r / b, r % b)) := by
  have fit : a * b < 2 ^ w := hs.product ▸ s.store.slot[6].isLt
  have lt₁ : a < 2 ^ w := hs.left ▸ s.store.slot[0].isLt
  have lt₂ : b < 2 ^ w := hs.right ▸ s.store.slot[1].isLt
  have hM : 0 < 2 ^ w := by positivity
  have h₁ := Nat.mod_eq_of_lt ((high_lt x.isLt ha).trans lt₁)
  have h₂ := Nat.mod_eq_of_lt ((high_lt (Nat.mod_lt (x.val * a) hM) hb).trans lt₂)
  have h₃ := Nat.mod_eq_of_lt ((high_lt x.isLt (Nat.mul_pos ha hb)).trans fit)
  cases fast with
  | false =>
    simp [decision, advance, State.read, State.fill, State.perform, State.active, Op.eval,
      Store.put, reject, Test.holds, Test.eval, Expr.eval, he, hs.live, hs.cut, hs.product,
      hs.right, BitVec.ult_iff_lt, BitVec.lt_def, h₃, trial]
    split <;> rfl
  | true =>
    rw [← batch_trial hM hb]
    simp [decision, advance, State.read, State.fill, State.perform, State.active, Op.eval,
      Store.put, reject, Test.holds, Test.eval, Expr.eval, he, hs.live, hs.cut, hs.left,
      hs.right, BitVec.ult_iff_lt, BitVec.lt_def, h₁, h₂, batchTrial]

def tag (w : ℕ) : Option (ℕ × ℕ) → Control w
  | none => .need "PairStart" []
  | some (i,j) => .done "Pair" [BitVec.ofNat w i, BitVec.ofNat w j]

private theorem finished (fast : Bool) (s : S w) (hs : Ready a b s) (hb : 0 < b)
    (h : reject.holds s = false) :
    (emit fast s).result = ⟨tag w (decision fast s), s.store.mem.toArray, s.cursor⟩ := by
  have hn : s.store.slot[1] ≠ 0#w := by
    intro he
    have := hs.right
    simp [he] at this
    omega
  have div : ∀ x y : Word w, x / y = BitVec.ofNat w (x.toNat / y.toNat) := by
    intro x y
    rw [BitVec.toNat_eq]
    simp [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)]
  have rem : ∀ x y : Word w, x % y = BitVec.ofNat w (x.toNat % y.toNat) := by
    intro x y
    rw [BitVec.toNat_eq]
    simp [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) x.isLt)]
  cases fast <;> simp [emit, State.perform, State.result, State.active, Op.eval, Expr.eval,
    Store.put, decision, hs.live, hn, h, tag, div, rem]

private def prepare (s : S w) : S w :=
  (s.perform (.mulWide i%3 i%6 v%0 v%1)).perform (.divRem i%3 i%2 (.sub (.lit 0) v%6) v%6)

private theorem prepared (s : S w) (hs : s.store.control = .running)
    (ha : s.store.slot[0].toNat = a) (hb : s.store.slot[1].toNat = b)
    (pos : 0 < a * b) (fit : a * b < 2 ^ w) :
    Ready a b (prepare s) ∧ (prepare s).cursor = s.cursor ∧
      (prepare s).tape = s.tape ∧ (prepare s).store.mem = s.store.mem := by
  have hn : BitVec.ofNat w (a * b) ≠ 0#w := by
    rw [Ne, BitVec.toNat_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
    exact pos.ne'
  have cut : (2 ^ w - a * b) % 2 ^ w % (a * b) = 2 ^ w % (a * b) := by
    rw [Nat.mod_eq_of_lt (show 2 ^ w - a * b < 2 ^ w by omega)]
    have he := Nat.add_mod_right (2 ^ w - a * b) (a * b)
    rw [Nat.sub_add_cancel fit.le] at he
    exact he.symm
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp [prepare, State.perform, State.active, Op.eval, Expr.eval, Store.put, hs, ha, hb, hn,
      Nat.mod_eq_of_lt fit, cut]

/-- Decode an accepted rank and retain the cursor even on exhaustion. -/
def answer (b : ℕ) (s : State w pairSig) (r : Answer) : Result w :=
  ⟨tag w (r.1.map (fun v => (v / b, v % b))), s.store.mem.toArray, r.2⟩

private theorem retries (fast : Bool) (ha : 0 < a) (hb : 0 < b) (s : S w)
    (hs : Ready a b s) : ∃ t, Exec (retry fast) s t ∧
      t.result = answer b s (scan (a * b) s.cursor s.tape) := by
  generalize he : s.tape = xs
  induction xs generalizing s with
  | nil =>
    have hh : reject.holds (advance fast s) = false := by
      cases fast <;>
        simp [advance, State.read, State.perform, State.active, hs.live, he, Test.holds]
    refine ⟨_, last fast s hh, ?_⟩
    cases fast <;> simp [emit, advance, State.read, State.perform, State.active, hs.live, he,
      State.result, answer, scan, tag]
  | cons x xs ih =>
    obtain ⟨hr, hc, ht, hm⟩ := next fast s hs x xs he
    have hd := advance_decision fast s hs ha hb x xs he
    rw [scan]
    cases hg : reject.holds (advance fast s) with
    | true =>
      have miss : trial (2 ^ w) (a * b) x.val = none := by
        cases e : trial (2 ^ w) (a * b) x.val <;> simp [decision, hg, e] at hd ⊢
      obtain ⟨u, hu, eq⟩ := ih _ hr ht
      refine ⟨u, more fast s u hg hu, ?_⟩
      simp only [eq, answer, hm, hc, miss]
    | false =>
      refine ⟨_, last fast s hg, ?_⟩
      rw [finished fast _ hr hb hg, hc, hm, hd]
      cases e : trial (2 ^ w) (a * b) x.val with
      | none =>
        cases fast <;> simp [decision, hg, e] at hd
      | some r => rfl

/-- Input slot 0 holds the first bound and slot 1 the second. -/
structure Valid (s : Store w pairSig) : Prop where
  live : s.control = .running
  left : 0 < s.slot[0].toNat
  right : 0 < s.slot[1].toNat
  fit : s.slot[0].toNat * s.slot[1].toNat < 2 ^ w

/-- Both source entries implement a product-bound scan with the same cursor. -/
theorem scan_spec (fast : Bool) (s : State w pairSig) (h : Valid s.store) :
    ∃ t, Exec (body fast) s t ∧ t.result = answer s.store.slot[1].toNat s
      (scan (s.store.slot[0].toNat * s.store.slot[1].toNat) s.cursor s.tape) := by
  obtain ⟨hr, hc, ht, hm⟩ :=
    prepared s h.live rfl rfl (Nat.mul_pos h.left h.right) h.fit
  obtain ⟨t, he, eq⟩ := retries fast h.left h.right _ hr
  refine ⟨t, .seq (.op ..) (.seq (.op ..) he), ?_⟩
  simp only [eq, answer, hc, ht, hm]

variable [NeZero w]

/-- Division may be eliminated even when the caller observes input exhaustion. -/
theorem rank_fused (s : State w pairSig) (h : Valid s.store) :
    ∃ t u, Exec (rank w).body s t ∧ Exec (fused w).body s u ∧ t.result = u.result := by
  obtain ⟨t, ht, et⟩ := scan_spec false s h
  obtain ⟨u, hu, eu⟩ := scan_spec true s h
  exact ⟨t, u, ht, hu, et.trans eu.symm⟩

/-- All three supply policies preserve the joint result, including the cursor. -/
theorem law_rank_fused (s : Store w pairSig) (h : Valid s) (u : Supply w) :
    u.law (rank w).body s = u.law (fused w).body s := by
  apply u.eq_of_replay (by rw [h.live]; rfl)
  intro xs
  obtain ⟨t, v, ht, hv, eq⟩ := rank_fused { store := s, tape := xs } h
  rw [Supply.law, Supply.law, ht.tape_sem, hv.tape_sem, pushforward_pure, pushforward_pure, eq]

theorem finite_rank_fused (s : Store w pairSig) (h : Valid s) (k : ℕ) :
    finiteLaw (rank w).body s k = finiteLaw (fused w).body s k :=
  law_rank_fused s h (.finite k)

theorem fresh_rank_fused (s : Store w pairSig) (h : Valid s) :
    freshLaw (rank w).body s = freshLaw (fused w).body s :=
  law_rank_fused s h .fresh

end Kuno.Lang.Programs.Pair

/-! ## Decoded pairs -/

namespace Kuno.Compiler
open Lang Lang.Programs RelOL RelOL.Prob

/-- Removing the rank division preserves the entire decoded machine result.
The two compilations need not share a layout or use equal workspaces. -/
theorem rank_fused (s : Store 64 pairSig) (h : Pair.Valid s) :
    ∃ out : Tape 64 → Result 64,
      (∀ xs, Implements (rank 64) { store := s, tape := xs } (out xs) ∧
             Implements (fused 64) { store := s, tape := xs } (out xs)) ∧
      ∀ k, finiteLaw (rank 64).body s k = pushforward out (iid (uniform (2 ^ 64)) k) ∧
           finiteLaw (fused 64).body s k = pushforward out (iid (uniform (2 ^ 64)) k) := by
  have fit : TagsFit pairSig := by unfold TagsFit; decide
  choose t u ht hu eq using fun xs => Pair.rank_fused { store := s, tape := xs } h
  let out := fun xs => (t xs).result
  obtain ⟨lr, mr⟩ := finite_correct (rank 64) fit s out (fun xs => ⟨_, ht xs, rfl⟩)
  obtain ⟨lf, mf⟩ := finite_correct (fused 64) fit s out (fun xs => ⟨_, hu xs, (eq xs).symm⟩)
  exact ⟨out, fun xs => ⟨mr xs, mf xs⟩, fun k => ⟨lr k, lf k⟩⟩

end Kuno.Compiler

/-! ## Scheduling the replacements -/

namespace Kuno.Schedule
open Lang Lang.Programs RelOL RelOL.Prob

/-- Swap the bounded-integer trial under iid input at any capacity. -/
def modMultiply : Rule (Programs.mod 64) id (fun s _ => Logic.ModMul.Valid s) :=
  Rule.ofProof (Programs.mod 64) (Programs.mul 64) Logic.ModMul.proof

/-- For every scheduled multiply-high entry, its exact machine answers
have the original modulo entry's joint law at every iid tape length. -/
theorem modMultiply_compiled (a : Artifact (Programs.mul 64))
    (s : Store 64 drawSig) (h : Logic.ModMul.Valid s) :
    ∃ out : Tape 64 → Result 64,
      (∀ k, finiteLaw (Programs.mod 64).body s k =
        pushforward out (iid (uniform (2 ^ 64)) k)) ∧
      ∀ xs, Compiler.Implements a.entry { store := s, tape := xs } (out xs) := by
  choose t run using fun xs => Logic.ModMul.target_total (w := 64) { store := s, tape := xs }
  let out := fun xs => (t xs).result
  have fit : Compiler.TagsFit drawSig := by unfold Compiler.TagsFit; decide
  have cert (k : ℕ) := (modMultiply.schedule a).compiled s k h fit out
    (fun xs => ⟨_, (a.same _ _).mp (run xs), rfl⟩)
  refine ⟨out, fun k => ?_, (cert 0).2⟩
  simpa only [pushforward, id_eq, Function.comp_apply, Weight.bind_pure] using (cert k).1

/-- This particular division elimination even preserves the observable cursor. -/
def rankDivision : Rule (rank 64) id (fun s _ => Pair.Valid s) :=
  Rule.ofEquivalent (rank 64) (fused 64) (I := ⟨fun s _ => Pair.Valid s, id⟩)
    fun s u ok => congrArg (pushforward id) (Pair.law_rank_fused s ok u)

end Kuno.Schedule
