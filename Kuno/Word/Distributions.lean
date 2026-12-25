import Kuno.Word.Execution
import Kuno.Core.Probability

/-! # Randomness supplies and observable results -/

/-!
## From executions to probability weights

The two policies differ only at a live read. Tape execution gives a point
weight at precisely the big-step result, or the zero weight on divergence.
-/

namespace Kuno.Lang

open RelOL RelOL.Prob
open scoped ENNReal

inductive Policy where
  | tape | fresh

noncomputable section

variable {w : Nat} {g : Shape}

def Test.guard (p : Test w g) (s : State w g) : Prop := p.holds s = true

/-- Only the fresh policy samples internally. Branches preserve the command
structure, so pRelOL rules can be applied before unfolding loop semantics. -/
def interpret (policy : Policy) : Stmt w g → Prob.Cmd (State w g)
  | .op a => .assign (fun s => s.perform a)
  | .read x k es =>
    match policy with
    | .tape => .assign (fun s => s.read x k es)
    | .fresh => .ite (fun s => s.active = true)
        (Prob.Cmd.draw (fun _ => uniform (2 ^ w)) (fun s => s.fill x)) .skip
  | .seq a b => .seq (interpret policy a) (interpret policy b)
  | .branch p c d => .ite p.guard (interpret policy c) (interpret policy d)
  | .loop p c => .while p.guard (interpret policy c)

theorem normalized (policy : Policy) (c : Stmt w g) : (interpret policy c).Normalized := by
  induction c with
  | op => exact Prob.Cmd.normalized_assign _
  | read =>
    cases policy with
    | tape => exact Prob.Cmd.normalized_assign _
    | fresh =>
      simp only [interpret, Prob.Cmd.Normalized, Prob.Cmd.normalized_draw]
      exact ⟨fun _ => uniform_prob (by positivity), trivial⟩
  | seq _ _ h₁ h₂ | branch _ _ _ h₁ h₂ => exact ⟨h₁, h₂⟩
  | loop _ _ h => exact h

theorem subprob (policy : Policy) (c : Stmt w g) (s : State w g) :
    Weight.IsSubprob (sem (interpret policy c) s) := sem_isSubprob (normalized policy c) s

variable {c : Stmt w g} {s t : State w g}

/-- On exit the whole suffix of the program is inert, even if it contains reads. -/
theorem sem_stopped (policy : Policy) (c : Stmt w g) (s : State w g) (h : s.active = false) :
    sem (interpret policy c) s = Weight.pure s := by
  induction c with
  | op a => simp [interpret, State.perform, h]
  | read =>
    cases policy with
    | tape => simp [interpret, State.read, h]
    | fresh =>
      rw [interpret, Generic.sem_ite_neg (by simp [h]), sem_skip]
  | seq _ _ ha hb => rw [interpret, sem_seq, ha, Weight.pure_bind, hb]
  | branch p _ _ _ hd =>
    rw [interpret, Generic.sem_ite_neg (by simp [Test.guard, Test.holds, h]), hd]
  | loop =>
    rw [interpret, sem_while_neg (by simp [Test.guard, Test.holds, h])]

theorem Exec.tape_sem (h : Exec c s t) : sem (interpret .tape c) s = Weight.pure t := by
  induction h with
  | op | read => rfl
  | seq _ _ h₁ h₂ => rw [interpret, sem_seq, h₁, Weight.pure_bind, h₂]
  | yes hp _ h => rw [interpret, Generic.sem_ite_pos (by exact hp), h]
  | no hp _ h =>
    rw [interpret, Generic.sem_ite_neg (by simp [Test.guard, hp]), h]
  | stop hp => rw [interpret, sem_while_neg (by simp [Test.guard, hp])]
  | step hp _ _ h₁ h₂ =>
    rw [interpret, sem_while_pos (by exact hp), semLift, h₁, Weight.pure_bind]
    exact h₂

private theorem eq_of_pure {a b : State w g} (h : (Weight.pure a : Weight _) b ≠ 0) : a = b := by
  by_contra e
  exact h (by simp [Weight.pure_apply, Ne.symm e])

theorem exec_of_tape_sem (h : sem (interpret .tape c) s t ≠ 0) : Exec c s t := by
  induction c generalizing s t with
  | op a =>
    rw [interpret, sem_assign] at h
    exact eq_of_pure h ▸ .op a s
  | read x k es =>
    rw [interpret, sem_assign] at h
    exact eq_of_pure h ▸ .read x k es s
  | seq a b ha hb =>
    rw [interpret, sem_seq] at h
    obtain ⟨_, hs, ht⟩ := Weight.exists_support_of_bind_ne_zero _ _ _ h
    exact .seq (ha hs) (hb ht)
  | branch p a b ha hb =>
    by_cases hp : p.guard s
    · rw [interpret, Generic.sem_ite_pos hp] at h
      exact .yes hp (ha h)
    · rw [interpret, Generic.sem_ite_neg hp] at h
      exact .no (Bool.eq_false_iff.mpr hp) (hb h)
  | loop p a ha =>
    change loopSem p.guard (sem (interpret .tape a)) s t ≠ 0 at h
    rw [loopSem, iSup_apply, Ne, ENNReal.iSup_eq_zero, not_forall] at h
    obtain ⟨n, hn⟩ := h
    induction n generalizing s with
    | zero => exact (hn rfl).elim
    | succ n ih =>
      by_cases hp : p.guard s
      · rw [loopIter_succ_pos hp] at hn
        obtain ⟨_, hs, ht⟩ := Weight.exists_support_of_bind_ne_zero _ _ _ hn
        exact .step hp (ha hs) (ih ht)
      · rw [loopIter_succ_neg hp] at hn
        exact eq_of_pure hn ▸ .stop (Bool.eq_false_iff.mpr hp)

/-- A finite input never turns exhaustion or an explicit fault into missing mass. -/
theorem tape_sem_iff : sem (interpret .tape c) s t ≠ 0 ↔ Exec c s t := by
  refine ⟨exec_of_tape_sem, fun h => ?_⟩
  simp [h.tape_sem, Weight.pure_apply]

theorem tape_diverges (h : ¬ ∃ t, Exec c s t) : sem (interpret .tape c) s = 0 := by
  funext t
  exact of_not_not fun hn => h ⟨t, exec_of_tape_sem hn⟩

end
/-!
## Finite tapes and unlimited refill

Average a continuation over the unread suffix. A live read removes one
independent word from that suffix. When the budget is zero the continuation
must discard requests, but still sees ordinary returns and faults. The
identity composes through sequencing and all approximants of a while loop.
-/

noncomputable section

variable {w : Nat} {g : Shape} {β : Type}

private abbrev Post (w : Nat) (g : Shape) (β : Type) := State w g → Weight β

private def Discards (f : Post w g β) : Prop :=
  ∀ s, s.store.control.needs = true → f s = 0

private def average (k : ℕ) (f : Post w g β) (s : State w g) : Weight β :=
  if s.cursor ≤ k then
    Weight.bind (iid (uniform (2 ^ w)) (k - s.cursor)) fun xs => f { s with tape := xs }
  else 0

private def after (policy : Policy) (c : Stmt w g) (f : Post w g β) : Post w g β :=
  fun s => Weight.bind (sem (interpret policy c) s) f

private theorem inactive {s : State w g} (h : s.store.control.needs = true) :
    s.active = false := by
  unfold State.active
  cases hc : s.store.control <;> simp [hc, Control.needs] at h ⊢

private theorem Discards.after_tape {f : Post w g β} (hf : Discards f) (c : Stmt w g) :
    Discards (after .tape c f) := by
  intro s h
  rw [after, sem_stopped .tape _ s (inactive h), Weight.pure_bind]
  exact hf s h

private theorem average_read (k : ℕ) (x : Slot g) (tag : String) (es : List (Expr w g))
    (f : Post w g β) (hf : Discards f) (s : State w g) :
    after .fresh (.read x tag es) (average k f) s =
      average k (after .tape (.read x tag es) f) s := by
  by_cases ha : s.active = true
  · have hs : ∀ xs, ({ s with tape := xs } : State w g).active = true := fun _ => ha
    unfold after
    simp only [interpret, sem_assign, Weight.pure_bind]
    rw [Generic.sem_ite_pos (by exact ha), Prob.Cmd.draw, sem_sample, bind_pushforward]
    simp only [average, State.fill]
    by_cases hk : s.cursor ≤ k
    · rw [ite_eq_left hk]
      by_cases hl : s.cursor + 1 ≤ k
      · rw [show k - s.cursor = k - (s.cursor + 1) + 1 by omega, iid, Weight.bind_assoc]
        simp only [bind_pushforward, State.read, hs, ite_true, State.fill]
        apply Weight.bind_congr_on_support
        intro u _
        exact ite_eq_left hl
      · rw [show k - s.cursor = 0 by omega, iid, Weight.pure_bind]
        simp only [State.read, hs, ite_true]
        rw [hf _ (by rfl)]
        refine Eq.trans ?_ (Weight.bind_zero (uniform (2 ^ w)))
        apply Weight.bind_congr_on_support
        intro u _
        exact ite_eq_right hl
    · rw [ite_eq_right hk]
      refine Eq.trans ?_ (Weight.bind_zero (uniform (2 ^ w)))
      apply Weight.bind_congr_on_support
      intro u _
      exact ite_eq_right (show ¬s.cursor + 1 ≤ k by omega)
  · have hs : ∀ xs, ({ s with tape := xs } : State w g).active = false :=
      fun _ => Bool.eq_false_iff.mpr ha
    simp only [after, sem_stopped .fresh _ s (Bool.eq_false_iff.mpr ha), average,
      sem_stopped .tape _ _ (hs _), Weight.pure_bind]

private theorem average_iSup (k : ℕ) (f : ℕ → Post w g β) (hf : Monotone f) (s : State w g) :
    average k (⨆ i, f i) s = ⨆ i, average k (f i) s := by
  simp only [average]
  by_cases hk : s.cursor ≤ k
  · simp only [ite_eq_left hk]
    let t := fun n (xs : Tape w) => f n { s with tape := xs }
    have ht : Monotone t := fun _ _ h _ => hf h _
    rw [← Weight.bind_iSup_right _ t ht]
    congr 1
    funext xs
    simp only [t, iSup_apply]
  · simp [hk]

private theorem average_congr {f h : Post w g β} {s : State w g} (k : ℕ)
    (e : ∀ xs, f { s with tape := xs } = h { s with tape := xs }) :
    average k f s = average k h s := by
  simp only [average, e]

private def Commutes (k : ℕ) (c : Stmt w g) (β : Type) : Prop :=
  ∀ (f : Post w g β), Discards f → ∀ s,
    after .fresh c (average k f) s = average k (after .tape c f) s

private def iter (p : Test w g) (c : Stmt w g) (a : Policy) (f : Post w g β) (n : ℕ) :
    Post w g β := fun s => Weight.bind (loopIter p.guard (sem (interpret a c)) n s) f

private theorem iter_mono (p : Test w g) (c : Stmt w g) (a : Policy) (f : Post w g β) :
    Monotone (iter p c a f) :=
  fun _ _ h s => Weight.bind_mono_left (loopIter_monotone _ _ h s) f

private theorem after_loop (p : Test w g) (c : Stmt w g) (a : Policy) (f : Post w g β) :
    after a (.loop p c) f = ⨆ n, iter p c a f n := by
  funext s
  change Weight.bind (loopSem p.guard (sem (interpret a c)) s) f = _
  rw [loopSem, Weight.bind_iSup_left _ (fun _ _ h => loopIter_monotone _ _ h s), iSup_apply]
  rfl

private theorem average_loop {k : ℕ} (p : Test w g) (c : Stmt w g) (hc : Commutes k c β) :
    Commutes k (.loop p c) β := by
  intro f hf s
  rw [after_loop, after_loop, average_iSup _ _ (iter_mono ..), iSup_apply]
  apply iSup_congr
  intro n
  induction n generalizing s with
  | zero =>
    simp only [iter, loopIter_zero, Weight.zero_bind, average]
    simp
  | succ n ih =>
    by_cases hp : p.guard s
    · have hdis : Discards (iter p c .tape f n) := by
        intro t ht
        cases n with
        | zero => simp [iter]
        | succ m =>
          have hn : ¬p.guard t := by simp [Test.guard, Test.holds, inactive ht]
          rw [iter, loopIter_succ_neg hn, Weight.pure_bind, hf t ht]
      rw [iter, loopIter_succ_pos hp, Weight.bind_assoc]
      change after .fresh c (iter p c .fresh (average k f) n) s = _
      rw [funext ih, hc _ hdis]
      apply average_congr
      intro xs
      have hh : p.guard { s with tape := xs } := hp
      conv => rhs; rw [iter, loopIter_succ_pos hh, Weight.bind_assoc]
      rfl
    · rw [iter, loopIter_succ_neg hp, Weight.pure_bind]
      apply average_congr
      intro xs
      have hh : ¬p.guard { s with tape := xs } := hp
      rw [iter, loopIter_succ_neg hh, Weight.pure_bind]

private theorem commutes (k : ℕ) (c : Stmt w g) (β : Type) : Commutes k c β := by
  induction c with
  | op a =>
    intro f _ s
    unfold after
    simp only [interpret, sem_assign, Weight.pure_bind]
    by_cases hs : s.active = true
    · have h : ∀ xs, ({ s with tape := xs } : State w g).active = true := fun _ => hs
      simp only [State.perform, hs, h, ite_true, average]
    · have h : ∀ xs, ({ s with tape := xs } : State w g).active ≠ true := fun _ => hs
      simp only [State.perform, ite_eq_right hs, average, ite_eq_right (h _)]
  | read x tag es => exact average_read k x tag es
  | seq a b ha hb =>
    intro f hf s
    unfold after
    simp only [interpret, sem_seq, Weight.bind_assoc]
    change after .fresh a (after .fresh b (average k f)) s =
      average k (after .tape a (after .tape b f)) s
    rw [funext (hb f hf), ha _ (hf.after_tape b)]
  | branch p a b ha hb =>
    intro f hf s
    by_cases hp : p.guard s
    · rw [after, interpret, Generic.sem_ite_pos hp]
      refine (ha f hf s).trans (average_congr k ?_)
      intro xs
      have hh : p.guard { s with tape := xs } := hp
      simp only [after, interpret, Generic.sem_ite_pos hh]
    · rw [after, interpret, Generic.sem_ite_neg hp]
      refine (hb f hf s).trans (average_congr k ?_)
      intro xs
      have hh : ¬p.guard { s with tape := xs } := hp
      simp only [after, interpret, Generic.sem_ite_neg hh]
  | loop p c hc => exact average_loop p c hc

/-- Execute on a finite iid input, retaining requests, cursor, faults and writes. -/
def finiteLaw (c : Stmt w g) (s : Store w g) (k : ℕ) : Weight (Result w) :=
  Weight.bind (iid (uniform (2 ^ w)) k) fun xs =>
    pushforward State.result (sem (interpret .tape c) { store := s, tape := xs })

/-- For a total finite-tape specification it suffices to prove a single
operational refinement. The input weights then give the full exit law. -/
theorem finiteLaw_of_exec (c : Stmt w g) (s : Store w g) (k : ℕ) (spec : Tape w → Result w)
    (h : ∀ xs, ∃ t, Exec c { store := s, tape := xs } t ∧ t.result = spec xs) :
    finiteLaw c s k = pushforward spec (iid (uniform (2 ^ w)) k) := by
  unfold finiteLaw pushforward
  apply Weight.bind_congr_on_support
  intro xs _
  obtain ⟨t, ht, he⟩ := h xs
  rw [ht.tape_sem, Weight.pure_bind, he]

/-- Each live read gets an independent word. The counter is still observable. -/
def freshLaw (c : Stmt w g) (s : Store w g) : Weight (Result w) :=
  pushforward State.result (sem (interpret .fresh c) { store := s })

private def keep (p : Result w → Prop) [DecidablePred p] (r : Result w) : Weight (Result w) :=
  if p r then Weight.pure r else 0

private theorem bind_keep (μ : Weight (Result w)) (p : Result w → Prop) [DecidablePred p] :
    Weight.bind μ (keep p) = Weight.restrict μ p := by
  funext r
  rw [Weight.bind_apply, tsum_eq_single r]
  · by_cases h : p r <;> simp [keep, h, Weight.pure_apply]
  · intro j hj
    by_cases h : p j <;> simp [keep, h, Weight.pure_apply, Ne.symm hj]

/-- Terminal finite outcomes are exactly the fresh outcomes that fit. This
holds even for nested loops and programs that lose mass by diverging. -/
theorem finite_completed (c : Stmt w g) (s : Store w g) (k : ℕ) :
    Weight.restrict (finiteLaw c s k) (fun r => r.control.needs = false) =
    Weight.restrict (freshLaw c s) (fun r => r.cursor ≤ k ∧ r.control.needs = false) := by
  let f : Post w g (Result w) :=
    fun t => keep (fun r => r.control.needs = false) t.result
  have hf : Discards f := by
    intro t ht
    simp [f, keep, State.result, ht]
  have av : average k f = fun t =>
      keep (fun r => r.cursor ≤ k ∧ r.control.needs = false) t.result := by
    funext t
    rw [average]
    by_cases ht : t.cursor ≤ k
    · rw [ite_eq_left ht]
      have h := iid_probability (uniform_prob (by positivity : 0 < 2 ^ w)) (k - t.cursor)
      refine (Weight.bind_const_of_isProbability _ h (f t)).trans ?_
      by_cases hn : t.store.control.needs = false <;> simp [f, keep, State.result, ht, hn]
    · simp [ht, keep, State.result]
  have e := commutes k c (Result w) f hf { store := s }
  rw [av, after, average, ite_eq_left (Nat.zero_le k), Nat.sub_zero] at e
  rw [← bind_keep, ← bind_keep, freshLaw, finiteLaw, Weight.bind_assoc, bind_pushforward]
  simp only [bind_pushforward]
  exact e.symm

/-- Beyond the recorded cursor, extra input cannot affect this probability. -/
theorem finite_exact (c : Stmt w g) (s : Store w g) (k : ℕ) (r : Result w)
    (h : r.control.needs = false) :
    finiteLaw c s k r = if r.cursor ≤ k then freshLaw c s r else 0 := by
  have e := congrFun (finite_completed c s k) r
  by_cases hk : r.cursor ≤ k <;> simpa [Weight.restrict, h, hk] using e

/-- Terminal masses only increase as the buffer grows. Request probabilities
themselves need not be monotone at a specific checkpoint. -/
theorem completed_mono (c : Stmt w g) (s : Store w g) :
    Monotone fun k => Weight.restrict (finiteLaw c s k) (fun r => r.control.needs = false) := by
  intro i j hij r
  dsimp only
  rw [finite_completed c s i, finite_completed c s j]
  unfold Weight.restrict
  split
  · next h => rw [ite_eq_left (And.intro (le_trans h.1 hij) h.2)]
  · exact zero_le

private theorem op_no_request (a : Op w g) (s : State w g)
    (hs : s.store.control.needs = false) : (s.perform a).store.control.needs = false := by
  rw [State.perform]
  split
  · cases a <;> simp only [Op.eval] <;> (repeat' split) <;>
      first | exact hs | rfl
  · exact hs

private theorem fresh_no_request (c : Stmt w g) (s : State w g)
    (hs : s.store.control.needs = false) (t : State w g)
    (ht : t ∈ Weight.support (sem (interpret .fresh c) s)) : t.store.control.needs = false := by
  induction c generalizing s t with
  | op a =>
    simp only [interpret, sem_assign, Weight.support_pure, Set.mem_singleton_iff] at ht
    exact ht.symm ▸ op_no_request a s hs
  | read x k es =>
    by_cases h : s.active = true
    · rw [interpret, Generic.sem_ite_pos (by exact h), Prob.Cmd.draw, sem_sample,
        pushforward, Weight.mem_support_bind_iff] at ht
      obtain ⟨i, _, hi⟩ := ht
      simp only [Weight.support_pure, Set.mem_singleton_iff] at hi
      subst t
      exact hs
    · rw [sem_stopped _ _ s (Bool.eq_false_iff.mpr h), Weight.support_pure,
        Set.mem_singleton_iff] at ht
      exact ht.symm ▸ hs
  | seq a b ha hb =>
    rw [interpret, sem_seq, Weight.mem_support_bind_iff] at ht
    obtain ⟨u, hu, hut⟩ := ht
    exact hb u (ha s hs u hu) t hut
  | branch p a b ha hb =>
    by_cases h : p.guard s
    · rw [interpret, Generic.sem_ite_pos h] at ht
      exact ha s hs t ht
    · rw [interpret, Generic.sem_ite_neg h] at ht
      exact hb s hs t ht
  | loop p a ha =>
    exact (loopSem_support_invariant p.guard (sem (interpret .fresh a))
      (fun u => u.store.control.needs = false) (fun u hu _ => ha u hu) s hs t ht).1

/-- Use a finite-tape implementation proof inside a larger fresh computation.
The continuation sees private slots and the absolute cursor. Missing input
defers that continuation until a longer tape completes the fragment. -/
theorem fresh_bind_of_exec (c : Stmt w g) (s : State w g)
    (live : s.store.control.needs = false) (f : Store w g → ℕ → Weight β)
    (spec : Tape w → Weight β)
    (run : ∀ xs, ∃ t, Exec c { s with tape := xs } t ∧
      (if t.store.control.needs then 0 else f t.store t.cursor) = spec xs) :
    Weight.bind (sem (interpret .fresh c) s) (fun t => f t.store t.cursor) =
      ⨆ k, Weight.bind (iid (uniform (2 ^ w)) k) spec := by
  let done : Post w g β := fun t => if t.store.control.needs then 0 else f t.store t.cursor
  have hd : Discards done := by intro t ht; simp [done, ht]
  let capped := fun (k : ℕ) (t : State w g) =>
    if t.cursor ≤ s.cursor + k then done t else 0
  have mono : Monotone capped := by
    intro i j hij t
    unfold capped
    split
    · rename_i h
      rw [ite_eq_left (h.trans (Nat.add_le_add_left hij _))]
    · exact zero_le
  have full : done = ⨆ k, capped k := by
    funext t
    rw [iSup_apply]
    apply le_antisymm
    · exact le_iSup_of_le t.cursor (by simp [capped])
    · exact iSup_le fun i => by unfold capped; split <;> simp
  have avg (k : ℕ) : average (s.cursor + k) done = capped k := by
    funext t
    simp only [average, capped]
    split
    · exact Weight.bind_const_of_isProbability _
        (iid_probability (uniform_prob (by positivity : 0 < 2 ^ w)) _) (done t)
    · rfl
  have eq : Weight.bind (sem (interpret .fresh c) s) (fun t => f t.store t.cursor) =
      Weight.bind (sem (interpret .fresh c) s) done := by
    apply Weight.bind_congr_on_support
    intro t ht
    simp only [done, fresh_no_request c s live t ht, Bool.false_eq_true, ↓reduceIte]
  rw [eq, full, Weight.bind_iSup_right _ _ mono]
  apply iSup_congr
  intro k
  have h := commutes (s.cursor + k) c β done hd s
  rw [avg, after, average, ite_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at h
  rw [h]
  apply Weight.bind_congr_on_support
  intro xs _
  obtain ⟨t, ht, out⟩ := run xs
  rw [after, ht.tape_sem, Weight.pure_bind]
  exact out

theorem fresh_never_needs (c : Stmt w g) (s : Store w g) (hs : s.control.needs = false)
    (r : Result w) (hr : r.control.needs = true) : freshLaw c s r = 0 := by
  by_contra h
  obtain ⟨u, hu, he⟩ := Weight.exists_support_of_bind_ne_zero
    (sem (interpret .fresh c) { store := s }) (fun t => Weight.pure t.result) r h
  simp only [Weight.support_pure, Set.mem_singleton_iff] at he
  subst r
  exact Bool.noConfusion ((fresh_no_request c _ hs u hu).symm.trans hr)

/-- Discard only requests. The increasing limit on terminal records is
the fresh law, including faults. No almost-sure termination premise is needed. -/
theorem fresh_eq_iSup (c : Stmt w g) (s : Store w g) (hs : s.control.needs = false) :
    freshLaw c s = ⨆ k, Weight.restrict (finiteLaw c s k) (fun r => r.control.needs = false) := by
  funext r
  rw [iSup_apply]
  cases h : r.control.needs with
  | true => simp [Weight.restrict, h, fresh_never_needs c s hs r h]
  | false =>
    simp only [Weight.restrict, h, ite_true, finite_exact c s _ r h]
    apply le_antisymm
    · exact le_iSup_of_le r.cursor (by simp)
    · apply iSup_le
      intro k
      split
      · exact le_rfl
      · exact zero_le

/-- Limit of complete replies to independent tapes of increasing length.
A pending checkpoint contributes no mass until the call completes. -/
def completedLaw (out : Tape w → Result w) : Weight (Result w) :=
  ⨆ k, Weight.restrict (pushforward out (iid (uniform (2 ^ w)) k))
    (fun r => r.control.needs = false)

/-- A finite-tape specification for every input also determines the fresh
law, including cursor cost, without conditioning on successful returns. -/
theorem freshLaw_of_exec (c : Stmt w g) (s : Store w g) (live : s.control.needs = false)
    (out : Tape w → Result w)
    (run : ∀ xs, ∃ t, Exec c { store := s, tape := xs } t ∧ t.result = out xs) :
    freshLaw c s = completedLaw out := by
  rw [fresh_eq_iSup _ _ live, completedLaw]
  exact iSup_congr fun k => by rw [finiteLaw_of_exec c s k out run]

end
/-!
## Contracts and clients

A contract fixes the permitted stores and sources of randomness, and the
projection of each exit that crosses the interface. All projections preserve
mass. A finite tape request is an exit even if the caller hides its cursor.
-/

/-- Each call starts at cursor zero. Random supplies are independent across calls. -/
inductive Supply (w : ℕ) where
  | replay (xs : Tape w)
  | finite (words : ℕ)
  | fresh

variable {w : ℕ} {g : Shape} {β γ : Type}

/-- An isolated caller sees every exit field and buffer, but cannot inspect
the cursor or access the tape. Use `id` for the full result. -/
def Result.closed (r : Result w) := (r.control, r.memory)

/-- Only admitted calls can be made. A caller may use all previous replies
to select the next store and supply. -/
structure Contract (w : ℕ) (g : Shape) (β : Type) where
  allowed : Store w g → Supply w → Prop
  observe : Result w → β

noncomputable section

/-- The unprojected exit law. Divergence contributes zero weight. -/
def Supply.law (c : Stmt w g) (s : Store w g) : Supply w → Weight (Result w)
  | .replay xs => pushforward State.result (sem (interpret .tape c) { store := s, tape := xs })
  | .finite k => finiteLaw c s k
  | .fresh => freshLaw c s

theorem Supply.subprob (u : Supply w) (c : Stmt w g) (s : Store w g) :
    Weight.IsSubprob (u.law c s) := by
  cases u with
  | replay xs =>
    simpa only [law, Weight.IsSubprob, mass_pushforward] using
      Lang.subprob .tape c { store := s, tape := xs }
  | finite k =>
    apply (iid_probability (uniform_prob (by positivity : 0 < 2 ^ w)) k).isSubprob.bind
    intro xs
    simpa only [Weight.IsSubprob, mass_pushforward] using
      Lang.subprob .tape c { store := s, tape := xs }
  | fresh =>
    simpa only [law, freshLaw, Weight.IsSubprob, mass_pushforward] using
      Lang.subprob .fresh c { store := s }

/-- Expected words recorded on exits, including faults and requests. For
expected consumption of the entire run one must also prove total mass one. -/
def exitWords (μ : Weight (Result w)) : ℝ≥0∞ :=
  Weight.expectation μ fun r => r.cursor

/-- A fixed cursor certifies both termination and the expected word count. -/
theorem exitWords_of_cursor {μ : Weight (Result w)} {n : ℕ}
    (h : pushforward Result.cursor μ = Weight.pure n) :
    Weight.IsProbability μ ∧ exitWords μ = n := by
  constructor
  · rw [Weight.IsProbability, ← mass_pushforward Result.cursor μ, h, Weight.mass_pure]
  · have e := Weight.expectation_pushforward Result.cursor μ (fun i => (i : ℝ≥0∞))
    rw [h, Weight.expectation_pure] at e
    exact e.symm

/-- An observation constant on all tapes of the specified length is a point
mass. There is no need to enumerate the words. -/
theorem observe_iid_const {α : Type} {μ : Weight α} (prob : Weight.IsProbability μ)
    (k : ℕ) (f : List α → β) (y : β) (h : ∀ xs, xs.length = k → f xs = y) :
    pushforward f (iid μ k) = Weight.pure y := by
  induction k generalizing f with
  | zero => rw [iid, pushforward_pure, h [] rfl]
  | succ k ih =>
    rw [iid, pushforward_bind, ← Weight.bind_const_of_isProbability μ prob (Weight.pure y)]
    apply Weight.bind_congr_on_support
    intro x _
    rw [pushforward_pushforward]
    exact ih _ fun xs len => h (x :: xs) (by simp [len])

/-- Recover any request-aware observation of the fresh law from the
increasing limit of completed finite observations, starting at any capacity. -/
theorem fresh_observed (c : Stmt w g) {s : Store w g} (live : s.control.needs = false)
    (obs : Result w → β) (needs : β → Bool) (detect : ∀ r, needs (obs r) = r.control.needs)
    (start : ℕ) :
    pushforward obs (freshLaw c s) =
      ⨆ k, Weight.bind (pushforward obs (finiteLaw c s (max start k)))
        (fun y => if needs y then 0 else Weight.pure y) := by
  let completed := fun k =>
    Weight.restrict (finiteLaw c s k) (fun r => r.control.needs = false)
  have lim : freshLaw c s = ⨆ k, completed (max start k) := by
    rw [fresh_eq_iSup c s live]
    exact le_antisymm (iSup_le fun k =>
      le_iSup_of_le k (completed_mono c s (le_max_right start k)))
      (iSup_le fun k => le_iSup completed (max start k))
  rw [lim, pushforward_iSup obs (fun k => completed (max start k))
    (fun _ _ h => completed_mono c s (max_le_max_left _ h))]
  apply iSup_congr
  intro k
  rw [bind_pushforward]
  funext y
  rw [pushforward, Weight.bind_apply, Weight.bind_apply]
  apply tsum_congr
  intro r
  cases h : r.control.needs <;> simp [completed, detect, h]

/-- Agreement at all sufficiently large capacities suffices when the
projection retains enough information to recognize refill requests. -/
theorem fresh_of_finite {a b : Stmt w g} {s : Store w g} (live : s.control.needs = false)
    (obs : Result w → β) (needs : β → Bool) (detect : ∀ r, needs (obs r) = r.control.needs)
    (start : ℕ) (eq : ∀ k, start ≤ k →
      pushforward obs (finiteLaw a s k) = pushforward obs (finiteLaw b s k)) :
    pushforward obs (freshLaw a s) = pushforward obs (freshLaw b s) := by
  rw [fresh_observed a live obs needs detect start, fresh_observed b live obs needs detect start]
  exact iSup_congr fun k => by rw [eq _ (le_max_left _ _)]

/-- A per-tape simulation transfers to every supply, with all fields public. -/
theorem Supply.eq_of_replay {a b : Stmt w g} {s : Store w g} (u : Supply w)
    (live : s.control.needs = false)
    (eq : ∀ xs, law a s (.replay xs) = law b s (.replay xs)) :
    u.law a s = u.law b s := by
  have finite (k : ℕ) : finiteLaw a s k = finiteLaw b s k :=
    Weight.bind_congr_on_support _ fun xs _ => eq xs
  cases u with
  | replay xs => exact eq xs
  | finite k => exact finite k
  | fresh =>
    rw [law, law, fresh_eq_iSup a s live, fresh_eq_iSup b s live]
    exact iSup_congr fun k => by rw [finite k]

namespace Contract

/-- A finite-buffer rule also applies under fresh input if all sufficiently
large capacities are allowed and the observation identifies refill requests. -/
def buffered (obs : Result w → β) (ok : Store w g → ℕ → Prop) : Contract w g β where
  observe := obs
  allowed s
    | .replay _ => False
    | .finite k => ok s k
    | .fresh => s.control.needs = false ∧ ∃ start, ∀ k, start ≤ k → ok s k

variable (I : Contract w g β)

/-- Pointwise equality of the projected subprobabilities, including termination mass. -/
def Equivalent (a b : Stmt w g) : Prop :=
  ∀ s u, I.allowed s u → pushforward I.observe (Supply.law a s u) =
    pushforward I.observe (Supply.law b s u)

/-- A further public transformation cannot distinguish equivalent entries. -/
theorem Equivalent.map {I : Contract w g β} {a b : Stmt w g} (h : I.Equivalent a b)
    (f : β → γ) : (Contract.mk I.allowed (f ∘ I.observe)).Equivalent a b := by
  intro s u ok
  have e := congrArg (pushforward f) (h s u ok)
  rw [pushforward_pushforward, pushforward_pushforward] at e
  exact e

/-- Requests carry the proof of the caller's input obligations. -/
abbrev Request := {p : Store w g × Supply w // I.allowed p.1 p.2}

/-- Most recent call first, including its inputs and visible reply. -/
abbrev History := List (I.Request × β)

/-- A client may randomize or stop. Only the public history is available. -/
structure Client where
  next : I.History → Weight (Option I.Request)
  valid : ∀ h, Weight.IsSubprob (next h)

/-- Up to `n` more calls. A stop returns the current history. A divergent
call loses that path's mass, as in the one-call semantics. -/
def transcript (c : Stmt w g) (client : I.Client) : ℕ → I.History → Weight I.History
  | 0, h => Weight.pure h
  | n + 1, h => Weight.bind (client.next h) fun
    | none => Weight.pure h
    | some q =>
      Weight.bind (pushforward I.observe (q.val.2.law c q.val.1)) fun y =>
        transcript c client n ((q, y) :: h)

theorem transcript_subprob (c : Stmt w g) (client : I.Client) (n : ℕ) (h : I.History) :
    Weight.IsSubprob (I.transcript c client n h) := by
  induction n generalizing h with
  | zero => exact Weight.isSubprob_pure _
  | succ n ih =>
    rw [transcript]
    apply (client.valid h).bind
    rintro (_ | q)
    · exact Weight.isSubprob_pure _
    · apply Weight.IsSubprob.bind _ (fun y => ih ((q, y) :: h))
      simpa only [Weight.IsSubprob, mass_pushforward] using q.val.2.subprob c q.val.1

/-- The one-call proof obligation characterizes all bounded adaptive
experiments on this interface, including clients that stop early. -/
theorem equivalent_iff_transcript (a b : Stmt w g) :
    I.Equivalent a b ↔ ∀ (client : I.Client) (n : ℕ),
      I.transcript a client n [] = I.transcript b client n [] := by
  constructor
  · intro eq client n
    suffices ∀ h, I.transcript a client n h = I.transcript b client n h from this []
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro h
      rw [transcript, transcript]
      apply Weight.bind_congr_on_support
      rintro (_ | q) _
      · rfl
      · simp only [eq _ _ q.property, ih]
  · intro all s u ok
    let q : I.Request := ⟨(s, u), ok⟩
    let once : I.Client := ⟨fun _ => Weight.pure (some q), fun _ => Weight.isSubprob_pure _⟩
    let reply : I.History → Weight β
      | (_, y) :: _ => Weight.pure y
      | [] => 0
    have h := congrArg (fun μ => Weight.bind μ reply) (all once 1)
    simpa only [transcript, once, q, Weight.pure_bind, Weight.bind_assoc, reply,
      Weight.bind_pure] using h

end Contract
end
end Kuno.Lang
