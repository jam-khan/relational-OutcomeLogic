import Kuno.Lang.Semantics

/-!
# Deferred sampling of a finite tape

Average a continuation over the unread suffix. A live read removes one
independent word from that suffix. When the budget is zero the continuation
must discard requests, but still sees ordinary returns and faults. The
identity composes through sequencing and all approximants of a while loop.
-/

namespace Kuno.Lang

open RelOL RelOL.Prob
open scoped ENNReal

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

end
end Kuno.Lang
