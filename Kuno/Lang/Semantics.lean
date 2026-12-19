import Kuno.Lang.Run
import Kuno.Finite

/-!
# Structural interpretation into pRelOL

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
end Kuno.Lang
