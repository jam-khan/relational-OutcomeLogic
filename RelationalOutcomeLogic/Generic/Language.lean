import RelationalOutcomeLogic.Generic.Loops

universe u v

/-!
# A while-language over any outcome model

`act k` runs a primitive kernel: an assignment, a sample, or any other effect.
`choice` adds the outcomes of two commands. The same syntax gives the
nondeterministic language over sets and the probabilistic language over weights.
The command rules are proved here once.
-/

namespace RelOL.Generic

/-- Commands over an outcome model `M` and a state type `α`. -/
inductive Cmd (M : Type u → Type v) (α : Type u) : Type (max u v) where
  | skip
  | act (k : α → M α)
  | seq (c d : Cmd M α)
  | ite (g : α → Prop) (c d : Cmd M α)
  | choice (c d : Cmd M α)
  | while (g : α → Prop) (c : Cmd M α)

variable {M : Type u → Type v} [OutcomeModel M] [∀ α, CompleteLattice (M α)]
variable {α β : Type u}
open OutcomeModel

attribute [local instance] Classical.propDecidable

/-- Deterministic update. -/
def Cmd.assign (f : α → α) : Cmd M α := .act fun a => OutcomeModel.pure (f a)

/-- The outcome of a command from one state; `empty` is divergence. -/
noncomputable def sem : Cmd M α → α → M α
  | .skip => OutcomeModel.pure
  | .act k => k
  | .seq c d => fun a => bind (sem c a) (sem d)
  | .ite g c d => fun a => if g a then sem c a else sem d a
  | .choice c d => fun a => add (sem c a) (sem d a)
  | .while g c => loopSem g (sem c)

@[simp] theorem sem_skip : sem (.skip : Cmd M α) = OutcomeModel.pure := rfl
@[simp] theorem sem_act (k : α → M α) : sem (.act k) = k := rfl
@[simp] theorem sem_assign (f : α → α) (a : α) :
    sem (.assign f : Cmd M α) a = OutcomeModel.pure (f a) := rfl
@[simp] theorem sem_seq (c d : Cmd M α) (a : α) :
    sem (.seq c d) a = bind (sem c a) (sem d) := rfl
@[simp] theorem sem_choice (c d : Cmd M α) (a : α) :
    sem (.choice c d) a = add (sem c a) (sem d a) := rfl
@[simp] theorem sem_while (g : α → Prop) (c : Cmd M α) :
    sem (.while g c) = loopSem g (sem c) := rfl

@[simp] theorem sem_ite_pos {g : α → Prop} {a : α} (h : g a) (c d : Cmd M α) :
    sem (.ite g c d) a = sem c a := ite_eq_left h

@[simp] theorem sem_ite_neg {g : α → Prop} {a : α} (h : ¬ g a) (c d : Cmd M α) :
    sem (.ite g c d) a = sem d a := ite_eq_right h

/-- Unfold a loop for at most `n` guard tests. Running out of fuel gives no outcome. -/
def Cmd.truncate (g : α → Prop) (c : Cmd M α) : ℕ → Cmd M α
  | 0 => .act fun _ => OutcomeModel.empty
  | n + 1 => .ite g (.seq c (truncate g c n)) .skip

/-- Syntactic truncation implements the semantic loop approximants. -/
theorem sem_truncate (g : α → Prop) (c : Cmd M α) (n : ℕ) :
    sem (Cmd.truncate g c n) = loopIter g (sem c) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext a
    by_cases ha : g a
    · rw [Cmd.truncate, sem_ite_pos ha, sem_seq, ih, loopIter_succ_pos ha]
    · rw [Cmd.truncate, sem_ite_neg ha, sem_skip, loopIter_succ_neg ha]

/-- Commands without loops. -/
@[simp] def LoopFree : Cmd M α → Prop
  | .skip => True
  | .act _ => True
  | .seq c d => LoopFree c ∧ LoopFree d
  | .ite _ c d => LoopFree c ∧ LoopFree d
  | .choice c d => LoopFree c ∧ LoopFree d
  | .while _ _ => False

theorem bind_sem_ite_pos {g : α → Prop} {x : M α} (hx : SupportedIn g x) (c d : Cmd M α) :
    bind x (sem (.ite g c d)) = bind x (sem c) :=
  bind_congr_of_supportedIn hx fun _ ha => sem_ite_pos ha c d

theorem bind_sem_ite_neg {g : α → Prop} {x : M α} (hx : SupportedIn (fun a => ¬ g a) x)
    (c d : Cmd M α) : bind x (sem (.ite g c d)) = bind x (sem d) :=
  bind_congr_of_supportedIn hx fun _ ha => sem_ite_neg ha c d

section Loops

variable [IterationModel M]

theorem sem_while_pos {g : α → Prop} {a : α} (h : g a) (c : Cmd M α) :
    sem (.while g c) a = bind (sem c a) (sem (.while g c)) := loopSem_pos h _

theorem sem_while_neg {g : α → Prop} {a : α} (h : ¬ g a) (c : Cmd M α) :
    sem (.while g c) a = OutcomeModel.pure a := loopSem_neg h _

theorem bind_sem_while_pos {g : α → Prop} {x : M α} (hx : SupportedIn g x) (c : Cmd M α) :
    bind x (sem (.while g c)) = bind (bind x (sem c)) (sem (.while g c)) := by
  rw [OutcomeModel.bind_assoc]
  exact bind_congr_of_supportedIn hx fun _ ha => sem_while_pos ha c

theorem bind_sem_while_neg {g : α → Prop} {x : M α} (hx : SupportedIn (fun a => ¬ g a) x)
    (c : Cmd M α) : bind x (sem (.while g c)) = x := by
  rw [bind_congr_of_supportedIn hx (l := OutcomeModel.pure) fun _ ha => sem_while_neg ha c,
    OutcomeModel.bind_pure]

omit [IterationModel M] in
@[simp] theorem sem_while_true (c : Cmd M α) :
    sem (.while (fun _ => True) c) = fun _ => OutcomeModel.empty := loopSem_true _

/-- A loop is its one-step unrolling. -/
theorem sem_while_eq_unroll (g : α → Prop) (c : Cmd M α) :
    sem (.while g c) = sem (.ite g (.seq c (.while g c)) .skip) := by
  funext a
  by_cases h : g a
  · rw [sem_while_pos h, sem_ite_pos h, sem_seq]
  · rw [sem_while_neg h, sem_ite_neg h, sem_skip]

/-- Running the body a second time, under the guard, leaves the loop unchanged. -/
theorem sem_guarded_unroll (g : α → Prop) (c : Cmd M α) :
    sem (.while g (.seq c (.ite g c .skip))) = sem (.while g c) := by
  simp only [sem_while]
  exact loopSem_guardedDouble g (sem c)

end Loops

/-! ## Command rules -/

namespace Cmd

variable {P P₁ P₂ : RAssn M α β} {Q Q₁ Q₂ S : RAssn M α β}

/-- Skip rule. -/
theorem quad_skip (P : RAssn M α β) : quad P (sem .skip) (sem .skip) P :=
  Generic.quad_skip P

/-- Sequencing rule. -/
theorem quad_seq {c₁ c₂ : Cmd M α} {d₁ d₂ : Cmd M β}
    (h₁ : quad P (sem c₁) (sem d₁) Q) (h₂ : quad Q (sem c₂) (sem d₂) S) :
    quad P (sem (.seq c₁ c₂)) (sem (.seq d₁ d₂)) S := Generic.quad_seq h₁ h₂

/-- Both sides branch together; this is where `oplus` is introduced. -/
theorem quad_choice {c₁ c₂ : Cmd M α} {d₁ d₂ : Cmd M β}
    (h₁ : quad P (sem c₁) (sem d₁) Q₁) (h₂ : quad P (sem c₂) (sem d₂) Q₂) :
    quad P (sem (.choice c₁ c₂)) (sem (.choice d₁ d₂)) (oplus Q₁ Q₂) :=
  Generic.quad_choice h₁ h₂

/-- Conditional rule when both guards hold on the supports. -/
theorem quad_ite_pos {g : α → Prop} {h : β → Prop} {c₁ c₂ : Cmd M α} {d₁ d₂ : Cmd M β}
    (hg : ∀ x y, P x y → SupportedIn g x ∧ SupportedIn h y)
    (hc : quad P (sem c₁) (sem d₁) Q) :
    quad P (sem (.ite g c₁ c₂)) (sem (.ite h d₁ d₂)) Q := by
  intro x y hxy
  change Q (bind x (sem (.ite g c₁ c₂))) (bind y (sem (.ite h d₁ d₂)))
  rw [bind_sem_ite_pos (hg x y hxy).1, bind_sem_ite_pos (hg x y hxy).2]
  exact hc x y hxy

/-- Conditional rule when both guards fail on the supports. -/
theorem quad_ite_neg {g : α → Prop} {h : β → Prop} {c₁ c₂ : Cmd M α} {d₁ d₂ : Cmd M β}
    (hg : ∀ x y, P x y → SupportedIn (fun a => ¬ g a) x ∧ SupportedIn (fun b => ¬ h b) y)
    (hc : quad P (sem c₂) (sem d₂) Q) :
    quad P (sem (.ite g c₁ c₂)) (sem (.ite h d₁ d₂)) Q := by
  intro x y hxy
  change Q (bind x (sem (.ite g c₁ c₂))) (bind y (sem (.ite h d₁ d₂)))
  rw [bind_sem_ite_neg (hg x y hxy).1, bind_sem_ite_neg (hg x y hxy).2]
  exact hc x y hxy

/-- One-sided conditional: only the left guard is decided. -/
theorem quad_ite_left_pos {g : α → Prop} {c₁ c₂ : Cmd M α} {d : Cmd M β}
    (hg : ∀ x y, P x y → SupportedIn g x) (hc : quad P (sem c₁) (sem d) Q) :
    quad P (sem (.ite g c₁ c₂)) (sem d) Q := by
  intro x y hxy
  change Q (bind x (sem (.ite g c₁ c₂))) (bind y (sem d))
  rw [bind_sem_ite_pos (hg x y hxy)]
  exact hc x y hxy

/-- One-sided conditional rule when the left guard fails on the support. -/
theorem quad_ite_left_neg {g : α → Prop} {c₁ c₂ : Cmd M α} {d : Cmd M β}
    (hg : ∀ x y, P x y → SupportedIn (fun a => ¬ g a) x) (hc : quad P (sem c₂) (sem d) Q) :
    quad P (sem (.ite g c₁ c₂)) (sem d) Q := by
  intro x y hxy
  change Q (bind x (sem (.ite g c₁ c₂))) (bind y (sem d))
  rw [bind_sem_ite_neg (hg x y hxy)]
  exact hc x y hxy

/-- If: the precondition splits by guard value. -/
theorem quad_ite {g : α → Prop} {h : β → Prop} {c₁ c₂ : Cmd M α} {d₁ d₂ : Cmd M β}
    (hg₁ : ∀ x y, P₁ x y → SupportedIn g x ∧ SupportedIn h y)
    (hg₂ : ∀ x y, P₂ x y → SupportedIn (fun a => ¬ g a) x ∧ SupportedIn (fun b => ¬ h b) y)
    (h₁ : quad P₁ (sem c₁) (sem d₁) Q₁) (h₂ : quad P₂ (sem c₂) (sem d₂) Q₂) :
    quad (oplus P₁ P₂) (sem (.ite g c₁ c₂)) (sem (.ite h d₁ d₂)) (oplus Q₁ Q₂) :=
  quad_split (quad_ite_pos hg₁ h₁) (quad_ite_neg hg₂ h₂)

variable [IterationModel M]

/-- Evidence of a postcondition on finite unfoldings survives extra loop outcomes. -/
theorem quad_while_fuel {g : α → Prop} {h : β → Prop} {c : Cmd M α} {d : Cmd M β}
    (n m : ℕ) (trial : quad P (loopIter g (sem c) n) (loopIter h (sem d) m) (oplus Q rtop)) :
    quad P (sem (.while g c)) (sem (.while h d)) (oplus Q rtop) :=
  fun x y hp => oplus_top_mono (trial x y hp)
    (Suboutcome.bind_right x (loopIter_suboutcome g (sem c) n))
    (Suboutcome.bind_right y (loopIter_suboutcome h (sem d) m))

/-- Outcome-family while rule. `φ n` holds of the outcomes still looping after `n` rounds and `ψ n`
of those leaving at round `n`; the exits sum to `Q`. -/
theorem quad_while_fam {g : α → Prop} {h : β → Prop} {c : Cmd M α} {d : Cmd M β}
    {φ ψ : ℕ → RAssn M α β}
    (hφ : ∀ n x y, φ n x y → SupportedIn g x ∧ SupportedIn h y)
    (hψ : ∀ n x y, ψ n x y →
      SupportedIn (fun a => ¬ g a) x ∧ SupportedIn (fun b => ¬ h b) y)
    (hbody : ∀ n, quad (φ n) (sem c) (sem d) (oplus (φ (n + 1)) (ψ (n + 1))))
    (hconv : SumConverges ψ Q) :
    quad (oplus (φ 0) (ψ 0)) (sem (.while g c)) (sem (.while h d)) Q :=
  Generic.quad_while_fam g h (sem c) (sem d) hφ hψ hbody hconv

/-- Unroll the left loop once. -/
theorem quad_while_unroll_left {g : α → Prop} {c : Cmd M α} {d : Cmd M β}
    (h : quad P (sem (.ite g (.seq c (.while g c)) .skip)) (sem d) Q) :
    quad P (sem (.while g c)) (sem d) Q := by
  rwa [sem_while_eq_unroll]

/-- Unroll the right loop once. -/
theorem quad_while_unroll_right {c : Cmd M α} {h : β → Prop} {d : Cmd M β}
    (hq : quad P (sem c) (sem (.ite h (.seq d (.while h d)) .skip)) Q) :
    quad P (sem c) (sem (.while h d)) Q := by
  rwa [sem_while_eq_unroll]

omit [IterationModel M] in
/-- A loop that never exits leaves no left outcome. -/
theorem quad_diverge_left (P : RAssn M α β) (c : Cmd M α) (d : Cmd M β) :
    quad P (sem (.while (fun _ => True) c)) (sem d) (fun x _ => x = empty) := by
  intro x y _
  change bind x (sem (.while (fun _ => True) c)) = empty
  rw [sem_while_true]
  exact bind_empty x

/-- One-sided While-Inv against `skip`: `I n` holds with `n` iterations remaining. -/
theorem quad_while_left {g : α → Prop} {c : Cmd M α} {I : ℕ → RAssn M α β}
    (hpos : ∀ n x y, I (n + 1) x y → SupportedIn g x)
    (hzero : ∀ x y, I 0 x y → SupportedIn (fun a => ¬ g a) x)
    (hbody : ∀ n, quad (I (n + 1)) (sem c) (sem .skip) (I n)) (n : ℕ) :
    quad (I n) (sem (.while g c)) (sem .skip) (I 0) := by
  induction n with
  | zero =>
    intro x y hxy
    change I 0 (bind x (sem (.while g c))) (bind y (sem .skip))
    rw [bind_sem_while_neg (hzero x y hxy), sem_skip, OutcomeModel.bind_pure]
    exact hxy
  | succ n ih =>
    intro x y hxy
    have hi := ih _ _ (hbody n x y hxy)
    change I 0 (bind (bind x (sem c)) (sem (.while g c)))
      (bind (bind y (sem .skip)) (sem .skip)) at hi
    change I 0 (bind x (sem (.while g c))) (bind y (sem .skip))
    rw [bind_sem_while_pos (hpos n x y hxy)]
    simpa only [sem_skip, OutcomeModel.bind_pure] using hi

/-- While-Inv: `I n` holds with `n` synchronised iterations remaining. -/
theorem quad_while_inv {g : α → Prop} {h : β → Prop} {c : Cmd M α} {d : Cmd M β}
    {I : ℕ → RAssn M α β}
    (hpos : ∀ n x y, I (n + 1) x y → SupportedIn g x ∧ SupportedIn h y)
    (hzero : ∀ x y, I 0 x y → SupportedIn (fun a => ¬ g a) x ∧ SupportedIn (fun b => ¬ h b) y)
    (hbody : ∀ n, quad (I (n + 1)) (sem c) (sem d) (I n)) (n : ℕ) :
    quad (I n) (sem (.while g c)) (sem (.while h d)) (I 0) := by
  induction n with
  | zero =>
    intro x y hxy
    change I 0 (bind x (sem (.while g c))) (bind y (sem (.while h d)))
    rwa [bind_sem_while_neg (hzero x y hxy).1, bind_sem_while_neg (hzero x y hxy).2]
  | succ n ih =>
    intro x y hxy
    change I 0 (bind x (sem (.while g c))) (bind y (sem (.while h d)))
    rw [bind_sem_while_pos (hpos n x y hxy).1, bind_sem_while_pos (hpos n x y hxy).2]
    exact ih _ _ (hbody n x y hxy)

end Cmd

end RelOL.Generic

/-- Semantic simplifications for `symexec`. Each model contributes its own laws. -/
register_simp_attr relol_symexec

namespace RelOL

open Lean.Parser.Tactic in
/-- Evaluate concrete outcomes using the imported models. Extra definitions
or hypotheses can be supplied in brackets. -/
syntax "symexec" (" [" (simpStar <|> simpErase <|> simpLemma),* "]")? (location)? : tactic

macro_rules
  | `(tactic| symexec $[$loc:location]?) => `(tactic| symexec [and_true] $[$loc]?)
  | `(tactic| symexec [$ts,*] $[$loc:location]?) =>
    `(tactic| set_option backward.isDefEq.respectTransparency false in
      simp only [$ts,*, relol_symexec, Generic.sem_ite_pos, Generic.sem_ite_neg,
        Function.update_self, Function.update_of_ne, ne_eq, String.reduceEq,
        Int.reduceLT, Int.reduceLE, Int.reduceGT, Int.reduceGE, Int.reduceAdd, Int.reduceSub,
        Int.reduceMul, Int.reduceEq, Int.reduceNeg, Int.reduceMod,
        gt_iff_lt, ge_iff_le, not_lt, not_le, true_and, and_true, and_self,
        not_true_eq_false, not_false_eq_true, ite_true, ite_false,
        forall_eq, reduceCtorEq] $[$loc]?)

end RelOL
