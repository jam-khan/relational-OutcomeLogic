import RelationalOutcomeLogic.Set.Metatheory
import RelationalOutcomeLogic.Tactics

/-!
# Compiler correctness

The lowering of exceptions to error codes, correctness per pass, and a certified
miscompilation.
-/

/-! ## The exceptions-to-error-codes lowering pass -/

namespace RelOL

/-- Source commands. -/
inductive CmdS where
  | skip
  | assign (x : String) (e : State → Int)
  | seq (c₁ c₂ : CmdS)
  | throw
  | while (b : State → Prop) (c : CmdS)

/-- Source semantics. -/
noncomputable def semS : CmdS → State → Set (Except State State)
  | .skip, s => {.ok s}
  | .assign x e, s => {.ok (Function.update s x (e s))}
  | .seq c₁ c₂, s => kleisli (errK (semS c₂)) (semS c₁ s)
  | .throw, s => {.error s}
  | .while b c, s => errLoopSem b (semS c) s

@[simp] theorem semS_skip (s : State) : semS .skip s = {.ok s} := rfl

@[simp] theorem semS_assign (x : String) (e : State → Int) (s : State) :
    semS (.assign x e) s = {.ok (Function.update s x (e s))} := rfl

@[simp] theorem semS_throw (s : State) : semS .throw s = {.error s} := rfl

theorem semS_seq (c₁ c₂ : CmdS) (s : State) :
    semS (.seq c₁ c₂) s = kleisli (errK (semS c₂)) (semS c₁ s) := rfl

theorem semS_while (b : State → Prop) (c : CmdS) (s : State) :
    semS (.while b c) s = errLoopSem b (semS c) s := rfl

noncomputable def semLiftS (c : CmdS) : Set (Except State State) → Set (Except State State) :=
  kleisli (errK (semS c))

@[simp] theorem semLiftS_singleton (c : CmdS) (a : Except State State) :
    semLiftS c {a} = errK (semS c) a :=
  kleisli_singleton _ _

/-- The correct lowering. -/
def lower : CmdS → Cmd
  | .skip => .skip
  | .assign x e => .assign x e
  | .seq c₁ c₂ => .seq (lower c₁) (.ite (fun s => s "err" = 0) (lower c₂) .skip)
  | .throw => .assign "err" fun _ => 1
  | .while b c => .while (fun s => b s ∧ s "err" = 0) (lower c)

/-- The buggy lowering. -/
def lowerBug : CmdS → Cmd
  | .skip => .skip
  | .assign x e => .assign x e
  | .seq c₁ c₂ => .seq (lowerBug c₁) (lowerBug c₂)
  | .throw => .assign "err" fun _ => 1
  | .while b c => .while b (lowerBug c)

/-- Compilation correspondence between source outcomes and target stores. -/
def lowRel : Except State State → State → Prop
  | .ok t, t' => t' = t
  | .error te, t' => t' = Function.update te "err" 1

/-- The compilation-correctness quadruple for a source program `c` under a pass `comp`, at initial
store `s`. -/
def lowered (comp : CmdS → Cmd) (c : CmdS) (s : State) : Prop :=
  quadSem (semLiftS c) (semLift (comp c))
    (exactly {Except.ok s} {s}) (atom lowRel)

/-- Divergence-tolerant variant of `lowered`. -/
def loweredW (comp : CmdS → Cmd) (c : CmdS) (s : State) : Prop :=
  quadSem (semLiftS c) (semLift (comp c))
    (exactly {Except.ok s} {s}) (atomW lowRel)

/-! ### The verified pass -/

/-- Well-formed source programs. -/
@[simp] def Wf : CmdS → Prop
  | .skip => True
  | .assign x _ => x ≠ "err"
  | .seq c₁ c₂ => Wf c₁ ∧ Wf c₂
  | .throw => True
  | .while _ c => Wf c

/-- Simulation invariant, strengthening `lowRel` with error-flag tracking. -/
def lowInv : Except State State → State → Prop
  | .ok t, t' => t' = t ∧ t "err" = 0
  | .error te, t' => t' = Function.update te "err" 1 ∧ te "err" = 0

theorem lowRel_of_lowInv : ∀ a t', lowInv a t' → lowRel a t'
  | .ok _, _, h => h.1
  | .error _, _, h => h.1

/-- The pass preserves a bitotal coupling. An exception stops the source
loop and the flag makes the lowered loop stop at the same point. -/
theorem lower_couple (c : CmdS) (hwf : Wf c) (s : State) (hs : s "err" = 0) :
    couple lowInv (semS c s) (sem (lower c) s) := by
  induction c generalizing s with
  | skip | throw => exact couple_singleton_iff.mpr ⟨rfl, hs⟩
  | assign x e =>
    refine couple_singleton_iff.mpr ⟨rfl, ?_⟩
    rwa [Function.update_apply, if_neg (Ne.symm hwf)]
  | seq c₁ c₂ ih₁ ih₂ =>
    rw [semS_seq, lower, sem_seq]
    apply couple_bind (ih₁ hwf.1 s hs)
    intro a t h
    cases a with
    | ok u =>
      obtain ⟨rfl, hu⟩ := h
      rw [errK_ok, sem_ite_pos (g := fun t => t "err" = 0) (a := t) hu]
      exact ih₂ hwf.2 _ hu
    | error u =>
      obtain ⟨rfl, hu⟩ := h
      rw [errK_error, sem_ite_neg (g := fun t => t "err" = 0)
        (a := Function.update u "err" 1) (by simp)]
      exact couple_singleton_iff.mpr ⟨rfl, hu⟩
  | «while» b body ih =>
    rw [semS_while, errLoopSem_eq_loopSem, lower, sem_while]
    have sync : ∀ a t, lowInv a t → (errGuard b a ↔ b t ∧ t "err" = 0) := by
      rintro (_ | u) t ⟨rfl, hu⟩ <;> simp [errGuard, hu]
    have step : ∀ a t, lowInv a t → errGuard b a → (b t ∧ t "err" = 0) →
        couple lowInv (errK (semS body) a) (sem (lower body) t) := by
      rintro (_ | u) t ⟨rfl, hu⟩ active _
      · exact False.elim active
      · exact ih hwf _ hu
    exact couple_mono (fun _ _ h => h.1) _ _
      (loopSem_couple sync step (.ok s) s ⟨rfl, hs⟩)

/-- The target uses deterministic updates, sequencing, guards and loops. -/
private theorem lower_deterministic (c : CmdS) (s : State) :
    (sem (lower c) s).Subsingleton := by
  induction c generalizing s with
  | skip | assign | throw => exact Set.subsingleton_singleton
  | seq c₁ c₂ ih₁ ih₂ =>
    rw [lower, sem_seq]
    apply kleisli_subsingleton (ih₁ s)
    intro t
    by_cases h : t "err" = 0
    · rw [sem_ite_pos (g := fun t => t "err" = 0) (a := t) h]
      exact ih₂ t
    · rw [sem_ite_neg (g := fun t => t "err" = 0) (a := t) h]
      exact Set.subsingleton_singleton
  | «while» b body ih => exact loopSem_subsingleton ih s

/-- Each source result is related to every target result by uniqueness on the right. -/
theorem lower_sim (c : CmdS) (hwf : Wf c) : ∀ s : State, s "err" = 0 →
    ∀ a ∈ semS c s, ∀ u' ∈ sem (lower c) s, lowInv a u' := by
  intro s hs a ha u hu
  obtain ⟨v, hv, h⟩ := (lower_couple c hwf s hs).1 a ha
  exact lower_deterministic c s hv hu ▸ h

/-- The verified pass. -/
theorem lower_correct (c : CmdS) (hc : Wf c) (s : State) (hs : s "err" = 0) :
    loweredW lower c s := by
  unfold loweredW
  rol_vcg
  exact atomW_mono lowRel_of_lowInv _ _ (lower_sim c hc s hs)

/-- Equi-termination follows from bitotality, including the case of two empty sets. -/
theorem lower_terminates (c : CmdS) (hwf : Wf c) : ∀ s : State, s "err" = 0 →
    ((semS c s).Nonempty ↔ (sem (lower c) s).Nonempty) :=
  fun s hs => couple_nonempty_iff (lower_couple c hwf s hs)

/-- Coupling-strength compilation correctness, with a general precondition. -/
def loweredC (comp : CmdS → Cmd) (c : CmdS) : Prop :=
  quadSem (semLiftS c) (semLift (comp c))
    (couple fun a t' => a = .ok t' ∧ t' "err" = 0) (couple lowRel)

/-- The bitotal verified pass. -/
theorem lower_correct_couple (c : CmdS) (hwf : Wf c) : loweredC lower c := by
  unfold loweredC semLiftS semLift
  rol_vcg
  rintro _ t ⟨rfl, ht⟩
  exact couple_mono lowRel_of_lowInv _ _ (lower_couple c hwf t ht)

end RelOL

/-! ## Compiler correctness per pass, and a certified miscompilation -/

namespace RelOL

/-- The all-zero initial store (in particular `err = 0`). -/
def zSt : State := fun _ => 0

/-- The store after `x := 1` — also the throw-point store of `thrProg`. -/
def sX : State := Function.update zSt "x" 1

/-- A non-throwing source program. -/
def okProg : CmdS := .seq (.assign "x" fun _ => 1) (.assign "y" fun _ => 2)

/-- A throwing source program. -/
def thrProg : CmdS := .seq (.assign "x" fun _ => 1) (.seq .throw (.assign "y" fun _ => 2))

/-! ### Computation lemmas (each side reduces to a singleton) -/

theorem semS_okProg : semS okProg zSt = {Except.ok (Function.update sX "y" 2)} := by
  simp [okProg, semS, sX]

theorem sem_lower_okProg : sem (lower okProg) zSt = {Function.update sX "y" 2} := by
  simp [okProg, lower, sem, sX, zSt]

theorem semS_thrProg : semS thrProg zSt = {Except.error sX} := by
  simp [thrProg, semS, sX]

theorem sem_lower_thrProg :
    sem (lower thrProg) zSt = {Function.update sX "err" 1} := by
  simp [thrProg, lower, sem, sX, zSt]

theorem sem_lowerBug_thrProg :
    sem (lowerBug thrProg) zSt
      = {Function.update (Function.update sX "err" 1) "y" 2} := by
  simp [thrProg, lowerBug, sem, sX]

/-! ### Correctness certificates (translation validation, per program) -/

/-- The ok path. -/
theorem lower_ok_correct : lowered lower okProg zSt := by
  unfold lowered
  rol_vcg
  rw [errK_ok, semS_okProg, sem_lower_okProg]
  exact atom_singleton_iff.mpr rfl

/-- The exceptional path. -/
theorem lower_thr_correct : lowered lower thrProg zSt := by
  unfold lowered
  rol_vcg
  rw [errK_ok, semS_thrProg, sem_lower_thrProg]
  exact atom_singleton_iff.mpr rfl

/-! ### The certified miscompilation -/

/-- The miscompilation certificate. -/
theorem miscompiled :
    quadSem (semLiftS thrProg) (semLift (lowerBug thrProg))
      (exactly {Except.ok zSt} {zSt})
      (atom fun a t' => a = Except.error sX ∧ t' "y" = 2 ∧ sX "y" = 0) := by
  rol_vcg
  rw [errK_ok, semS_thrProg, sem_lowerBug_thrProg]
  refine atom_singleton_iff.mpr ⟨rfl, ?_, ?_⟩
  · simp
  · simp [sX, zSt]

/-- The certificate refutes the correctness quadruple (relational Principle of Denial). -/
theorem lowerBug_not_correct : ¬ lowered lowerBug thrProg zSt := by
  refine denial miscompiled ?_ ⟨_, _, rfl, rfl⟩
  rintro n n' hT hL
  obtain ⟨⟨a, ha⟩, ⟨t', ht'⟩, hall⟩ := hT
  obtain ⟨rfl, hy2, -⟩ := hall a ha t' ht'
  have hrel : t' = Function.update sX "err" 1 := atom_pair_elim hL ha ht'
  rw [hrel] at hy2
  simp [sX, zSt] at hy2

/-! ### The loop miscompilation -/

/-- `while (i < 1) { throw; i := i + 1 }`. -/
def thrLoop : CmdS :=
  .while (fun s => s "i" < 1) (.seq .throw (.assign "i" fun s => s "i" + 1))

/-- The correct pass validates the loop program, as an instance of the ∀-programs theorem. -/
theorem lower_thrLoop_correct : loweredW lower thrLoop zSt :=
  lower_correct _ (by simp [thrLoop]) _ rfl

theorem semS_thrLoop : semS thrLoop zSt = {Except.error zSt} := by
  rw [thrLoop, semS_while,
    errLoopSem_pos (b := fun s => s "i" < 1) (s := zSt) (by simp [zSt])]
  rw [semS_seq, semS_throw, kleisli_singleton, errK_error, kleisli_singleton,
    errK_error]

theorem sem_lowerBug_thrLoop :
    sem (lowerBug thrLoop) zSt
      = {Function.update (Function.update zSt "err" 1) "i" 1} := by
  change sem (.while (fun s => s "i" < 1)
    (.seq (Cmd.assign "err" fun _ => 1) (Cmd.assign "i" fun s => s "i" + 1))) zSt = _
  rw [sem_while_pos (b := fun s => s "i" < 1) (s := zSt) (by simp [zSt])]
  have hbody : sem (.seq (Cmd.assign "err" fun _ => (1 : Int))
      (Cmd.assign "i" fun s => s "i" + 1)) zSt
      = {Function.update (Function.update zSt "err" 1) "i" 1} := by
    rw [sem_seq, sem_assign, kleisli_singleton, sem_assign]
    simp [zSt]
  rw [hbody, semLift_singleton,
    sem_while_neg (b := fun s => s "i" < 1)
      (s := Function.update (Function.update zSt "err" 1) "i" 1) (by simp)]

/-- The loop miscompilation certificate. -/
theorem miscompiled_loop :
    quadSem (semLiftS thrLoop) (semLift (lowerBug thrLoop))
      (exactly {Except.ok zSt} {zSt})
      (atom fun a t' => a = Except.error zSt ∧ t' "i" = 1 ∧ zSt "i" = 0) := by
  rol_vcg
  rw [errK_ok, semS_thrLoop, sem_lowerBug_thrLoop]
  refine atom_singleton_iff.mpr ⟨rfl, ?_, rfl⟩
  simp

/-- The buggy pass provably miscompiles the loop program, by denial. -/
theorem lowerBug_loop_not_correct : ¬ lowered lowerBug thrLoop zSt := by
  refine denial miscompiled_loop ?_ ⟨_, _, rfl, rfl⟩
  rintro n n' hT hL
  obtain ⟨⟨a, ha⟩, ⟨t', ht'⟩, hall⟩ := hT
  obtain ⟨rfl, hi1, -⟩ := hall a ha t' ht'
  have hrel : t' = Function.update zSt "err" 1 := atom_pair_elim hL ha ht'
  rw [hrel] at hi1
  simp [zSt] at hi1

/-! ### Bitotal pass, instantiated -/

theorem lower_okProg_couple : loweredC lower okProg :=
  lower_correct_couple _ (by simp [okProg])

theorem lower_thrProg_couple : loweredC lower thrProg :=
  lower_correct_couple _ (by simp [thrProg])

theorem lower_thrLoop_couple : loweredC lower thrLoop :=
  lower_correct_couple _ (by simp [thrLoop])

end RelOL
