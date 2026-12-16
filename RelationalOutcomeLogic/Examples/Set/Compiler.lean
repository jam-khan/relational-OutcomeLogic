import RelationalOutcomeLogic.Set.Metatheory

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
    (fun m m' => m = {Except.ok s} ∧ m' = {s}) (atom lowRel)

/-- Divergence-tolerant variant of `lowered`. -/
def loweredW (comp : CmdS → Cmd) (c : CmdS) (s : State) : Prop :=
  quadSem (semLiftS c) (semLift (comp c))
    (fun m m' => m = {Except.ok s} ∧ m' = {s}) (atomW lowRel)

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

/-- The simulation. -/
theorem lower_sim (c : CmdS) (hwf : Wf c) : ∀ s : State, s "err" = 0 →
    ∀ a ∈ semS c s, ∀ u' ∈ sem (lower c) s, lowInv a u' := by
  induction c with
  | skip =>
    intro s hs a ha u' hu'
    simp only [semS_skip, Set.mem_singleton_iff] at ha
    simp only [lower, sem_skip, Set.mem_singleton_iff] at hu'
    subst ha hu'
    exact ⟨rfl, hs⟩
  | assign x e =>
    intro s hs a ha u' hu'
    simp only [semS_assign, Set.mem_singleton_iff] at ha
    simp only [lower, sem_assign, Set.mem_singleton_iff] at hu'
    subst ha hu'
    refine ⟨rfl, ?_⟩
    rw [Function.update_apply, if_neg (Ne.symm hwf)]
    exact hs
  | seq c₁ c₂ ih₁ ih₂ =>
    intro s hs a ha u' hu'
    rw [semS_seq] at ha
    obtain ⟨a₁, ha₁, ha⟩ := mem_kleisli.mp ha
    simp only [lower] at hu'
    rw [sem_seq] at hu'
    obtain ⟨v, hv, hu'⟩ := mem_kleisli.mp hu'
    have hinv₁ := ih₁ hwf.1 s hs a₁ ha₁ v hv
    cases a₁ with
    | ok u =>
      obtain ⟨rfl, hu⟩ := hinv₁
      rw [errK_ok] at ha
      rw [sem_ite_pos (g := fun t => t "err" = 0) (a := v) hu] at hu'
      exact ih₂ hwf.2 v hu a ha u' hu'
    | error te =>
      obtain ⟨rfl, hte⟩ := hinv₁
      rw [errK_error, Set.mem_singleton_iff] at ha
      subst ha
      rw [sem_ite_neg (g := fun t => t "err" = 0)
        (a := Function.update te "err" 1) (by simp)] at hu'
      rw [sem_skip, Set.mem_singleton_iff] at hu'
      subst hu'
      exact ⟨rfl, hte⟩
  | throw =>
    intro s hs a ha u' hu'
    simp only [semS_throw, Set.mem_singleton_iff] at ha
    simp only [lower, sem_assign, Set.mem_singleton_iff] at hu'
    subst ha hu'
    exact ⟨rfl, hs⟩
  | «while» b c ih =>
    have aux : ∀ n k (s : State), s "err" = 0 →
        ∀ a ∈ errLoopIter b (semS c) n s,
        ∀ u' ∈ loopIter (fun t => b t ∧ t "err" = 0) (sem (lower c)) k s,
          lowInv a u' := by
      intro n
      induction n with
      | zero => intro k s _ a ha; simp at ha
      | succ n ihn =>
        intro k s hs a ha u' hu'
        by_cases hb : b s
        · rw [errLoopIter_succ_pos hb] at ha
          obtain ⟨a₁, ha₁, ha⟩ := mem_kleisli.mp ha
          cases k with
          | zero => simp at hu'
          | succ k =>
            rw [loopIter_succ_pos (b := fun t => b t ∧ t "err" = 0) (s := s)
              ⟨hb, hs⟩] at hu'
            obtain ⟨v, hv, hu'⟩ := mem_kleisli.mp hu'
            have hinv₁ := ih hwf s hs a₁ ha₁ v hv
            cases a₁ with
            | ok u =>
              obtain ⟨rfl, hu⟩ := hinv₁
              rw [errK_ok] at ha
              exact ihn k v hu a ha u' hu'
            | error te =>
              obtain ⟨rfl, hte⟩ := hinv₁
              rw [errK_error, Set.mem_singleton_iff] at ha
              subst ha
              cases k with
              | zero => simp at hu'
              | succ k =>
                rw [loopIter_succ_neg (b := fun t => b t ∧ t "err" = 0)
                  (s := Function.update te "err" 1) (by simp)] at hu'
                rw [Set.mem_singleton_iff] at hu'
                subst hu'
                exact ⟨rfl, hte⟩
        · rw [errLoopIter_succ_neg hb, Set.mem_singleton_iff] at ha
          subst ha
          cases k with
          | zero => simp at hu'
          | succ k =>
            rw [loopIter_succ_neg (b := fun t => b t ∧ t "err" = 0) (s := s)
              (fun h => hb h.1)] at hu'
            rw [Set.mem_singleton_iff] at hu'
            subst hu'
            exact ⟨rfl, hs⟩
    intro s hs a ha u' hu'
    rw [semS_while] at ha
    obtain ⟨n, ha⟩ := Set.mem_iUnion.mp ha
    simp only [lower] at hu'
    rw [sem_while] at hu'
    obtain ⟨k, hu'⟩ := Set.mem_iUnion.mp hu'
    exact aux n k s hs a ha u' hu'

/-- The verified pass. -/
theorem lower_correct (c : CmdS) (hc : Wf c) (s : State) (hs : s "err" = 0) :
    loweredW lower c s := by
  rintro m m' ⟨rfl, rfl⟩
  rw [semLiftS_singleton, errK_ok, semLift_singleton]
  intro a ha u' hu'
  exact lowRel_of_lowInv a u' (lower_sim c hc s hs a ha u' hu')

/-! ### The bitotal pass (coupling model) -/

/-- Equi-termination. -/
theorem lower_terminates (c : CmdS) (hwf : Wf c) : ∀ s : State, s "err" = 0 →
    ((semS c s).Nonempty ↔ (sem (lower c) s).Nonempty) := by
  induction c with
  | skip => exact fun s _ => ⟨fun _ => ⟨s, rfl⟩, fun _ => ⟨.ok s, rfl⟩⟩
  | assign x e =>
    exact fun s _ => ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩⟩
  | throw =>
    exact fun s _ => ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩⟩
  | seq c₁ c₂ ih₁ ih₂ =>
    intro s hs
    constructor
    · rintro ⟨a, ha⟩
      rw [semS_seq] at ha
      obtain ⟨a₁, ha₁, ha⟩ := mem_kleisli.mp ha
      obtain ⟨v, hv⟩ := (ih₁ hwf.1 s hs).mp ⟨a₁, ha₁⟩
      have hinv₁ := lower_sim c₁ hwf.1 s hs a₁ ha₁ v hv
      cases a₁ with
      | ok u =>
        obtain ⟨rfl, hu⟩ := hinv₁
        rw [errK_ok] at ha
        obtain ⟨u₂, hu₂⟩ := (ih₂ hwf.2 v hu).mp ⟨a, ha⟩
        refine ⟨u₂, ?_⟩
        simp only [lower]
        rw [sem_seq]
        refine mem_kleisli.mpr ⟨v, hv, ?_⟩
        rw [sem_ite_pos (g := fun t => t "err" = 0) (a := v) hu]
        exact hu₂
      | error te =>
        obtain ⟨rfl, hte⟩ := hinv₁
        refine ⟨Function.update te "err" 1, ?_⟩
        simp only [lower]
        rw [sem_seq]
        refine mem_kleisli.mpr ⟨_, hv, ?_⟩
        rw [sem_ite_neg (g := fun t => t "err" = 0)
          (a := Function.update te "err" 1) (by simp)]
        rw [sem_skip]
        exact rfl
    · rintro ⟨u', hu'⟩
      simp only [lower] at hu'
      rw [sem_seq] at hu'
      obtain ⟨v, hv, hu'⟩ := mem_kleisli.mp hu'
      obtain ⟨a₁, ha₁⟩ := (ih₁ hwf.1 s hs).mpr ⟨v, hv⟩
      have hinv₁ := lower_sim c₁ hwf.1 s hs a₁ ha₁ v hv
      cases a₁ with
      | ok u =>
        obtain ⟨rfl, hu⟩ := hinv₁
        rw [sem_ite_pos (g := fun t => t "err" = 0) (a := v) hu] at hu'
        obtain ⟨a₂, ha₂⟩ := (ih₂ hwf.2 v hu).mpr ⟨u', hu'⟩
        refine ⟨a₂, ?_⟩
        rw [semS_seq]
        exact mem_kleisli.mpr ⟨.ok v, ha₁, by rwa [errK_ok]⟩
      | error te =>
        refine ⟨.error te, ?_⟩
        rw [semS_seq]
        exact mem_kleisli.mpr ⟨.error te, ha₁, by rw [errK_error]; exact rfl⟩
  | «while» b c ih =>
    have auxA : ∀ n (s : State), s "err" = 0 →
        (errLoopIter b (semS c) n s).Nonempty →
        (loopSem (fun t => b t ∧ t "err" = 0) (sem (lower c)) s).Nonempty := by
      intro n
      induction n with
      | zero =>
        intro s _ h
        rw [errLoopIter_zero] at h
        exact absurd h Set.not_nonempty_empty
      | succ n ihn =>
        intro s hs h
        by_cases hb : b s
        · rw [errLoopIter_succ_pos hb] at h
          obtain ⟨a, ha⟩ := h
          obtain ⟨a₁, ha₁, ha⟩ := mem_kleisli.mp ha
          obtain ⟨v, hv⟩ := (ih hwf s hs).mp ⟨a₁, ha₁⟩
          have hinv₁ := lower_sim c hwf s hs a₁ ha₁ v hv
          cases a₁ with
          | ok u =>
            obtain ⟨rfl, hu⟩ := hinv₁
            rw [errK_ok] at ha
            obtain ⟨w, hw⟩ := ihn v hu ⟨a, ha⟩
            refine ⟨w, ?_⟩
            rw [loopSem_unfold, if_pos ⟨hb, hs⟩]
            exact mem_kleisli.mpr ⟨v, hv, hw⟩
          | error te =>
            obtain ⟨rfl, hte⟩ := hinv₁
            refine ⟨Function.update te "err" 1, ?_⟩
            rw [loopSem_unfold, if_pos ⟨hb, hs⟩]
            refine mem_kleisli.mpr ⟨_, hv, ?_⟩
            rw [loopSem_unfold, if_neg (by simp)]
            exact rfl
        · refine ⟨s, ?_⟩
          rw [loopSem_unfold, if_neg (fun hcon => hb hcon.1)]
          exact rfl
    have auxB : ∀ k (s : State), s "err" = 0 →
        (loopIter (fun t => b t ∧ t "err" = 0) (sem (lower c)) k s).Nonempty →
        (errLoopSem b (semS c) s).Nonempty := by
      intro k
      induction k with
      | zero =>
        intro s _ h
        rw [loopIter_zero] at h
        exact absurd h Set.not_nonempty_empty
      | succ k ihk =>
        intro s hs h
        by_cases hb : b s
        · rw [loopIter_succ_pos (b := fun t => b t ∧ t "err" = 0) (s := s)
            ⟨hb, hs⟩] at h
          obtain ⟨w, hw⟩ := h
          obtain ⟨v, hv, hw⟩ := mem_kleisli.mp hw
          obtain ⟨a₁, ha₁⟩ := (ih hwf s hs).mpr ⟨v, hv⟩
          have hinv₁ := lower_sim c hwf s hs a₁ ha₁ v hv
          cases a₁ with
          | ok u =>
            obtain ⟨rfl, hu⟩ := hinv₁
            obtain ⟨a, ha⟩ := ihk v hu ⟨w, hw⟩
            refine ⟨a, ?_⟩
            rw [errLoopSem_pos hb]
            exact mem_kleisli.mpr ⟨.ok v, ha₁, by rwa [errK_ok]⟩
          | error te =>
            refine ⟨.error te, ?_⟩
            rw [errLoopSem_pos hb]
            exact mem_kleisli.mpr ⟨.error te, ha₁, by rw [errK_error]; exact rfl⟩
        · refine ⟨.ok s, ?_⟩
          rw [errLoopSem_neg hb]
          exact rfl
    intro s hs
    constructor
    · rintro ⟨a, ha⟩
      rw [semS_while] at ha
      obtain ⟨n, ha⟩ := Set.mem_iUnion.mp ha
      have hres := auxA n s hs ⟨a, ha⟩
      simpa only [lower, sem_while] using hres
    · rintro ⟨u', hu'⟩
      simp only [lower] at hu'
      rw [sem_while] at hu'
      obtain ⟨k, hu'⟩ := Set.mem_iUnion.mp hu'
      have hres := auxB k s hs ⟨u', hu'⟩
      rwa [semS_while]

/-- Bitotal correspondence per initial store. -/
theorem lower_couple (c : CmdS) (hwf : Wf c) (s : State) (hs : s "err" = 0) :
    couple lowInv (semS c s) (sem (lower c) s) := by
  rcases Set.eq_empty_or_nonempty (semS c s) with hemp | hne
  · have hemp' : sem (lower c) s = ∅ := by
      rw [← Set.not_nonempty_iff_eq_empty]
      intro hne'
      have hcon := (lower_terminates c hwf s hs).mpr hne'
      rw [hemp] at hcon
      exact Set.not_nonempty_empty hcon
    rw [hemp, hemp']
    exact couple_empty _
  · exact couple_of_atomW_nonempty
      (fun a ha u' hu' => lower_sim c hwf s hs a ha u' hu')
      ⟨fun _ => (lower_terminates c hwf s hs).mp hne, fun _ => hne⟩

/-- Coupling-strength compilation correctness, with a general precondition. -/
def loweredC (comp : CmdS → Cmd) (c : CmdS) : Prop :=
  quadSem (semLiftS c) (semLift (comp c))
    (couple fun a t' => a = .ok t' ∧ t' "err" = 0) (couple lowRel)

/-- The bitotal verified pass. -/
theorem lower_correct_couple (c : CmdS) (hwf : Wf c) : loweredC lower c :=
  fun _ _ hm => couple_bind hm fun a t' ⟨ha, ht'⟩ => by
    subst ha
    rw [errK_ok]
    exact couple_mono lowRel_of_lowInv _ _ (lower_couple c hwf t' ht')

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
  rintro m m' ⟨rfl, rfl⟩
  rw [semLiftS_singleton, errK_ok, semS_okProg, semLift_singleton, sem_lower_okProg]
  exact atom_singleton_iff.mpr rfl

/-- The exceptional path. -/
theorem lower_thr_correct : lowered lower thrProg zSt := by
  rintro m m' ⟨rfl, rfl⟩
  rw [semLiftS_singleton, errK_ok, semS_thrProg, semLift_singleton, sem_lower_thrProg]
  exact atom_singleton_iff.mpr rfl

/-! ### The certified miscompilation -/

/-- The miscompilation certificate. -/
theorem miscompiled :
    quadSem (semLiftS thrProg) (semLift (lowerBug thrProg))
      (fun m m' => m = {Except.ok zSt} ∧ m' = {zSt})
      (atom fun a t' => a = Except.error sX ∧ t' "y" = 2 ∧ sX "y" = 0) := by
  rintro m m' ⟨rfl, rfl⟩
  rw [semLiftS_singleton, errK_ok, semS_thrProg, semLift_singleton, sem_lowerBug_thrProg]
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
      (fun m m' => m = {Except.ok zSt} ∧ m' = {zSt})
      (atom fun a t' => a = Except.error zSt ∧ t' "i" = 1 ∧ zSt "i" = 0) := by
  rintro m m' ⟨rfl, rfl⟩
  rw [semLiftS_singleton, errK_ok, semS_thrLoop, semLift_singleton,
    sem_lowerBug_thrLoop]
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
