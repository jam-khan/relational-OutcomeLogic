import RelationalOutcomeLogic.Set.Metatheory

/-!
# Translation between execution models

A C-like and a Rust-like fragment, refinement between them, and a certified
overflow bug, also inside a loop.
-/

/-! ## Heterogeneous execution models: a C-like and a Rust-like fragment -/

namespace RelOL

attribute [local instance] Classical.propDecidable

/-- C-like program states. -/
abbrev StC := String → Int

/-- Rust-like program states. -/
abbrev StR := String → Int

/-- Machine word bound of the tiny 8-bit machine (keeps examples computable). -/
def WORD : Int := 256

/-- In-range stores for the translation examples. -/
def InRange (s : StC) : Prop :=
  0 ≤ s "x" ∧ s "x" < WORD ∧ 0 ≤ s "y" ∧ s "y" < WORD

/-- Two-variable concrete-state builder for translation counterexamples. -/
def stv (x y : Int) : StC := fun v => if v = "x" then x else if v = "y" then y else 0

@[simp] theorem stv_x (x y : Int) : stv x y "x" = x := by simp [stv]

@[simp] theorem stv_y (x y : Int) : stv x y "y" = y := by simp [stv]

/-! ### The C-like side -/

/-- C-like commands. -/
inductive CmdC where
  | skip
  | assign (x : String) (e : StC → Int)
  | seq (c₁ c₂ : CmdC)
  | choice (c₁ c₂ : CmdC)
  | ite (b : StC → Prop) (c₁ c₂ : CmdC)
  | while (b : StC → Prop) (c : CmdC)
  | addAssign (x y : String)

/-- C-like semantics. -/
noncomputable def semC : CmdC → StC → Set StC
  | .skip, s => {s}
  | .assign x e, s => {Function.update s x (e s)}
  | .seq c₁ c₂, s => kleisli (semC c₂) (semC c₁ s)
  | .choice c₁ c₂, s => semC c₁ s ∪ semC c₂ s
  | .ite b c₁ c₂, s => if b s then semC c₁ s else semC c₂ s
  | .while b c, s => loopSem b (semC c) s
  | .addAssign x y, s => {Function.update s x ((s x + s y) % WORD)}

noncomputable def semLiftC (c : CmdC) : Set StC → Set StC := kleisli (semC c)

@[simp] theorem semC_addAssign (x y : String) (s : StC) :
    semC (.addAssign x y) s = {Function.update s x ((s x + s y) % WORD)} := rfl

theorem semC_seq (c₁ c₂ : CmdC) (s : StC) :
    semC (.seq c₁ c₂) s = kleisli (semC c₂) (semC c₁ s) := rfl

theorem semC_choice (c₁ c₂ : CmdC) (s : StC) :
    semC (.choice c₁ c₂) s = semC c₁ s ∪ semC c₂ s := rfl

theorem semC_ite_pos {b : StC → Prop} {s : StC} (h : b s) (c₁ c₂ : CmdC) :
    semC (.ite b c₁ c₂) s = semC c₁ s := by
  simp only [semC, if_pos h]

theorem semC_ite_neg {b : StC → Prop} {s : StC} (h : ¬ b s) (c₁ c₂ : CmdC) :
    semC (.ite b c₁ c₂) s = semC c₂ s := by
  simp only [semC, if_neg h]

theorem semC_while (b : StC → Prop) (c : CmdC) (s : StC) :
    semC (.while b c) s = loopSem b (semC c) s := rfl

/-- The fixpoint unrolling equation for C-like `while`. -/
theorem semC_while_unfold (b : StC → Prop) (c : CmdC) (s : StC) :
    semC (.while b c) s
      = if b s then semLiftC (.while b c) (semC c s) else {s} :=
  loopSem_unfold b (semC c) s

theorem semC_while_pos {b : StC → Prop} {s : StC} (h : b s) (c : CmdC) :
    semC (.while b c) s = semLiftC (.while b c) (semC c s) := by
  rw [semC_while_unfold, if_pos h]

theorem semC_while_neg {b : StC → Prop} {s : StC} (h : ¬ b s) (c : CmdC) :
    semC (.while b c) s = {s} := by
  rw [semC_while_unfold, if_neg h]

theorem loopIter_subset_semC (b : StC → Prop) (c : CmdC) (n : ℕ) (s : StC) :
    loopIter b (semC c) n s ⊆ semC (.while b c) s :=
  loopIter_subset_loopSem b (semC c) n s

/-- Structurally loop-free C-like commands. -/
@[simp] def LoopFreeC : CmdC → Prop
  | .skip => True
  | .assign _ _ => True
  | .seq c₁ c₂ => LoopFreeC c₁ ∧ LoopFreeC c₂
  | .choice c₁ c₂ => LoopFreeC c₁ ∧ LoopFreeC c₂
  | .ite _ c₁ c₂ => LoopFreeC c₁ ∧ LoopFreeC c₂
  | .while _ _ => False
  | .addAssign _ _ => True

theorem semC_nonempty {c : CmdC} (hc : LoopFreeC c) (s : StC) : (semC c s).Nonempty := by
  induction c generalizing s with
  | skip => exact ⟨s, rfl⟩
  | assign x e => exact ⟨_, rfl⟩
  | seq c₁ c₂ ih₁ ih₂ => exact kleisli_nonempty (ih₁ hc.1 s) fun t _ => ih₂ hc.2 t
  | choice c₁ c₂ ih₁ ih₂ => exact (ih₁ hc.1 s).inl
  | ite b c₁ c₂ ih₁ ih₂ =>
    by_cases h : b s
    · rw [semC_ite_pos h]; exact ih₁ hc.1 s
    · rw [semC_ite_neg h]; exact ih₂ hc.2 s
  | «while» b c ih => exact hc.elim
  | addAssign x y => exact ⟨_, rfl⟩

@[simp] theorem mem_semLiftC {c : CmdC} {m : Set StC} {t : StC} :
    t ∈ semLiftC c m ↔ ∃ s ∈ m, t ∈ semC c s := mem_kleisli

@[simp] theorem semLiftC_singleton (c : CmdC) (s : StC) : semLiftC c {s} = semC c s :=
  kleisli_singleton _ _

theorem semLiftC_nonempty {c : CmdC} (hc : LoopFreeC c) {m : Set StC} (hm : m.Nonempty) :
    (semLiftC c m).Nonempty :=
  kleisli_nonempty hm fun s _ => semC_nonempty hc s

/-! ### The Rust-like side -/

/-- Rust-like commands. -/
inductive CmdR where
  | skip
  | assign (x : String) (e : StR → Int)
  | seq (c₁ c₂ : CmdR)
  | ite (b : StR → Prop) (c₁ c₂ : CmdR)
  | while (b : StR → Prop) (c : CmdR)
  | addAssign (x y : String)

/-- Rust-like semantics into the error carrier. -/
noncomputable def semR : CmdR → StR → Set (Except Unit StR)
  | .skip, s => {.ok s}
  | .assign x e, s => {.ok (Function.update s x (e s))}
  | .seq c₁ c₂, s => kleisli (errK (semR c₂)) (semR c₁ s)
  | .ite b c₁ c₂, s => if b s then semR c₁ s else semR c₂ s
  | .while b c, s => errLoopSem b (semR c) s
  | .addAssign x y, s =>
      if s x + s y < WORD then {.ok (Function.update s x (s x + s y))} else {.error ()}

noncomputable def semLiftR (c : CmdR) : Set (Except Unit StR) → Set (Except Unit StR) :=
  kleisli (errK (semR c))

theorem semR_addAssign_ok {x y : String} {s : StR} (h : s x + s y < WORD) :
    semR (.addAssign x y) s = {.ok (Function.update s x (s x + s y))} := by
  simp only [semR, if_pos h]

theorem semR_addAssign_err {x y : String} {s : StR} (h : ¬ s x + s y < WORD) :
    semR (.addAssign x y) s = {.error ()} := by
  simp only [semR, if_neg h]

theorem semR_seq (c₁ c₂ : CmdR) (s : StR) :
    semR (.seq c₁ c₂) s = kleisli (errK (semR c₂)) (semR c₁ s) := rfl

theorem semR_ite_pos {b : StR → Prop} {s : StR} (h : b s) (c₁ c₂ : CmdR) :
    semR (.ite b c₁ c₂) s = semR c₁ s := by
  simp only [semR, if_pos h]

theorem semR_ite_neg {b : StR → Prop} {s : StR} (h : ¬ b s) (c₁ c₂ : CmdR) :
    semR (.ite b c₁ c₂) s = semR c₂ s := by
  simp only [semR, if_neg h]

theorem semR_while (b : StR → Prop) (c : CmdR) (s : StR) :
    semR (.while b c) s = errLoopSem b (semR c) s := rfl

/-- The fixpoint unrolling equation for Rust-like `while`. -/
theorem semR_while_unfold (b : StR → Prop) (c : CmdR) (s : StR) :
    semR (.while b c) s
      = if b s then semLiftR (.while b c) (semR c s) else {.ok s} :=
  errLoopSem_unfold b (semR c) s

theorem semR_while_pos {b : StR → Prop} {s : StR} (h : b s) (c : CmdR) :
    semR (.while b c) s = semLiftR (.while b c) (semR c s) := by
  rw [semR_while_unfold, if_pos h]

theorem semR_while_neg {b : StR → Prop} {s : StR} (h : ¬ b s) (c : CmdR) :
    semR (.while b c) s = {.ok s} := by
  rw [semR_while_unfold, if_neg h]

theorem errLoopIter_subset_semR (b : StR → Prop) (c : CmdR) (n : ℕ) (s : StR) :
    errLoopIter b (semR c) n s ⊆ semR (.while b c) s :=
  errLoopIter_subset_errLoopSem b (semR c) n s

/-- Structurally loop-free Rust-like commands. -/
@[simp] def LoopFreeR : CmdR → Prop
  | .skip => True
  | .assign _ _ => True
  | .seq c₁ c₂ => LoopFreeR c₁ ∧ LoopFreeR c₂
  | .ite _ c₁ c₂ => LoopFreeR c₁ ∧ LoopFreeR c₂
  | .while _ _ => False
  | .addAssign _ _ => True

theorem semR_nonempty {c : CmdR} (hc : LoopFreeR c) (s : StR) : (semR c s).Nonempty := by
  induction c generalizing s with
  | skip => exact ⟨_, rfl⟩
  | assign x e => exact ⟨_, rfl⟩
  | seq c₁ c₂ ih₁ ih₂ =>
    exact kleisli_nonempty (ih₁ hc.1 s) fun a _ => errK_nonempty (ih₂ hc.2) a
  | ite b c₁ c₂ ih₁ ih₂ =>
    by_cases h : b s
    · rw [semR_ite_pos h]; exact ih₁ hc.1 s
    · rw [semR_ite_neg h]; exact ih₂ hc.2 s
  | «while» b c ih => exact hc.elim
  | addAssign x y =>
    by_cases h : s x + s y < WORD
    · rw [semR_addAssign_ok h]; exact ⟨_, rfl⟩
    · rw [semR_addAssign_err h]; exact ⟨_, rfl⟩

@[simp] theorem mem_semLiftR {c : CmdR} {m : Set (Except Unit StR)} {b : Except Unit StR} :
    b ∈ semLiftR c m ↔ ∃ a ∈ m, b ∈ errK (semR c) a := mem_kleisli

@[simp] theorem semLiftR_singleton (c : CmdR) (a : Except Unit StR) :
    semLiftR c {a} = errK (semR c) a :=
  kleisli_singleton _ _

theorem semLiftR_nonempty {c : CmdR} (hc : LoopFreeR c) {m : Set (Except Unit StR)}
    (hm : m.Nonempty) : (semLiftR c m).Nonempty :=
  kleisli_nonempty hm fun a _ => errK_nonempty (semR_nonempty hc) a

/-! ### The heterogeneous quadruple -/

/-- C-like on the left, Rust-like on the right: an instance of `quadSem`, not a new judgment. -/
def quadH (R : RAssn StC (Except Unit StR)) (c : CmdC) (c' : CmdR)
    (S : RAssn StC (Except Unit StR)) : Prop :=
  quadSem (semLiftC c) (semLiftR c') R S

@[simp] theorem semC_skip (s : StC) : semC .skip s = {s} := rfl

@[simp] theorem semC_assign (x : String) (e : StC → Int) (s : StC) :
    semC (.assign x e) s = {Function.update s x (e s)} := rfl

@[simp] theorem semR_skip (s : StR) : semR .skip s = {.ok s} := rfl

@[simp] theorem semR_assign (x : String) (e : StR → Int) (s : StR) :
    semR (.assign x e) s = {.ok (Function.update s x (e s))} := rfl

open Lean.Parser.Tactic in
/-- `symexec`, extended with both heterogeneous semantics. -/
syntax "symexecH" (" [" (simpStar <|> simpErase <|> simpLemma),* "]")? (location)? : tactic

macro_rules
  | `(tactic| symexecH $[$loc:location]?) => `(tactic| symexecH [and_true] $[$loc]?)
  | `(tactic| symexecH [$ts,*] $[$loc:location]?) =>
    `(tactic| symexec [$ts,*, semLiftC_singleton, semLiftR_singleton, errK_ok, errK_error,
        semC_skip, semC_assign, semC_seq, semC_choice, semC_addAssign, semC_ite_pos, semC_ite_neg,
        semC_while_pos, semC_while_neg, semR_skip, semR_assign, semR_seq, semR_ite_pos,
        semR_ite_neg, semR_while_pos, semR_while_neg, semR_addAssign_ok, semR_addAssign_err,
        stv_x, stv_y, WORD] $[$loc]?)

/-! ### Atomic rules, in the product and the coupling tier -/

theorem quadH_atom_iff {r r' : StC → Except Unit StR → Prop} {c : CmdC} {c' : CmdR} :
    quadH (atom r) c c' (atom r') ↔ ∀ s a, r s a → atom r' (semC c s) (errK (semR c') a) :=
  quadSem_atom_iff

theorem quadH_couple_lift_iff {r r' : StC → Except Unit StR → Prop} {c : CmdC} {c' : CmdR} :
    quadH (couple r) c c' (couple r') ↔ ∀ s a, r s a → couple r' (semC c s) (errK (semR c') a) :=
  quadSem_couple_lift_iff

theorem quadH_skip :
    quadH (atom fun s a => a = .ok s) .skip .skip (atom fun t b => b = .ok t) :=
  quadH_atom_iff.mpr fun s a ha => by subst ha; symexecH

theorem quadH_assign (x : String) (e : StC → Int) :
    quadH (atom fun s a => a = .ok s) (.assign x e) (.assign x e) (atom fun t b => b = .ok t) :=
  quadH_atom_iff.mpr fun s a ha => by subst ha; symexecH

/-- Checked and wrapping addition agree below the word bound. -/
theorem quadH_addAssign_ok (x y : String) :
    quadH (atom fun s a => a = .ok s ∧ 0 ≤ s x + s y ∧ s x + s y < WORD)
      (.addAssign x y) (.addAssign x y) (atom fun t b => b = .ok t) :=
  quadH_atom_iff.mpr fun s a ⟨ha, h0, hlt⟩ => by
    subst ha
    rw [errK_ok, semR_addAssign_ok hlt, semC_addAssign, Int.emod_eq_of_lt h0 hlt]
    exact atom_singleton_iff.mpr rfl

/-- On overflow the Rust-like side's entire outcome set is the panic. -/
theorem quadH_addAssign_panic (x y : String) :
    quadH (atom fun s a => a = .ok s ∧ WORD ≤ s x + s y)
      (.addAssign x y) (.addAssign x y) (atom fun _ b => b = .error ()) :=
  quadH_atom_iff.mpr fun s a ⟨ha, hge⟩ => by
    subst ha
    rw [errK_ok, semR_addAssign_err (by omega), semC_addAssign]
    exact atom_singleton_iff.mpr rfl

theorem quadH_skip_couple :
    quadH (couple fun s a => a = .ok s) .skip .skip (couple fun t b => b = .ok t) :=
  quadH_couple_lift_iff.mpr fun s a ha => by subst ha; symexecH

theorem quadH_assign_couple (x : String) (e : StC → Int) :
    quadH (couple fun s a => a = .ok s) (.assign x e) (.assign x e)
      (couple fun t b => b = .ok t) :=
  quadH_couple_lift_iff.mpr fun s a ha => by subst ha; symexecH

theorem quadH_addAssign_ok_couple (x y : String) :
    quadH (couple fun s a => a = .ok s ∧ 0 ≤ s x + s y ∧ s x + s y < WORD)
      (.addAssign x y) (.addAssign x y) (couple fun t b => b = .ok t) :=
  quadH_couple_lift_iff.mpr fun s a ⟨ha, h0, hlt⟩ => by
    subst ha
    rw [errK_ok, semR_addAssign_ok hlt, semC_addAssign, Int.emod_eq_of_lt h0 hlt]
    exact couple_singleton_iff.mpr rfl

theorem quadH_addAssign_panic_couple (x y : String) :
    quadH (couple fun s a => a = .ok s ∧ WORD ≤ s x + s y)
      (.addAssign x y) (.addAssign x y) (couple fun _ b => b = .error ()) :=
  quadH_couple_lift_iff.mpr fun s a ⟨ha, hge⟩ => by
    subst ha
    rw [errK_ok, semR_addAssign_err (by omega), semC_addAssign]
    exact couple_singleton_iff.mpr rfl

/-! ### Coupled loops across the two execution models -/

/-- A plain loop couples with an error-propagating loop whose coupled body never panics. -/
theorem loopSem_errLoopSem_couple {ε σ : Type} {r : StC → σ → Prop}
    {b : StC → Prop} {b' : σ → Prop}
    {step : StC → Set StC} {step' : σ → Set (Except ε σ)}
    (hguard : ∀ x u, r x u → (b x ↔ b' u))
    (hbody : ∀ x u, r x u → b x → b' u →
      couple (fun t a => ∃ v, a = .ok v ∧ r t v) (step x) (step' u)) :
    ∀ x u, r x u →
      couple (fun t a => ∃ v, a = .ok v ∧ r t v ∧ ¬ b t ∧ ¬ b' v)
        (loopSem b step x) (errLoopSem b' step' u) := by
  have auxL : ∀ n x u, r x u → ∀ t ∈ loopIter b step n x,
      ∃ a ∈ errLoopSem b' step' u, ∃ v, a = .ok v ∧ r t v ∧ ¬ b t ∧ ¬ b' v := by
    intro n
    induction n with
    | zero =>
      intro x u _ t ht
      rw [loopIter_zero] at ht
      exact absurd ht (Set.notMem_empty t)
    | succ n ih =>
      intro x u hr t ht
      by_cases hb : b x
      · have hb' : b' u := (hguard x u hr).mp hb
        rw [loopIter_succ_pos hb] at ht
        obtain ⟨w, hw, ht⟩ := mem_kleisli.mp ht
        obtain ⟨a₁, ha₁, v, rfl, hrv⟩ := (hbody x u hr hb hb').1 w hw
        obtain ⟨a, ha, hprop⟩ := ih w v hrv t ht
        refine ⟨a, ?_, hprop⟩
        rw [errLoopSem_pos hb']
        exact mem_kleisli.mpr ⟨.ok v, ha₁, by rwa [errK_ok]⟩
      · have hb' : ¬ b' u := fun h => hb ((hguard x u hr).mpr h)
        rw [loopIter_succ_neg hb, Set.mem_singleton_iff] at ht
        subst ht
        refine ⟨.ok u, ?_, u, rfl, hr, hb, hb'⟩
        rw [errLoopSem_neg hb']
        exact Set.mem_singleton _
  have auxR : ∀ n x u, r x u → ∀ a ∈ errLoopIter b' step' n u,
      ∃ t ∈ loopSem b step x, ∃ v, a = .ok v ∧ r t v ∧ ¬ b t ∧ ¬ b' v := by
    intro n
    induction n with
    | zero =>
      intro x u _ a ha
      rw [errLoopIter_zero] at ha
      exact absurd ha (Set.notMem_empty a)
    | succ n ih =>
      intro x u hr a ha
      by_cases hb' : b' u
      · have hb : b x := (hguard x u hr).mpr hb'
        rw [errLoopIter_succ_pos hb'] at ha
        obtain ⟨a₁, ha₁, ha⟩ := mem_kleisli.mp ha
        obtain ⟨w, hw, v, rfl, hrv⟩ := (hbody x u hr hb hb').2 a₁ ha₁
        rw [errK_ok] at ha
        obtain ⟨t, ht, hprop⟩ := ih w v hrv a ha
        refine ⟨t, ?_, hprop⟩
        rw [loopSem_unfold, if_pos hb]
        exact mem_kleisli.mpr ⟨w, hw, ht⟩
      · have hb : ¬ b x := fun h => hb' ((hguard x u hr).mp h)
        rw [errLoopIter_succ_neg hb', Set.mem_singleton_iff] at ha
        subst ha
        refine ⟨x, ?_, u, rfl, hr, hb, hb'⟩
        rw [loopSem_unfold, if_neg hb]
        exact Set.mem_singleton x
  intro x u hr
  constructor
  · intro t ht
    obtain ⟨n, ht⟩ := Set.mem_iUnion.mp ht
    obtain ⟨a, ha, hprop⟩ := auxL n x u hr t ht
    exact ⟨a, ha, hprop⟩
  · intro a ha
    obtain ⟨n, ha⟩ := Set.mem_iUnion.mp ha
    obtain ⟨t, ht, hprop⟩ := auxR n x u hr a ha
    exact ⟨t, ht, hprop⟩

/-- Coupled While across the two execution models, entered via `ok`. -/
theorem quadH_while_couple {r : StC → StR → Prop} {b : StC → Prop}
    {b' : StR → Prop} {c : CmdC} {c' : CmdR}
    (hguard : ∀ s u, r s u → (b s ↔ b' u))
    (hbody : ∀ s u, r s u → b s → b' u →
      couple (fun t a => ∃ v, a = .ok v ∧ r t v) (semC c s) (semR c' u)) :
    quadH (couple fun s a => ∃ u, a = .ok u ∧ r s u) (.while b c) (.while b' c')
      (couple fun t a => ∃ v, a = .ok v ∧ r t v ∧ ¬ b t ∧ ¬ b' v) :=
  quadH_couple_lift_iff.mpr fun s a ⟨u, ha, hr⟩ => by
    subst ha
    rw [errK_ok, semC_while, semR_while]
    exact loopSem_errLoopSem_couple hguard hbody s u hr

end RelOL

/-! ## Refinement across the two execution models -/

namespace RelOL

/-- Every C outcome from an in-range store is matched by an `ok` Rust outcome. -/
def refines (c : CmdC) (c' : CmdR) : Prop :=
  ∀ s : StC, InRange s → ∀ t ∈ semC c s, Except.ok t ∈ semR c' s

/-- Refinement is a ∀∃ quadruple of the logic. -/
theorem refines_iff_quadH {c : CmdC} {c' : CmdR} :
    refines c c' ↔
      quadH (coupleL fun s a => a = .ok s ∧ InRange s) c c' (coupleL fun t b => b = .ok t) := by
  rw [quadH, semLiftC, semLiftR, quadSem_coupleL_lift_iff]
  constructor
  · rintro h s a ⟨rfl, hs⟩ t ht
    exact ⟨.ok t, h s hs t ht, rfl⟩
  · intro h s hs t ht
    obtain ⟨b, hb, rfl⟩ := h s (.ok s) ⟨rfl, hs⟩ t ht
    exact hb

theorem refines_assign (x : String) (v : Int) :
    refines (.assign x fun _ => v) (.assign x fun _ => v) := by
  rintro s - t ht
  simp only [semC_assign, Set.mem_singleton_iff] at ht
  subst ht
  rfl

end RelOL

/-! ## A certified translation bug: `x += y` wraps in C and panics in Rust -/

namespace RelOL

def cProg : CmdC := .addAssign "x" "y"

def rProg : CmdR := .addAssign "x" "y"

/-- The same in-range store on both sides, with `x + y` overflowing the word. -/
def preOvf : RAssn StC (Except Unit StR) :=
  atom fun s b => b = .ok s ∧ s "x" + s "y" ≥ WORD ∧ InRange s

def s₀ : StC := stv 200 100

theorem inRange_s₀ : InRange s₀ := by
  simp [InRange, s₀, WORD]

theorem preOvf_sat : preOvf {s₀} {Except.ok s₀} := by
  rw [preOvf, atom_singleton_iff]
  exact ⟨rfl, by simp [s₀, WORD], inRange_s₀⟩

/-- Exhaustive certificate (Conseq + the panic axiom): the C side computes while
*every* Rust outcome is the panic. -/
theorem translation_bug_exhaustive :
    quadH preOvf cProg rProg (atom fun _ b => b = .error ()) :=
  quadSem_consequence (atom_mono fun _ _ h => ⟨h.1, h.2.1⟩) (quadH_addAssign_panic "x" "y")
    fun _ _ h => h

theorem translation_bug :
    quadH preOvf cProg rProg ((atom fun _ b => b = .error ()) ⊕ₒ ⊤ₒ) :=
  fun m m' h => oplus_left_top (translation_bug_exhaustive m m' h)

/-- The wrapped C outcome is an orphan: no Rust outcome is `ok`. -/
def ovfCert : OrphanCert (semLiftC cProg) (semLiftR rProg) (fun t b => b = .ok t) where
  s₀ := s₀
  s₀' := .ok s₀
  t := Function.update s₀ "x" 44
  reach := by symexecH [cProg, s₀]
  orphan := by symexecH [rProg, s₀]

theorem not_refines : ¬ refines cProg rProg := fun h =>
  ovfCert.refutes (coupleL_singleton_iff.mpr ⟨rfl, inRange_s₀⟩) (refines_iff_quadH.mp h)

/-- The contrast row: without overflow the translation is correct, over *all* such stores
at once (Conseq + the ok axiom, coupling tier). -/
theorem correct_translation :
    quadH (couple fun s a => a = .ok s ∧ InRange s ∧ s "x" + s "y" < WORD)
      cProg rProg (couple fun t b => b = .ok t) :=
  quadSem_consequence
    (couple_mono fun _ _ h => ⟨h.1, by have := h.2.1; unfold InRange at this; omega, h.2.2⟩)
    (quadH_addAssign_ok_couple "x" "y") fun _ _ h => h

end RelOL

/-! ## The translation bug inside a loop: the panic aborts the Rust loop -/

namespace RelOL

def gLoop : StC → Prop := fun s => s "i" < 2

def loopBodyC : CmdC := .seq (.addAssign "x" "y") (.assign "i" fun s => s "i" + 1)

def loopBodyR : CmdR := .seq (.addAssign "x" "y") (.assign "i" fun s => s "i" + 1)

/-- `i := 0; while (i < 2) { x += y; i := i + 1 }`, with wrapping addition. -/
def cLoopC : CmdC := .seq (.assign "i" fun _ => 0) (.while gLoop loopBodyC)

/-- The same program with checked addition. -/
def cLoopR : CmdR := .seq (.assign "i" fun _ => 0) (.while gLoop loopBodyR)

/-- Exhaustive certificate: C runs both iterations (wrapping at the first), while the first
checked addition panics and the panic propagates through the rest of the Rust loop. -/
theorem translation_loop_bug :
    quadH (exactly {s₀} {.ok s₀}) cLoopC cLoopR (atom fun t b => t "x" = 144 ∧ b = .error ()) := by
  rintro m m' ⟨rfl, rfl⟩
  symexecH [cLoopC, cLoopR, loopBodyC, loopBodyR, gLoop, s₀]

def loopCert : OrphanCert (semLiftC cLoopC) (semLiftR cLoopR) (fun t b => b = .ok t) where
  s₀ := s₀
  s₀' := .ok s₀
  t := Function.update (Function.update (Function.update (Function.update
    (Function.update s₀ "i" 0) "x" 44) "i" 1) "x" 144) "i" 2
  reach := by symexecH [cLoopC, loopBodyC, gLoop, s₀]
  orphan := by symexecH [cLoopR, loopBodyR, gLoop, s₀]

theorem not_refines_loop : ¬ refines cLoopC cLoopR := fun h =>
  loopCert.refutes (coupleL_singleton_iff.mpr ⟨rfl, inRange_s₀⟩) (refines_iff_quadH.mp h)

end RelOL
