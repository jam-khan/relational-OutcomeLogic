import RelationalOutcomeLogic.Generic.Asynchronous
import RelationalOutcomeLogic.Generic.ProofSystem
import RelationalOutcomeLogic.Prob.Assertions

/-!
# The probabilistic while-language

Commands with sampling, normalization and mass preservation, and the one-sided
pRHL rules.
-/

universe u

/-!
## The probabilistic while-language

Commands, loops and rules are the generic ones over `Weight`. `assign` and
`sample` are primitive actions. A `Normalized` command samples only from
probability kernels and has no additive choice: each run is then a
subprobability, and a loop-free run keeps all mass. Input weights are raw.
-/

namespace RelOL.Prob

open scoped ENNReal

/-- Probabilistic commands. -/
abbrev Cmd (α : Type u) := Generic.Cmd Weight α

export Generic (sem LoopFree sem_act sem_choice sem_while sem_ite_pos sem_ite_neg
  sem_guarded_unroll quad quad_consequence quad_skip quad_seq quad_swap quad_split quad_empty
  quad_choice quad_disj refute_quad
  loopIter loopSem loopIter_mono_succ loopIter_monotone loopIter_le_loopSem loopSem_eq_iSup
  loopSem_eq_iSup_succ loopHom loopHom_apply loopSem_le loopSem_eq_lfp guardedDouble
  loopSem_guardedDouble SumConverges SumConverges.consequence SumConverges.and
  SumConverges.exactly bind_loopSem_eq_osum quad_while_fam
  boundedSteps quad_boundedSteps quad_boundedSteps_invariant boundedRec quad_boundedRec
  quad_recursion quad_recursion_family
  prhl prhl_iff_quad prhl_skip prhl_consequence prhl_seq quad_couple prhl_symm
  quad_couple_symm prhl_case prhl_false quad_couple_choice prhl_ite prhl_ite_left
  prhl_ite_right prhl_while quad_couple_while prhl_while_async quad_couple_while_async
  lifted lifted_pure lifted_add quad_lifted quad_lifted_iff quad_lifted_swap quad_lifted_while
  RankedObservation RankedObservation.sound reconstructionPair reconstructionPair_pure
  quad_reconstruction_of_observations quad_reconstruct_while_ranked)

export Algebra.Weighted (loopIter_zero loopIter_succ_pos loopIter_succ_neg loopSem_pos
  loopSem_neg loopIter_eq_of_rank loopIter_support_invariant loopSem_support_invariant
  loopSem_apply_eq_zero_of_guard bind_loopIter_le_observer bind_loopSem_ranked
  pushforward_loopSem bind_loopSem_reconstruction AsyncSchedule AsyncSchedule.kernel
  AsyncSchedule.isCoupling_loop AsyncSchedule.swap AsyncSchedule.sync coupled_loop_async
  coupled_loop supportedIn_iff)

export OutcomeModel (SupportedIn)

variable {α : Type u}

namespace Cmd

/-- Draw the next state from a kernel. -/
def sample (k : α → Weight α) : Cmd α := .act k

/-- Every primitive is a probability kernel, and there is no additive choice. -/
def Normalized : Cmd α → Prop
  | .skip => True
  | .act k => ∀ s, Weight.IsProbability (k s)
  | .seq c d => Normalized c ∧ Normalized d
  | .ite _ c d => Normalized c ∧ Normalized d
  | .choice _ _ => False
  | .while _ c => Normalized c

@[simp] theorem normalized_assign (f : α → α) : Normalized (.assign f : Cmd α) :=
  fun s => Weight.isProbability_pure (f s)

@[simp] theorem normalized_sample {k : α → Weight α} :
    (sample k).Normalized ↔ ∀ s, Weight.IsProbability (k s) := Iff.rfl

end Cmd

noncomputable section

@[simp] theorem sem_skip (s : α) : sem (.skip : Cmd α) s = Weight.pure s := rfl

@[simp] theorem sem_assign (f : α → α) (s : α) :
    sem (.assign f : Cmd α) s = Weight.pure (f s) := rfl

@[simp] theorem sem_sample (k : α → Weight α) (s : α) : sem (Cmd.sample k) s = k s := rfl

@[simp] theorem sem_seq (c d : Cmd α) (s : α) :
    sem (.seq c d) s = Weight.bind (sem c s) (sem d) := rfl

/-- Run a command on an input weight. -/
def semLift (c : Cmd α) (μ : Weight α) : Weight α := Weight.bind μ (sem c)

@[simp] theorem semLift_pure (c : Cmd α) (s : α) :
    semLift c (Weight.pure s) = sem c s := Weight.pure_bind s (sem c)

@[simp] theorem semLift_skip (μ : Weight α) : semLift .skip μ = μ := Weight.bind_pure μ

@[simp] theorem semLift_seq (c d : Cmd α) (μ : Weight α) :
    semLift (.seq c d) μ = semLift d (semLift c μ) :=
  (Weight.bind_assoc μ (sem c) (sem d)).symm

@[simp] theorem semLift_zero (c : Cmd α) : semLift c 0 = 0 := Weight.zero_bind (sem c)

theorem semLift_add (c : Cmd α) (μ ν : Weight α) :
    semLift c (μ + ν) = semLift c μ + semLift c ν := Weight.add_bind μ ν (sem c)

theorem semLift_smul (c : Cmd α) (r : ℝ≥0∞) (μ : Weight α) :
    semLift c (r • μ) = r • semLift c μ := Weight.smul_bind r μ (sem c)

/-! ### Loops -/

theorem loopIter_isSubprob (g : α → Prop) (k : α → Weight α)
    (hk : ∀ s, Weight.IsSubprob (k s)) (n : ℕ) (s : α) :
    Weight.IsSubprob (loopIter g k n s) := by
  induction n generalizing s with
  | zero => exact Weight.isSubprob_zero
  | succ n ih =>
    by_cases hg : g s
    · rw [loopIter_succ_pos hg]
      exact (hk s).bind ih
    · rw [loopIter_succ_neg hg]
      exact Weight.isSubprob_pure s

/-- A loop of subprobability kernels is a subprobability kernel. -/
theorem loopSem_isSubprob (g : α → Prop) (k : α → Weight α)
    (hk : ∀ s, Weight.IsSubprob (k s)) (s : α) : Weight.IsSubprob (loopSem g k s) :=
  Weight.IsSubprob.iSup (fun _ _ h => loopIter_monotone g k h s)
    (fun n => loopIter_isSubprob g k hk n s)

/-- A loop whose guard never fails has no terminating weight. -/
@[simp] theorem loopSem_true (k : α → Weight α) : loopSem (fun _ => True) k = 0 :=
  Generic.loopSem_true k

theorem sem_while_pos {g : α → Prop} {s : α} (h : g s) (c : Cmd α) :
    sem (.while g c) s = semLift (.while g c) (sem c s) := loopSem_pos h _

theorem sem_while_neg {g : α → Prop} {s : α} (h : ¬ g s) (c : Cmd α) :
    sem (.while g c) s = Weight.pure s := loopSem_neg h _

@[simp] theorem sem_while_true (c : Cmd α) (s : α) :
    sem (.while (fun _ => True) c) s = 0 := congrFun (Generic.sem_while_true c) s

/-! ### Mass -/

/-- A normalized command yields a subprobability from each state. -/
theorem sem_isSubprob {c : Cmd α} (hc : c.Normalized) (s : α) :
    Weight.IsSubprob (sem c s) := by
  induction c generalizing s with
  | skip => exact Weight.isSubprob_pure s
  | act k => exact (hc s).isSubprob
  | seq c d ihc ihd => exact (ihc hc.1 s).bind (ihd hc.2)
  | ite g c d ihc ihd =>
    by_cases h : g s
    · simpa only [sem_ite_pos h] using ihc hc.1 s
    · simpa only [sem_ite_neg h] using ihd hc.2 s
  | choice _ _ _ _ => exact hc.elim
  | «while» g c ih => exact loopSem_isSubprob g (sem c) (ih hc) s

theorem semLift_mass_le {c : Cmd α} (hc : c.Normalized) (μ : Weight α) :
    Weight.mass (semLift c μ) ≤ Weight.mass μ :=
  Weight.mass_bind_le_mass μ (sem c) fun s _ => sem_isSubprob hc s

theorem semLift_isSubprob {c : Cmd α} (hc : c.Normalized) {μ : Weight α}
    (hμ : Weight.IsSubprob μ) : Weight.IsSubprob (semLift c μ) :=
  hμ.bind (sem_isSubprob hc)

/-- A normalized loop-free command keeps all mass. -/
theorem sem_isProbability {c : Cmd α} (hc : c.Normalized) (hl : LoopFree c) (s : α) :
    Weight.IsProbability (sem c s) := by
  induction c generalizing s with
  | skip => exact Weight.isProbability_pure s
  | act k => exact hc s
  | seq c d ihc ihd => exact (ihc hc.1 hl.1 s).bind (ihd hc.2 hl.2)
  | ite g c d ihc ihd =>
    by_cases h : g s
    · simpa only [sem_ite_pos h] using ihc hc.1 hl.1 s
    · simpa only [sem_ite_neg h] using ihd hc.2 hl.2 s
  | choice _ _ _ _ => exact hc.elim
  | «while» _ _ _ => exact hl.elim

theorem semLift_mass_eq {c : Cmd α} (hc : c.Normalized) (hl : LoopFree c) (μ : Weight α) :
    Weight.mass (semLift c μ) = Weight.mass μ :=
  Weight.mass_bind_of_isProbability μ (sem c) fun s _ => sem_isProbability hc hl s

/-! ### Rules -/

variable {β : Type u}

/-- A common scalar factor passes through both programs. -/
theorem quad_scale (r : ℝ≥0∞) {P Q : RAssn α β} {k : α → Weight α} {l : β → Weight β}
    (h : quad P k l Q) : quad (scale r P) k l (scale r Q) := by
  rintro _ _ ⟨μ, ν, rfl, rfl, hp⟩
  change scale r Q (Weight.bind (r • μ) k) (Weight.bind (r • ν) l)
  rw [Weight.smul_bind, Weight.smul_bind]
  exact scale_intro r (h μ ν hp)

end

end RelOL.Prob

/-! ## Probability rules derived in the command calculus -/

namespace RelOL.Generic.Derives

open scoped ENNReal

variable {α β : Type u} {R S : α → β → Prop} {g : α → Prop} {h : β → Prop}
variable {c c' : Prob.Cmd α} {d d' : Prob.Cmd β}

/-- Paired lossless trials preserve any prescribed input masses. -/
theorem sample_mass {k : α → Weight α} {l : β → Weight β} {p q : ℝ≥0∞}
    (left : ∀ a, Weight.IsProbability (k a)) (right : ∀ b, Weight.IsProbability (l b)) :
    Derives (Prob.massEq p q) (.act k) (.act l) (Prob.massEq p q) :=
  act fun μ ν hp =>
    ⟨(Weight.mass_bind_of_isProbability μ k (fun a _ => left a)).trans hp.1,
     (Weight.mass_bind_of_isProbability ν l (fun b _ => right b)).trans hp.2⟩

/-- Pull terminal costs backward through a pair of trials. -/
theorem sample_expectation {k : α → Weight α} {l : β → Weight β}
    {f u : α → ℝ≥0∞} {j v : β → ℝ≥0∞} {p q : ℝ≥0∞}
    (left : ∀ a, Weight.expectation (k a) f ≤ u a)
    (right : ∀ b, Weight.expectation (l b) j ≤ v b) :
    Derives (Prob.expectationLe u v p q) (.act k) (.act l) (Prob.expectationLe f j p q) := by
  apply act
  intro μ ν hin
  simp only [Prob.expectationLe, Weight.outcome_bind, Weight.expectation_bind]
  exact ⟨(Weight.expectation_mono_on_support μ (fun a _ => left a)).trans hin.1,
    (Weight.expectation_mono_on_support ν (fun b _ => right b)).trans hin.2⟩

/-- A sample against skip needs unit mass and the relation on every possible draw. -/
theorem sample_left {k : α → Weight α} (lossless : ∀ a, Weight.IsProbability (k a))
    (step : ∀ a b, R a b → ∀ t ∈ Weight.support (k a), S t b) :
    Derives (couple R) (.act k) .skip (couple S) := by
  apply act_left
  intro μ ν hc
  have out := Algebra.Weighted.Coupled.bind hc k Weight.pure (R := R) (S := S)
    (fun a b r => Algebra.Weighted.Coupled.pure_right_iff.mpr ⟨lossless a, step a b r⟩)
  rwa [Weight.bind_pure] at out

/-- Right-only sampling has the symmetric losslessness obligation. -/
theorem sample_right {l : β → Weight β} (lossless : ∀ b, Weight.IsProbability (l b))
    (step : ∀ a b, R a b → ∀ t ∈ Weight.support (l b), S a t) :
    Derives (couple R) .skip (.act l) (couple S) := by
  apply act_right
  intro μ ν hc
  have out := Algebra.Weighted.Coupled.bind hc Weight.pure l (R := R) (S := S)
    (fun a b r => Algebra.Weighted.Coupled.pure_left_iff.mpr ⟨lossless b, step a b r⟩)
  rwa [Weight.bind_pure] at out

/-- Synchronize conditionals by partitioning the input joint on its guard. -/
theorem couple_ite (sync : ∀ a b, R a b → (g a ↔ h b))
    (yes : Derives (couple fun a b => R a b ∧ g a ∧ h b) c d (couple S))
    (no : Derives (couple fun a b => R a b ∧ ¬ g a ∧ ¬ h b) c' d' (couple S)) :
    Derives (couple R) (.ite g c c') (.ite h d d') (couple S) :=
  consequence (Prob.couple_partition sync)
    (ite (Prob.couple_onSupport fun _ _ r => r.2)
      (Prob.couple_onSupport fun _ _ r => r.2) yes no) (couple_split S)

/-- Synchronized loop coupling from the family rule. Restriction supplies
the active and exit joints, and countable summation combines the exits. -/
theorem couple_while (sync : ∀ a b, R a b → (g a ↔ h b))
    (body : Derives (couple fun a b => R a b ∧ g a ∧ h b) c d (couple R)) :
    Derives (couple R) (.while g c) (.while h d)
      (couple fun a b => R a b ∧ ¬ g a ∧ ¬ h b) :=
  while_closed (Prob.couple_partition sync)
    (Prob.couple_onSupport fun _ _ r => r.2) (Prob.couple_onSupport fun _ _ r => r.2)
    body

/-- Use an explicit invariant between a stronger entry relation and a weaker
exit relation. Only the body premise is a program judgment. -/
theorem couple_while_inv (I : α → β → Prop)
    (init : ∀ a b, R a b → I a b)
    (sync : ∀ a b, I a b → (g a ↔ h b))
    (body : Derives (couple fun a b => I a b ∧ g a ∧ h b) c d (couple I))
    (exit : ∀ a b, I a b → ¬ g a → ¬ h b → S a b) :
    Derives (couple R) (.while g c) (.while h d) (couple S) :=
  consequence (couple_mono init) (couple_while sync body)
    (couple_mono fun a b r => exit a b r.1 r.2.1 r.2.2)

/-- Verify a proposed output law by a local recurrence and a decreasing rank.
The invariant adds the exits so far to the predicted output of the remaining
states. The rank makes that remainder zero after finitely many rounds. -/
theorem while_ranked (g : α → Prop) (k out : α → Weight α) (rank : α → ℕ)
    (body : ∀ μ, Derives (exactly μ μ) c c (exactly (Weight.bind μ k) (Weight.bind μ k)))
    (step : ∀ a, g a → Weight.bind (k a) out = out a)
    (exit : ∀ a, ¬ g a → out a = Weight.pure a)
    (decr : ∀ a, g a → ∀ b ∈ Weight.support (k a), rank b < rank a) (s : α) :
    Derives (exactly (Weight.pure s) (Weight.pure s)) (.while g c) (.while g c)
      (exactly (out s) (out s)) := by
  let r : ℕ → Weight α := Nat.rec (Weight.pure s)
    (fun _ μ => Weight.bind (Weight.restrict μ g) k)
  let m := fun n => Weight.restrict (r n) g
  let e := fun n => Weight.restrict (r n) (fun a => ¬ g a)
  have partition (n) : m n + e n = r n := Weight.restrict_add_compl _ _
  have next (n) : Weight.bind (m n) k = r (n + 1) := rfl
  have running (n) : OutcomeModel.SupportedIn g (m n) :=
    (Algebra.Weighted.supportedIn_iff _ _).mpr fun a ha =>
      ((Weight.mem_support_restrict_iff _ _ _).mp ha).2
  have stopped (n) : OutcomeModel.SupportedIn (fun a => ¬ g a) (e n) :=
    (Algebra.Weighted.supportedIn_iff _ _).mpr fun a ha =>
      ((Weight.mem_support_restrict_iff _ _ _).mp ha).2
  have budget (n) : ∀ a ∈ Weight.support (r n), rank a + n ≤ rank s := by
    induction n with
    | zero =>
      change ∀ a ∈ Weight.support (Weight.pure s), rank a + 0 ≤ rank s
      simp
    | succ n ih =>
      intro b hb
      rw [← next, Weight.mem_support_bind_iff] at hb
      obtain ⟨a, ha, hab⟩ := hb
      obtain ⟨ha', hg⟩ := (Weight.mem_support_restrict_iff _ _ _).mp ha
      have lower := decr a hg b hab
      have bound := ih a ha'
      omega
  have inv (n) : OutcomeModel.psum e n + Weight.bind (r n) out = out s := by
    induction n with
    | zero =>
      change 0 + Weight.bind (Weight.pure s) out = out s
      rw [Weight.pure_bind, zero_add]
    | succ n ih =>
      have hm : Weight.bind (m n) out = Weight.bind (r (n + 1)) out := by
        rw [← next, Weight.bind_assoc]
        exact bind_congr_of_supportedIn (running n) (fun a ha => (step a ha).symm)
      have he : Weight.bind (e n) out = e n :=
        (bind_congr_of_supportedIn (stopped n) (l := Weight.pure) exit).trans (Weight.bind_pure _)
      rw [← partition n, Weight.add_bind, hm, he, add_comm _ (e n), ← add_assoc] at ih
      exact ih
  have total : OutcomeModel.osum e = out s := by
    have done : r (rank s + 1) = 0 := by
      funext a
      change r (rank s + 1) a = 0
      by_contra ha
      have := budget (rank s + 1) a ha
      omega
    apply le_antisymm
    · exact iSup_le fun n a => le_self_add.trans (congrFun (inv n) a).le
    · have eq := inv (rank s + 1)
      rw [done, Weight.zero_bind, add_zero] at eq
      exact eq.ge.trans (le_iSup (OutcomeModel.psum e) (rank s + 1))
  have parts (n) : OutcomeModel.add (m n) (e n) = r n := partition n
  have proof := while_exact (g := g) (h := g) (c := c) (d := c) m e m e
    (fun n => ⟨running n, running n⟩) (fun n => ⟨stopped n, stopped n⟩) (fun n => by
      have layer := body (m n)
      rw [next n, ← parts (n + 1)] at layer
      exact layer)
  rw [parts 0, total] at proof
  exact proof

/-- Common scaling is indexed splitting with one scaled summand.
This keeps the command syntax intact, even for nested loops. -/
theorem scale {P Q : Prob.RAssn α β} (r : ℝ≥0∞) (proof : Derives P c d Q) :
    Derives (Prob.scale r P) c d (Prob.scale r Q) := by
  refine consequence ?_ (splitFam (ι := PUnit) (P := fun _ => P) (Q := fun _ => Q)
    (L := fun f => r • f PUnit.unit) (R := fun f => r • f PUnit.unit)
    (fun k f => Weight.smul_bind r (f PUnit.unit) k)
    (fun k f => Weight.smul_bind r (f PUnit.unit) k) (fun _ => proof)) ?_
  · rintro _ _ ⟨μ, ν, rfl, rfl, hp⟩
    exact ⟨fun _ => μ, fun _ => ν, rfl, rfl, fun _ => hp⟩
  · rintro _ _ ⟨f, j, rfl, rfl, hq⟩
    exact Prob.scale_intro r (hq PUnit.unit)

end RelOL.Generic.Derives

/-!
## One-sided pRHL rules

One program moves while the other stays put. Coupling against a point mass
needs total mass one on the moving side, so a one-sided loop must be lossless
on the relevant starts; a lossless body is not enough.
-/

namespace RelOL.Prob

variable {α β : Type u} {R S : α → β → Prop}

/-- The command keeps total mass one from the given starts. -/
def LosslessOn (P : α → Prop) (c : Cmd α) : Prop :=
  ∀ a, P a → Weight.IsProbability (sem c a)

/-- Two-sided assignment rule. -/
theorem prhl_assign (f : α → α) (g : β → β) (h : ∀ a b, R a b → S (f a) (g b)) :
    prhl R (sem (.assign f : Cmd α)) (sem (.assign g : Cmd β)) S :=
  fun a b hab => Coupled.pure (h a b hab)

/-- Two-sided sampling rule from pointwise couplings. -/
theorem prhl_sample (k : α → Weight α) (l : β → Weight β)
    (h : ∀ a b, R a b → Coupled S (k a) (l b)) :
    prhl R (sem (Cmd.sample k)) (sem (Cmd.sample l)) S := h

/-- Left assignment rule. -/
theorem prhl_assign_left (f : α → α) (h : ∀ a b, R a b → S (f a) b) :
    prhl R (sem (.assign f : Cmd α)) (sem .skip) S :=
  fun a b hab => Coupled.pure (h a b hab)

/-- Right assignment rule. -/
theorem prhl_assign_right (f : β → β) (h : ∀ a b, R a b → S a (f b)) :
    prhl R (sem .skip) (sem (.assign f : Cmd β)) S :=
  prhl_symm (prhl_assign_left (R := fun b a => R a b) (S := fun b a => S a b) f
    fun b a hab => h a b hab)

/-- Left sampling rule for lossless kernels. -/
theorem prhl_sample_left (k : α → Weight α) (hk : ∀ a, Weight.IsProbability (k a))
    (h : ∀ a b, R a b → ∀ t ∈ Weight.support (k a), S t b) :
    prhl R (sem (Cmd.sample k)) (sem .skip) S :=
  fun a b hab => Coupled.pure_right_iff.mpr ⟨hk a, h a b hab⟩

/-- Right sampling rule for lossless kernels. -/
theorem prhl_sample_right (k : β → Weight β) (hk : ∀ b, Weight.IsProbability (k b))
    (h : ∀ a b, R a b → ∀ t ∈ Weight.support (k b), S a t) :
    prhl R (sem .skip) (sem (Cmd.sample k)) S :=
  prhl_symm (prhl_sample_left (R := fun b a => R a b) (S := fun b a => S a b) k hk
    fun b a hab => h a b hab)

/-- Semantic extension rule for a left-only loop that is lossless on related starts. -/
theorem prhl_while_left (g : α → Prop) {c : Cmd α}
    (hbody : prhl (fun a b => R a b ∧ g a) (sem c) (sem .skip) R)
    (hloss : LosslessOn (fun a => ∃ b, R a b) (.while g c)) :
    prhl R (sem (.while g c)) (sem .skip) (fun a b => R a b ∧ ¬ g a) := fun a b hab =>
  Coupled.pure_right_iff.mpr ⟨hloss a ⟨b, hab⟩, fun t ht =>
    loopSem_support_invariant g (sem c) (fun x => R x b)
      (fun x hxb hg y hy => (Coupled.pure_right_iff.mp (hbody x b ⟨hxb, hg⟩)).2 y hy)
      a hab t ht⟩

/-- Semantic extension rule for a right-only loop that is lossless on related starts. -/
theorem prhl_while_right (g : β → Prop) {d : Cmd β}
    (hbody : prhl (fun a b => R a b ∧ g b) (sem .skip) (sem d) R)
    (hloss : LosslessOn (fun b => ∃ a, R a b) (.while g d)) :
    prhl R (sem .skip) (sem (.while g d)) (fun a b => R a b ∧ ¬ g b) :=
  prhl_symm (prhl_while_left (R := fun b a => R a b) g (prhl_symm hbody) hloss)

-- Keep general loops folded. A false guard and known divergence are safe to simplify.
attribute [relol_symexec] semLift_pure semLift_seq semLift_skip semLift_add semLift_smul
  semLift_zero sem_skip sem_assign sem_sample sem_act sem_seq sem_choice
  sem_while_neg sem_while_true
  Weight.outcome_add Weight.outcome_empty Weight.outcome_bind Weight.outcome_pure
  Weight.zero_bind Weight.bind_zero Weight.pure_bind Weight.bind_pure Weight.add_bind
  Weight.smul_bind Weight.mass_pure Weight.mass_add Weight.mass_smul Weight.mass_zero
  Weight.expectation_pure Weight.expectation_add Weight.expectation_smul Weight.expectation_zero
  atom_pure_iff atomW_pure_iff one_smul zero_smul smul_smul zero_add add_zero one_mul mul_one
  Bool.not_true Bool.not_false

end RelOL.Prob
