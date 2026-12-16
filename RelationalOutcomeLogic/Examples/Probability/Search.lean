import RelationalOutcomeLogic.Tactics
import Mathlib.Tactic.NormNum

/-!
# Randomized search

The full scan consumes all trials and records whether any succeeded. The
early-exit search stops after the first success. A ranked derivation and an
asynchronous alignment both establish the quantitative answer contract.
The alignment also witnesses where early exit saves trials.
Reusing one random draw breaks the same contract (`cached_outcome_spec_refuted`).

The two correct programs use independent trials. The model omits arrays, an
external random-number generator, machine arithmetic and physical runtime.
-/

namespace RelOL.Prob.Search

open scoped ENNReal

noncomputable section

abbrev State := ℕ × Bool

/-- A normalized Bernoulli trial, allowing deterministic boundary cases. -/
structure Trial where
  miss : ℝ≥0∞
  hit : ℝ≥0∞
  normalized : miss + hit = 1

/-- The found flag is sticky; each trial consumes one unit of budget. -/
def draw (T : Trial) (s : State) : Weight State :=
  T.miss • Weight.pure (s.1 - 1, s.2) + T.hit • Weight.pure (s.1 - 1, true)

theorem draw_isProbability (T : Trial) (s : State) : Weight.IsProbability (draw T s) := by
  change Weight.mass (draw T s) = 1
  simpa only [draw, Weight.mass_add, Weight.mass_smul, Weight.mass_pure, mul_one]
    using T.normalized

def body (T : Trial) : Cmd State := .sample (draw T)

def fullGuard (s : State) : Prop := 0 < s.1

def earlyGuard (s : State) : Prop := 0 < s.1 ∧ s.2 = false

def full (T : Trial) : Cmd State := .while fullGuard (body T)

def early (T : Trial) : Cmd State := .while earlyGuard (body T)

/-- A fresh search starts with no previously found success. -/
def seed (n : ℕ) : Weight State := Weight.pure (n, false)

/-- The externally visible result forgets how many trials remain. -/
def observe (μ : Weight State) : Weight Bool :=
  pushforward Prod.snd μ

def observed (c : Cmd State) (μ : Weight State) : Weight Bool := observe (semLift c μ)

@[simp] theorem observe_zero : observe 0 = 0 := Weight.zero_bind _

@[simp] theorem observe_pure (s : State) : observe (Weight.pure s) = Weight.pure s.2 :=
  Weight.pure_bind _ _

theorem observe_add (μ ν : Weight State) : observe (μ + ν) = observe μ + observe ν :=
  Weight.add_bind _ _ _

theorem observe_smul (r : ℝ≥0∞) (μ : Weight State) : observe (r • μ) = r • observe μ :=
  Weight.smul_bind _ _ _

@[simp] theorem observed_seed (c : Cmd State) (n : ℕ) :
    observed c (seed n) = observe (sem c (n, false)) := by
  simp only [observed, seed, semLift_pure]

/-- Success probability, written recursively to include probability-zero boundaries. -/
def successMass (T : Trial) : ℕ → ℝ≥0∞
  | 0 => 0
  | n + 1 => T.miss * successMass T n + T.hit

@[simp] theorem successMass_zero (T : Trial) : successMass T 0 = 0 := rfl

theorem successMass_succ (T : Trial) (n : ℕ) :
    successMass T (n + 1) = T.miss * successMass T n + T.hit := rfl

theorem failure_add_success (T : Trial) (n : ℕ) :
    T.miss ^ n + successMass T n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ', successMass_succ, ← add_assoc, ← mul_add, ih, mul_one, T.normalized]

@[simp] theorem full_sem_zero (T : Trial) (b : Bool) :
    sem (full T) (0, b) = Weight.pure (0, b) := by
  rw [full, sem_while_neg (g := fullGuard) (by simp [fullGuard])]

/-- Unfold one budgeted trial without changing the probability parameters. -/
theorem full_sem_succ (T : Trial) (n : ℕ) (b : Bool) :
    sem (full T) (n + 1, b) =
      T.miss • sem (full T) (n, b) + T.hit • sem (full T) (n, true) := by
  rw [full, sem_while_pos (g := fullGuard) (by simp [fullGuard])]
  change Weight.bind (draw T (n + 1, b)) (sem (full T)) = _
  simp only [draw, Weight.add_bind, Weight.smul_bind, Weight.pure_bind, Nat.add_sub_cancel]
  rfl

/-- Once success is found, the full scan only drains its budget. -/
theorem full_sem_true (T : Trial) (n : ℕ) :
    sem (full T) (n, true) = Weight.pure (0, true) := by
  induction n with
  | zero => exact full_sem_zero T true
  | succ n ih =>
      rw [full_sem_succ, ih, ← add_smul, T.normalized, one_smul]

/-- Exact output weights of a fresh full scan, including all deterministic boundary trials. -/
theorem full_sem_false (T : Trial) (n : ℕ) :
    sem (full T) (n, false) =
      T.miss ^ n • Weight.pure (0, false) + successMass T n • Weight.pure (0, true) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [full_sem_succ, ih, full_sem_true, smul_add, smul_smul, smul_smul,
        add_assoc, ← add_smul, successMass_succ, pow_succ']

/-- A finite full scan always returns a normalized distribution. -/
theorem full_isProbability (T : Trial) (s : State) : Weight.IsProbability (sem (full T) s) := by
  rcases s with ⟨n, b⟩
  cases b with
  | false =>
      change Weight.mass (sem (full T) (n, false)) = 1
      rw [full_sem_false, Weight.mass_add, Weight.mass_smul, Weight.mass_smul,
        Weight.mass_pure, Weight.mass_pure, mul_one, mul_one]
      exact failure_add_success T n
  | true =>
      rw [full_sem_true]
      exact Weight.isProbability_pure _

theorem observe_full_false (T : Trial) (n : ℕ) :
    observe (sem (full T) (n, false)) =
      T.miss ^ n • Weight.pure false + successMass T n • Weight.pure true := by
  rw [full_sem_false, observe_add, observe_smul, observe_smul, observe_pure, observe_pure]

theorem observed_full_seed (T : Trial) (n : ℕ) :
    observed (full T) (seed n) =
      T.miss ^ n • Weight.pure false + successMass T n • Weight.pure true := by
  rw [observed_seed, observe_full_false]

theorem observe_full_true (T : Trial) (n : ℕ) :
    observe (sem (full T) (n, true)) = Weight.pure true := by
  rw [full_sem_true, observe_pure]

/-- A fair trial for concrete quantitative certificates. -/
def Trial.fair : Trial where
  miss := 1 / 2
  hit := 1 / 2
  normalized := by
    rw [← ENNReal.add_div]
    norm_num only [one_add_one_eq_two]
    exact ENNReal.div_self (by norm_num) (by norm_num)

end

end RelOL.Prob.Search

/-!
## A full scan coupled to early-exit randomized search

Before the first success the implementations advance together. Afterwards the full
scan consumes its remaining budget while the successful search stays put. This
unilateral phase decreases the remaining budget. Exact output matching and a bound
on consumed trials follow from the mixed asynchronous loop rule.
-/

namespace RelOL.Prob.Search

noncomputable section

/-- Answers agree; early exit leaves at least as much budget, with equality before success. -/
def Related (s t : State) : Prop :=
  s.2 = t.2 ∧ s.1 ≤ t.1 ∧ (s.2 = false → s.1 = t.1)

theorem related_refl (s : State) : Related s s := ⟨rfl, le_rfl, fun _ => rfl⟩

theorem related_miss {s t : State} (h : Related s t) :
    Related (s.1 - 1, s.2) (t.1 - 1, t.2) :=
  ⟨h.1, Nat.sub_le_sub_right h.2.1 1, fun hb => congrArg (fun n => n - 1) (h.2.2 hb)⟩

theorem related_hit {s t : State} (h : Related s t) :
    Related (s.1 - 1, true) (t.1 - 1, true) := by
  refine ⟨rfl, Nat.sub_le_sub_right h.2.1 1, ?_⟩
  simp

/-- Couple the miss branches and hit branches using the same normalized trial. -/
theorem draw_related (T : Trial) {s t : State} (h : Related s t) :
    Coupled Related (draw T s) (draw T t) :=
  ((Coupled.pure (related_miss h)).smul T.miss).add
    ((Coupled.pure (related_hit h)).smul T.hit)

/-- Once success is recorded, further random trials only decrement the remaining budget. -/
theorem draw_seen_true (T : Trial) {s : State} (hs : s.2 = true) :
    draw T s = Weight.pure (s.1 - 1, true) := by
  rw [draw, hs, ← add_smul, T.normalized, one_smul]

/-- The scheduler needs joint and left-only steps; the optimized search never gets ahead. -/
def mode (p : State × State) : AsyncMode :=
  if p.1.1 = 0 then .done else if p.1.2 = true then .left else .both

theorem mode_left_iff (s t : State) :
    mode (s, t) = .left ↔ 0 < s.1 ∧ s.2 = true := by
  unfold mode
  split_ifs with hn hb <;> simp_all [Nat.pos_iff_ne_zero]

theorem mode_ne_right (s t : State) : mode (s, t) ≠ .right := by
  unfold mode
  split_ifs <;> decide

theorem mode_guards {s t : State} (h : Related s t) :
    match mode (s, t) with
    | .left => fullGuard s
    | .right => earlyGuard t
    | .both => fullGuard s ∧ earlyGuard t
    | .done => ¬ fullGuard s ∧ ¬ earlyGuard t := by
  by_cases hn : s.1 = 0
  · simp only [mode, if_pos hn]
    refine ⟨by simp [fullGuard, hn], ?_⟩
    intro ht
    have hsfalse : s.2 = false := h.1.trans ht.2
    have htzero : t.1 = 0 := (h.2.2 hsfalse).symm.trans hn
    exact (Nat.ne_of_gt ht.1) htzero
  · by_cases hb : s.2 = true
    · simp only [mode, if_neg hn, if_pos hb]
      exact Nat.pos_of_ne_zero hn
    · have hsfalse : s.2 = false := by cases hs : s.2 <;> simp_all
      have htfalse : t.2 = false := h.1.symm.trans hsfalse
      have hcount : s.1 = t.1 := h.2.2 hsfalse
      simp only [mode, if_neg hn, if_neg hb]
      exact ⟨Nat.pos_of_ne_zero hn, hcount ▸ Nat.pos_of_ne_zero hn, htfalse⟩

/-- A finite unilateral cleanup follows success; the rank is the full scan's budget. -/
def schedule (T : Trial) :
    AsyncSchedule Related fullGuard earlyGuard (sem (body T)) (sem (body T)) where
  mode := mode
  rank p := p.1.1
  guards := fun _ _ h => mode_guards h
  left := by
    intro s t h hm
    obtain ⟨hn, hb⟩ := (mode_left_iff s t).mp hm
    change Coupled (fun x y => Related x y ∧ x.1 < s.1) (draw T s) (Weight.pure t)
    rw [draw_seen_true T hb]
    apply Coupled.pure
    refine ⟨⟨hb.symm.trans h.1, ?_, ?_⟩, ?_⟩
    · exact (Nat.sub_le _ _).trans h.2.1
    · simp
    · omega
  right := by
    intro s t _ hm
    exact (mode_ne_right s t hm).elim
  both := fun _ _ h _ => draw_related T h

/-- Full-state correctness is obtained from the mixed asynchronous proof rule. -/
theorem full_early_prhl (T : Trial) :
    prhl Related (sem (full T)) (sem (early T))
      (fun s t => Related s t ∧ ¬ fullGuard s ∧ ¬ earlyGuard t) :=
  prhl_while_async (schedule T)

/-- The same derivation applies to arbitrary related input weights. -/
theorem full_early_quad (T : Trial) :
    quad (couple Related) (sem (full T)) (sem (early T))
      (couple (fun s t => Related s t ∧ ¬ fullGuard s ∧ ¬ earlyGuard t)) :=
  prhl_iff_quad.mp (full_early_prhl T)

/-- The actual product-loop witness is exposed for quantitative outcome splitting. -/
def outputJoint (T : Trial) (s : State) : Weight (State × State) :=
  loopSem (fun p => (schedule T).mode p ≠ .done) (schedule T).kernel (s, s)

theorem outputJoint_isCoupling (T : Trial) (s : State) :
    IsCoupling (fun x y => Related x y ∧ ¬ fullGuard x ∧ ¬ earlyGuard y)
      (sem (full T) s) (sem (early T) s) (outputJoint T s) :=
  (schedule T).isCoupling_loop (related_refl s)

theorem outputs_coupled (T : Trial) (s : State) :
    Coupled (fun x y => Related x y ∧ ¬ fullGuard x ∧ ¬ earlyGuard y)
      (sem (full T) s) (sem (early T) s) :=
  full_early_prhl T s s (related_refl s)

/-- The externally visible answer distributions agree, although final budgets may differ. -/
theorem observed_equal (T : Trial) (s : State) :
    observe (sem (full T) s) = observe (sem (early T) s) := by
  apply coupled_eq_iff.mp
  exact (outputs_coupled T s).bind (fun x => Weight.pure x.2) (fun y => Weight.pure y.2)
    (fun _ _ h => Coupled.pure h.1.1)

/-- Exact marginals transfer the full scan's termination proof to early exit. -/
theorem early_isProbability (T : Trial) (s : State) :
    Weight.IsProbability (sem (early T) s) := by
  change Weight.mass (sem (early T) s) = 1
  rw [← (outputs_coupled T s).mass_eq]
  exact full_isProbability T s

theorem observed_seed_equal (T : Trial) (n : ℕ) :
    observed (full T) (seed n) = observed (early T) (seed n) := by
  simp only [observed_seed]
  exact observed_equal T (n, false)

/-- Every supported trial outcome records exactly one saturating decrement. -/
theorem draw_remaining {T : Trial} {s t : State} (ht : t ∈ Weight.support (draw T s)) :
    t.1 = s.1 - 1 := by
  simp only [draw, Weight.support_add, Set.mem_union, Weight.mem_support_smul_iff,
    Weight.support_pure, Set.mem_singleton_iff] at ht
  rcases ht with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl

/-- Early exit cannot invent budget; its state really records a consumed prefix. -/
theorem early_remaining_le (T : Trial) (s : State) {t : State}
    (ht : t ∈ Weight.support (sem (early T) s)) : t.1 ≤ s.1 := by
  have h := loopSem_support_invariant earlyGuard (draw T) (fun x => x.1 ≤ s.1)
    (fun x hx _ y hy => by rw [draw_remaining hy]; exact (Nat.sub_le _ _).trans hx)
    s le_rfl t ht
  exact h.1

/-- Trials consumed from an initial budget, as recorded by the countdown state. -/
def consumed (initial : ℕ) (s : State) : ℕ := initial - s.1

theorem consumed_bound {s t : State} (h : Related s t) (n : ℕ) :
    consumed n t ≤ consumed n s := by
  unfold consumed
  exact Nat.sub_le_sub_left h.2.1 n

/-- Matching answers can be coupled with no more consumed trials on the early-exit side. -/
theorem cost_coupling (T : Trial) (n : ℕ) (b : Bool) :
    Coupled (fun s t => s.2 = t.2 ∧ consumed n t ≤ consumed n s ∧ consumed n s = n)
      (sem (full T) (n, b)) (sem (early T) (n, b)) := by
  apply (outputs_coupled T (n, b)).mono
  intro s t h
  have hs : s.1 = 0 := Nat.eq_zero_of_not_pos h.2.1
  exact ⟨h.1.1, consumed_bound h.1 n, by simp [consumed, hs]⟩

end

end RelOL.Prob.Search

/-!
## Quantitative outcome contract for early-exit search

Split the actual asynchronous joint by failure and success. Each branch retains
its probability, answer relation, and consumed-trial bound. This states more than
agreement of answers: it records the n-dependent failure probability and includes
the probability-zero success branch at budget zero.
-/

namespace RelOL.Prob.Search

open scoped ENNReal

noncomputable section

/-- Failure exhausts the budget on both sides. -/
def failureResult (n : ℕ) (s t : State) : Prop :=
  s.2 = false ∧ t.2 = false ∧ s.1 = 0 ∧ t.1 = 0 ∧
    consumed n s = n ∧ consumed n t = n

/-- Success permits early exit, with a coupled upper bound on the number of consumed trials. -/
def successResult (n : ℕ) (s t : State) : Prop :=
  s.2 = true ∧ t.2 = true ∧ consumed n t ≤ consumed n s ∧ consumed n s = n

/-- The two outcome classes retain exact masses as well as relational properties. -/
def resultSpec (T : Trial) (n : ℕ) : RAssn State State :=
  oplus
    (Generic.both (couple (failureResult n)) (massEq (T.miss ^ n) (T.miss ^ n)))
    (Generic.both (couple (successResult n)) (massEq (successMass T n) (successMass T n)))

/-! ### A derivation from trial probabilities and the countdown

The early search can return with any remaining budget. Its successful outputs
split into a hit on this trial and a later hit following a miss. The full
search puts all of that weight at remaining budget zero.
-/

private def earlyHits (T : Trial) : ℕ → Weight State
  | 0 => 0
  | n + 1 => T.miss • earlyHits T n + T.hit • Weight.pure (n, true)

private def scanLaw (T : Trial) (stop : Bool) (s : State) : Weight State :=
  if s.2 then Weight.pure (if stop then s.1 else 0, true)
  else T.miss ^ s.1 • Weight.pure (0, false) +
    if stop then earlyHits T s.1 else successMass T s.1 • Weight.pure (0, true)

private theorem scan_derivation (T : Trial) (stop : Bool) (s : State) :
    Generic.Derives (exactly (Weight.pure s) (Weight.pure s))
      (.while (if stop then earlyGuard else fullGuard) (body T))
      (.while (if stop then earlyGuard else fullGuard) (body T))
      (exactly (scanLaw T stop s) (scanLaw T stop s)) := by
  refine Generic.Derives.while_ranked _ (draw T) (scanLaw T stop) Prod.fst
    (fun μ => .act_exact μ μ _ _) ?_ ?_ ?_ s
  · rintro ⟨_ | n, b⟩ hg
    · cases stop <;> simp [fullGuard, earlyGuard] at hg
    · cases b
      · cases stop <;>
          simp [draw, Weight.add_bind, Weight.smul_bind, scanLaw, earlyHits, successMass_succ,
            smul_add, smul_smul, add_assoc, pow_succ', add_smul]
      · cases stop
        · simp only [draw, Weight.pure_bind, ← add_smul, T.normalized, one_smul]
          simp [scanLaw]
        · simp [earlyGuard] at hg
  · rintro ⟨_ | n, b⟩ hg
    · cases b <;> cases stop <;> simp [scanLaw, earlyHits]
    · cases stop <;> cases b <;> simp_all [fullGuard, earlyGuard, scanLaw]
  · intro a ha b hb
    rw [draw_remaining hb]
    cases stop <;> simp [fullGuard, earlyGuard] at ha <;> omega

private theorem hits_coupled (T : Trial) (n i : ℕ) :
    Coupled (successResult n) (successMass T i • Weight.pure (0, true)) (earlyHits T i) := by
  induction i with
  | zero =>
    rw [successMass_zero, zero_smul, earlyHits]
    exact Coupled.zero _
  | succ i ih =>
    rw [successMass_succ, add_smul, mul_smul, earlyHits]
    refine (ih.smul T.miss).add (Coupled.smul (Coupled.pure ?_) T.hit)
    exact ⟨rfl, rfl, by simp [consumed], by simp [consumed]⟩

/-- Derive the quantitative search contract with the original trial commands.
The guards and stopping times may differ. -/
theorem search_derivation (T : Trial) (n : ℕ) :
    Generic.Derives (exactly (seed n) (seed n)) (full T) (early T) (resultSpec T n) := by
  refine Generic.Derives.post (.pair (scan_derivation T false (n, false))
    (scan_derivation T true (n, false))) (Generic.exactly_entail_iff.mpr ?_)
  have miss : Coupled (failureResult n) (T.miss ^ n • Weight.pure (0, false))
      (T.miss ^ n • Weight.pure (0, false)) :=
    Coupled.smul (Coupled.pure ⟨rfl, rfl, rfl, rfl, by simp [consumed], by simp [consumed]⟩) _
  have hit := hits_coupled T n n
  apply oplus_intro
  · exact couple_with_mass miss (by rol_normalize)
  · exact couple_with_mass hit (by rol_normalize)

theorem full_failure_mass (T : Trial) (n : ℕ) :
    Weight.mass (Weight.restrict (sem (full T) (n, false)) (fun s => s.2 = false)) =
      T.miss ^ n := by
  rw [full_sem_false, Weight.restrict_add, Weight.restrict_smul, Weight.restrict_smul]
  simp [Weight.mass_smul, Weight.mass_pure]

theorem full_success_mass (T : Trial) (n : ℕ) :
    Weight.mass (Weight.restrict (sem (full T) (n, false)) (fun s => s.2 ≠ false)) =
      successMass T n := by
  rw [full_sem_false, Weight.restrict_add, Weight.restrict_smul, Weight.restrict_smul]
  simp [Weight.mass_smul, Weight.mass_pure]

/-- The scheduler's exact marginal equations transfer each branch probability to early exit. -/
theorem early_failure_mass (T : Trial) (n : ℕ) :
    Weight.mass (Weight.restrict (sem (early T) (n, false)) (fun s => s.2 = false)) =
      T.miss ^ n := by
  have h := (outputs_coupled T (n, false)).restrict
    (fun s => s.2 = false) (fun t => t.2 = false) (fun s t h => by rw [h.1.1])
  rw [← h.mass_eq]
  exact full_failure_mass T n

theorem early_success_mass (T : Trial) (n : ℕ) :
    Weight.mass (Weight.restrict (sem (early T) (n, false)) (fun s => s.2 ≠ false)) =
      successMass T n := by
  have h := (outputs_coupled T (n, false)).restrict
    (fun s => s.2 ≠ false) (fun t => t.2 ≠ false) (fun s t h => by rw [h.1.1])
  rw [← h.mass_eq]
  exact full_success_mass T n

/-- The split is obtained from the same joint execution used for asynchronous correctness. -/
theorem result_split (T : Trial) (n : ℕ) :
    resultSpec T n (sem (full T) (n, false)) (sem (early T) (n, false)) := by
  have hc : Coupled (fun s t => Related s t ∧ ¬ fullGuard s ∧ ¬ earlyGuard t)
      (sem (full T) (n, false)) (sem (early T) (n, false)) :=
    ⟨outputJoint T (n, false), outputJoint_isCoupling T (n, false)⟩
  have hsplit := hc.split_mass (fun s => s.2 = false) (fun t => t.2 = false)
    (fun s t h => by rw [h.1.1])
  rw [full_failure_mass, full_success_mass] at hsplit
  apply oplus_mono ?_ ?_ _ _ hsplit
  · intro μ ν h
    refine ⟨h.1.mono ?_, h.2⟩
    rintro s t ⟨hexit, hs, ht⟩
    have hszero : s.1 = 0 := Nat.eq_zero_of_not_pos hexit.2.1
    have htzero : t.1 = 0 := (hexit.1.2.2 hs).symm.trans hszero
    exact ⟨hs, ht, hszero, htzero, by simp [consumed, hszero], by simp [consumed, htzero]⟩
  · intro μ ν h
    refine ⟨h.1.mono ?_, h.2⟩
    rintro s t ⟨hexit, hs, ht⟩
    have hs' : s.2 = true := by cases hb : s.2 <;> simp_all
    have ht' : t.2 = true := by cases hb : t.2 <;> simp_all
    have hszero : s.1 = 0 := Nat.eq_zero_of_not_pos hexit.2.1
    exact ⟨hs', ht', consumed_bound hexit.1 n, by simp [consumed, hszero]⟩

/-- A weighted program judgment with quantitative success/failure and resource postconditions. -/
theorem search_outcome_quad (T : Trial) (n : ℕ) :
    quad (exactly (seed n) (seed n)) (sem (full T)) (sem (early T)) (resultSpec T n) :=
  (search_derivation T n).sound

/-- The postcondition itself enforces total mass one, including zero-budget boundary cases. -/
theorem resultSpec_mass_one (T : Trial) (n : ℕ) :
    entail (resultSpec T n) (massEq 1 1) := by
  have total := oplus_massEq (α := State) (β := State)
    (T.miss ^ n) (T.miss ^ n) (successMass T n) (successMass T n)
  rw [failure_add_success] at total
  refine Generic.entail_trans ?_ total
  unfold resultSpec
  rol_entail

/-- Forgetting branch masses and costs leaves agreement of the answer flags. -/
theorem resultSpec_couple (T : Trial) (n : ℕ) :
    entail (resultSpec T n) (couple (fun s t => s.2 = t.2)) := by
  refine Generic.entail_trans (oplus_mono ?_ ?_) oplus_couple_same
  · exact Generic.both_left (couple_mono fun _ _ hs => hs.1.trans hs.2.1.symm)
  · exact Generic.both_left (couple_mono fun _ _ hs => hs.1.trans hs.2.1.symm)

/-- Any outputs satisfying the contract have the same observed distribution. -/
theorem resultSpec_observed_eq (T : Trial) (n : ℕ) {μ ν : Weight State}
    (h : resultSpec T n μ ν) : observe μ = observe ν :=
  coupled_eq_iff.mp ((resultSpec_couple T n μ ν h).pushforward Prod.snd Prod.snd
    (fun _ _ hst => hst))

end

end RelOL.Prob.Search

/-!
## Positive probability of saving trials

For any budget of at least two trials, a first-trial success saves at least one
trial. Its probability is at least the trial's hit mass. This compares actual
finite output events; no expected-cost semantics is needed.
-/

namespace RelOL.Prob.Search

open scoped ENNReal

noncomputable section

/-- A success stops early search immediately, retaining its unused budget. -/
@[simp] theorem early_sem_true (T : Trial) (n : ℕ) :
    sem (early T) (n, true) = Weight.pure (n, true) := by
  rw [early, sem_while_neg (g := earlyGuard) (by simp [earlyGuard])]

/-- One unsuccessful trial recurses, while the hit branch returns immediately. -/
theorem early_sem_succ_false (T : Trial) (n : ℕ) :
    sem (early T) (n + 1, false) =
      T.miss • sem (early T) (n, false) + T.hit • Weight.pure (n, true) := by
  rw [early, sem_while_pos (g := earlyGuard) (by simp [earlyGuard])]
  change Weight.bind (draw T (n + 1, false)) (sem (early T)) = _
  simp only [draw, Weight.add_bind, Weight.smul_bind, Weight.pure_bind, Nat.add_sub_cancel,
    early_sem_true]
  rfl

/-- The first-hit branch alone supplies this much mass to the corresponding terminal state. -/
theorem early_first_hit_lower_bound (T : Trial) (n : ℕ) :
    T.hit ≤ (sem (early T) (n + 1, false)) (n, true) := by
  rw [early_sem_succ_false]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Weight.pure_apply, ite_true, mul_one]
  exact le_add_left le_rfl

/-- Successful returns that consume a nonempty proper prefix of the initial budget. -/
def savingEvent (N : ℕ) : Finset State :=
  ((Finset.range N).filter (fun remaining => 0 < remaining)).image
    (fun remaining => (remaining, true))

@[simp] theorem mem_savingEvent_iff (N : ℕ) (s : State) :
    s ∈ savingEvent N ↔ 0 < s.1 ∧ s.1 < N ∧ s.2 = true := by
  rcases s with ⟨remaining, found⟩
  simp [savingEvent, and_comm, and_assoc]

theorem mem_savingEvent_iff_consumed (N : ℕ) (s : State) :
    s ∈ savingEvent N ↔ s.2 = true ∧ 0 < consumed N s ∧ consumed N s < N := by
  rw [mem_savingEvent_iff]
  unfold consumed
  constructor
  · rintro ⟨hpos, hlt, hfound⟩
    exact ⟨hfound, by omega, by omega⟩
  · rintro ⟨hfound, hpos, hlt⟩
    exact ⟨by omega, by omega, hfound⟩

/-- With at least two trials available, hitting on the first has used exactly one trial. -/
theorem first_hit_consumed (n : ℕ) : consumed (n + 2) (n + 1, true) = 1 ∧ 1 < n + 2 := by
  simp only [consumed]
  omega

/-- At least the first-hit mass yields a strict saving over a full scan. -/
theorem early_savingEvent_mass_ge_hit (T : Trial) (n : ℕ) :
    T.hit ≤ Weight.eventMass (sem (early T) (n + 2, false)) (savingEvent (n + 2)) := by
  calc
    T.hit ≤ (sem (early T) (n + 2, false)) (n + 1, true) :=
      early_first_hit_lower_bound T (n + 1)
    _ = Weight.eventMass (sem (early T) (n + 2, false)) {(n + 1, true)} :=
      (Weight.eventMass_singleton _ _).symm
    _ ≤ Weight.eventMass (sem (early T) (n + 2, false)) (savingEvent (n + 2)) := by
      apply Weight.eventMass_mono_set
      apply Finset.singleton_subset_iff.mpr
      rw [mem_savingEvent_iff]
      exact ⟨by omega, by omega, rfl⟩

/-- The full scan never returns with a strict saving, irrespective of its result. -/
theorem full_savingEvent_mass_zero (T : Trial) (N : ℕ) :
    Weight.eventMass (sem (full T) (N, false)) (savingEvent N) = 0 := by
  rw [full_sem_false, Weight.eventMass_add, Weight.eventMass_smul, Weight.eventMass_smul]
  simp

/-- Positive hit probability gives a positive probability of consuming fewer trials. -/
theorem positive_saving_probability (T : Trial) (n : ℕ) (hhit : 0 < T.hit) :
    0 < Weight.eventMass (sem (early T) (n + 2, false)) (savingEvent (n + 2)) :=
  lt_of_lt_of_le hhit (early_savingEvent_mass_ge_hit T n)

end

end RelOL.Prob.Search

/-!
## A cached-randomness bug in bounded search

The correct full scan takes a fresh independent trial at every iteration. The
faulty implementation takes one trial and drains the remaining budget without
changing its answer: repeatedly OR-ing a cached trial has exactly this behavior.
Both implementations terminate and, for nondegenerate trials, have the same
observable support. Their failure probabilities differ at every budget above one.
The certificates below concern the actual observed command semantics.
-/

namespace RelOL.Prob.Search

open scoped ENNReal

noncomputable section

/-- Consume the remaining budget without drawing fresh randomness. -/
def drain : Cmd State := .while fullGuard (.assign fun s => (s.1 - 1, s.2))

theorem drain_sem (n : ℕ) (b : Bool) : sem drain (n, b) = Weight.pure (0, b) := by
  induction n with
  | zero => exact sem_while_neg (g := fullGuard) (by simp [fullGuard]) _
  | succ n ih =>
      rw [drain, sem_while_pos (g := fullGuard) (by simp [fullGuard])]
      change Weight.bind (Weight.pure (n + 1 - 1, b)) (sem drain) = _
      simpa only [Weight.pure_bind, Nat.add_sub_cancel] using ih

/-- Incorrectly reuse the first trial instead of drawing a fresh trial at each step. -/
def cached (T : Trial) : Cmd State :=
  .ite fullGuard (.seq (body T) drain) .skip

@[simp] theorem cached_sem_zero (T : Trial) (b : Bool) :
    sem (cached T) (0, b) = Weight.pure (0, b) := by
  rw [cached, sem_ite_neg (g := fullGuard) (by simp [fullGuard]), sem_skip]

theorem cached_sem_succ (T : Trial) (n : ℕ) (b : Bool) :
    sem (cached T) (n + 1, b) =
      T.miss • Weight.pure (0, b) + T.hit • Weight.pure (0, true) := by
  rw [cached, sem_ite_pos (g := fullGuard) (by simp [fullGuard]), sem_seq]
  change Weight.bind (draw T (n + 1, b)) (sem drain) = _
  simp only [draw, Weight.add_bind, Weight.smul_bind, Weight.pure_bind, drain_sem]

/-- Missing fresh samples changes probabilities, rather than termination mass. -/
theorem cached_isProbability (T : Trial) (s : State) :
    Weight.IsProbability (sem (cached T) s) := by
  rcases s with ⟨n, b⟩
  cases n with
  | zero => rw [cached_sem_zero]; exact Weight.isProbability_pure _
  | succ n =>
      change Weight.mass (sem (cached T) (n + 1, b)) = 1
      rw [cached_sem_succ, Weight.mass_add, Weight.mass_smul, Weight.mass_smul,
        Weight.mass_pure, Weight.mass_pure, mul_one, mul_one]
      exact T.normalized

theorem observed_cached_isProbability (T : Trial) (n : ℕ) :
    Weight.IsProbability (observed (cached T) (seed n)) := by
  rw [observed_seed]
  exact (cached_isProbability T (n, false)).bind fun s => Weight.isProbability_pure s.2

/-- No trial is needed at budget zero. -/
theorem cached_zero_eq_full (T : Trial) (b : Bool) :
    sem (cached T) (0, b) = sem (full T) (0, b) := by simp

/-- Reusing a draw is harmless when there is only one trial. -/
theorem cached_one_eq_full (T : Trial) (b : Bool) :
    sem (cached T) (1, b) = sem (full T) (1, b) := by
  rw [cached_sem_succ T 0 b, full_sem_succ T 0 b, full_sem_zero, full_sem_zero]

theorem observe_cached_false (T : Trial) (n : ℕ) :
    observe (sem (cached T) (n + 1, false)) =
      T.miss • Weight.pure false + T.hit • Weight.pure true := by
  rw [cached_sem_succ, observe_add, observe_smul, observe_smul, observe_pure, observe_pure]

theorem observed_cached_seed (T : Trial) {n : ℕ} (hn : 0 < n) :
    observed (cached T) (seed n) =
      T.miss • Weight.pure false + T.hit • Weight.pure true := by
  cases n with
  | zero => cases Nat.not_lt_zero _ hn
  | succ n => rw [observed_seed, observe_cached_false]

theorem cached_false_event (T : Trial) {n : ℕ} (hn : 0 < n) :
    Weight.eventMass (observed (cached T) (seed n)) {false} = T.miss := by
  rw [observed_cached_seed T hn]
  simp [Weight.pure]

theorem full_false_event (T : Trial) (n : ℕ) :
    Weight.eventMass (observed (full T) (seed n)) {false} = T.miss ^ n := by
  rw [observed_full_seed]
  simp [Weight.pure]

/-- At least two independent nondegenerate trials fail less often than one cached trial. -/
theorem miss_pow_lt_miss (T : Trial) (hzero : 0 < T.miss) (hone : T.miss < 1)
    {n : ℕ} (hn : 1 < n) : T.miss ^ n < T.miss := by
  cases n with
  | zero => cases Nat.not_lt_zero _ hn
  | succ n =>
      have hnzero : n ≠ 0 := by omega
      have hpow : T.miss ^ n < 1 := by
        simpa only [one_pow] using ENNReal.pow_lt_pow_left hnzero hone
      calc
        T.miss ^ (n + 1) = T.miss * T.miss ^ n := pow_succ' _ _
        _ < T.miss * 1 := ENNReal.mul_lt_mul_right hzero.ne'
          (hone.trans ENNReal.one_lt_top).ne hpow
        _ = T.miss := mul_one _

/-- Even the complete set of possible observed values misses this correlation bug. -/
theorem cached_full_supports_equal (T : Trial) (hzero : 0 < T.miss)
    (hone : T.miss < 1) {n : ℕ} (hn : 0 < n) :
    Weight.support (observed (cached T) (seed n)) =
      Weight.support (observed (full T) (seed n)) := by
  have hhit : T.hit ≠ 0 := by
    intro h
    exact hone.ne (by simpa [h] using T.normalized)
  have hpow : T.miss ^ n ≠ 0 := ENNReal.pow_ne_zero hzero.ne' n
  have hsuccess : successMass T n ≠ 0 := by
    intro h
    have hlt : T.miss ^ n < 1 := by
      simpa only [one_pow] using ENNReal.pow_lt_pow_left (Nat.ne_of_gt hn) hone
    exact hlt.ne (by simpa [h] using failure_add_success T n)
  rw [observed_cached_seed T hn, observed_full_seed]
  ext b
  cases b <;> simp [Weight.support, Weight.pure, hzero.ne', hhit, hpow, hsuccess]

/-- The false-event gap certifies every nondegenerate trial and every budget above one. -/
def cached_mass_cert (T : Trial) (hzero : 0 < T.miss) (hone : T.miss < 1)
    {n : ℕ} (hn : 1 < n) :
    MassDeficitCert Eq (observed (cached T) (seed n)) (observed (full T) (seed n)) where
  left := {false}
  right := {false}
  cover := by
    intro a ha b hab
    simpa only [hab] using ha
  deficit := by
    rw [cached_false_event T (Nat.zero_lt_of_lt hn), full_false_event]
    exact miss_pow_lt_miss T hzero hone hn

/-- The defect is linked to the initial states of both actual command transformers. -/
def cached_bug (T : Trial) (hzero : 0 < T.miss) (hone : T.miss < 1)
    {n : ℕ} (hn : 1 < n) : BugCert (observed (cached T)) (observed (full T)) Eq where
  s₀ := (n, false)
  s₀' := (n, false)
  deficit := cached_mass_cert T hzero hone hn

theorem cached_spec_refuted (T : Trial) (hzero : 0 < T.miss) (hone : T.miss < 1)
    {n : ℕ} (hn : 1 < n) :
    ¬ quadSem (observed (cached T)) (observed (full T))
      (exactly (seed n) (seed n)) (couple Eq) :=
  (cached_bug T hzero hone hn).refutes (exactly_self _ _)

/-- A concrete two-trial witness: equal supports, failure probabilities one half and one quarter. -/
theorem fair_two_false_event_masses :
    Weight.eventMass (observed (cached Trial.fair) (seed 2)) {false} = 1 / 2 ∧
      Weight.eventMass (observed (full Trial.fair) (seed 2)) {false} = 1 / 4 := by
  rw [cached_false_event Trial.fair (by decide), full_false_event]
  constructor
  · rfl
  · change (1 / 2 : ℝ≥0∞) ^ 2 = 1 / 4
    rw [one_div, ← ENNReal.inv_pow]
    norm_num

theorem fair_two_supports_equal :
    Weight.support (observed (cached Trial.fair) (seed 2)) =
      Weight.support (observed (full Trial.fair) (seed 2)) :=
  cached_full_supports_equal Trial.fair (by norm_num [Trial.fair])
    (by norm_num [Trial.fair]) (by decide)

def fair_two_bug : BugCert (observed (cached Trial.fair)) (observed (full Trial.fair)) Eq :=
  cached_bug Trial.fair (by norm_num [Trial.fair]) (by norm_num [Trial.fair])
    (n := 2) (by decide)

theorem fair_two_spec_refuted :
    ¬ quadSem (observed (cached Trial.fair)) (observed (full Trial.fair))
      (exactly (seed 2) (seed 2)) (couple Eq) :=
  fair_two_bug.refutes (exactly_self _ _)

/-- The cached implementation fails the quantitative contract proved for early exit. -/
theorem cached_outcome_spec_refuted (T : Trial) (hzero : 0 < T.miss) (hone : T.miss < 1)
    {n : ℕ} (hn : 1 < n) :
    ¬ quad (exactly (seed n) (seed n)) (sem (full T)) (sem (cached T)) (resultSpec T n) := by
  have href : ¬ quadSem (semLift (cached T)) (semLift (full T))
      (exactly (seed n) (seed n)) (fun μ ν => resultSpec T n ν μ) :=
    (cached_bug T hzero hone hn).refutes_of_observation
      (F := semLift (cached T)) (G := semLift (full T))
      (f := Prod.snd) (g := Prod.snd)
      (exactly_self _ _)
      (fun _ _ h => coupled_eq_iff.mpr (resultSpec_observed_eq T n h).symm)
  intro h
  apply href
  rintro μ ν ⟨rfl, rfl⟩
  exact h _ _ (exactly_self _ _)

end

end RelOL.Prob.Search
