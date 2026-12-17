import RelationalOutcomeLogic.Prob.Retry
import RelationalOutcomeLogic.Examples.Probability.ParallelSampling.Spec
import RelationalOutcomeLogic.Tactics

/-!
# Rollout scheduling followed by group filtering

Each attempt resamples the prompt and the entire group. The filter discards
groups with constant binary reward. We observe both the prompt and the order
of retained rewards. The two latency policies below are deliberately small
models of a scheduling choice before a DAPO-style filter.
-/

namespace RelOL.Prob.RolloutFiltering

open scoped ENNReal
open ParallelSampling (iid iid_probability)
noncomputable section
variable {P G : Type}

/-- One attempt. A row of `keep` includes the probability of passing the filter. -/
def accepted (prior : Weight P) (keep : P → Weight G) : Weight (P × G) :=
  fun x => prior x.1 * keep x.1 x.2

/-- Refill until a fresh prompt and group pass together. -/
def train (w : Weight G) := Retry.run (Retry.refill w) ()

def attempts (w : Weight G) := Retry.work (Retry.refill w) ()

/-- Charge one unit for every trial, including the final success. -/
def priced (w : Weight G) : CostedKernel Unit G := ⟨fun _ => train w, fun _ => attempts w⟩

/-- Two refill processes may have different pass rates and output types.
The intermediate assertion retains both exact laws for downstream scoring. -/
theorem refill_contract {x : Weight G} {y : Weight P}
    (px : 0 < Weight.mass x) (sx : Weight.IsSubprob x)
    (py : 0 < Weight.mass y) (sy : Weight.IsSubprob y) :
    CostQuad (exactly (Weight.pure ()) (Weight.pure ())) (priced x) (priced y)
      (exactly (normalize x) (normalize y))
      (fun _ => (Weight.mass x)⁻¹) (fun _ => (Weight.mass y)⁻¹) (fun _ => 0) (fun _ => 0) := by
  obtain ⟨lx, _, cx⟩ := Retry.refill_exact px sx
  obtain ⟨ly, _, cy⟩ := Retry.refill_exact py sy
  rol_quad
  · exact Generic.quad_pure_iff.mpr ⟨lx, ly⟩
  · intro _
    simp only [priced, CostedKernel.wp, attempts, Weight.expectation_const,
      mul_zero, add_zero, cx, le_refl]
  · intro _
    simp only [priced, CostedKernel.wp, attempts, Weight.expectation_const,
      mul_zero, add_zero, cy, le_refl]

/-- Any finite batch quota can be filled with independent normalized groups. -/
theorem batch_contract {w : Weight G} (pos : 0 < Weight.mass w) (sub : Weight.IsSubprob w)
    (n : ℕ) :
    Generic.both (couple Eq) (massEq 1 1) (iid (train w) n) (iid (normalize w) n) ∧
      attempts w = (Weight.mass w)⁻¹ := by
  obtain ⟨eq, hp, cost⟩ := Retry.refill_exact pos sub
  rw [← eq]
  exact ⟨⟨Coupled.refl _, iid_probability hp n, iid_probability hp n⟩, cost⟩

/-- The prompt marginal is tilted by its own pass probability, divided by
the overall pass probability. This covers arbitrary group sizes and timings. -/
theorem prompt_law (prior : Weight P) (keep : P → Weight G)
    (pos : 0 < Weight.mass (accepted prior keep)) (sub : Weight.IsSubprob (accepted prior keep))
    (p : P) :
    margL (train (accepted prior keep)) p =
      (Weight.mass (accepted prior keep))⁻¹ * (prior p * Weight.mass (keep p)) := by
  rw [train, (Retry.refill_exact pos sub).1]
  change (∑' g, (Weight.mass (accepted prior keep))⁻¹ * (prior p * keep p g)) = _
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
  rfl

/-- Refill preserves the original prompt distribution exactly when every
supported prompt passes at the overall rate. Prompts of zero prior mass
impose no constraint. -/
theorem prompt_preserved_iff (prior : Weight P) (keep : P → Weight G)
    (prob : Weight.IsProbability prior) (pos : 0 < Weight.mass (accepted prior keep))
    (sub : Weight.IsSubprob (accepted prior keep)) :
    Coupled Eq (margL (train (accepted prior keep))) prior ↔
      ∀ p ∈ Weight.support prior, Weight.mass (keep p) = Weight.mass (accepted prior keep) := by
  let m := Weight.mass (accepted prior keep)
  have fin : m ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top sub
  rw [coupled_eq_iff, funext_iff]
  constructor
  · intro h p hp
    have pf : prior p ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.le_tsum (f := prior) p).trans_eq prob)
    apply (ENNReal.mul_right_inj ((Weight.mem_support_iff prior p).mp hp) pf).mp
    have e := congrArg (fun x => m * x) (h p)
    rw [prompt_law _ _ pos sub] at e
    change m * (m⁻¹ * _) = m * prior p at e
    rw [ENNReal.mul_inv_cancel_left pos.ne' fin, mul_comm m] at e
    exact e
  · intro h p
    rw [prompt_law _ _ pos sub]
    by_cases z : prior p = 0
    · simp [z]
    rw [h p ((Weight.mem_support_iff prior p).mpr z), mul_comm (prior p),
      ENNReal.inv_mul_cancel_left pos.ne' fin]

/-- An independent latency choice between two complete, identically
distributed worker groups is harmless, even for a biased scheduler. -/
theorem independent_choice (π : Weight Bool) (μ : Weight G)
    (hp : Weight.IsProbability π) (hm : Weight.IsProbability μ) :
    Generic.quad (couple Eq : RAssn Unit Unit) (fun _ => μ)
      (fun _ => Weight.bind π fun first => Weight.bind μ fun a =>
        pushforward (fun b => if first then a else b) μ) (couple Eq) := by
  rol_vcg
  intro _ _ _
  have pick (first : Bool) :
      (Weight.bind μ fun a => pushforward (fun b => if first then a else b) μ) = μ := by
    cases first <;> simp only [pushforward, if_true, Bool.false_eq_true, if_false,
      Weight.bind_const_of_isProbability μ hm, Weight.bind_pure]
  simp_rw [pick]
  exact (Weight.bind_const_of_isProbability π hp μ).symm

/-- A cap counts attempts. The extra guard test reports the last success. -/
def exhausted (w : Weight G) (n : ℕ) :=
  1 - Weight.mass (loopIter Retry.pending (Retry.refill w) (n + 1) (.inl ()))

/-- Missing mass at finite fuel, derived from the same loop as the unbounded law. -/
theorem exhaustion {w : Weight G} (sub : Weight.IsSubprob w) (n : ℕ) :
    exhausted w n = (1 - Weight.mass w) ^ n := by
  let q := 1 - Weight.mass w
  let L := loopIter Retry.pending (Retry.refill w)
  have total : Weight.mass (L (n + 1) (.inl ())) + q ^ n = 1 := by
    induction n with
    | zero =>
      have zero : L 0 = fun _ => 0 := funext fun _ => loopIter_zero _ _ _
      rw [show L 1 (.inl ()) = Weight.bind (Retry.refill w (.inl ())) (L 0) from
          loopIter_succ_pos (show Retry.pending (Sum.inl () : Unit ⊕ G) from trivial) _ _,
        zero, Weight.bind_zero, Weight.mass_zero, pow_zero, zero_add]
    | succ n ih =>
      have stop : (fun x : G => L (n + 1) (.inr x)) =
          (fun x => Weight.pure (.inr x)) :=
        funext fun x => loopIter_succ_neg
          (show ¬ Retry.pending (Sum.inr x : Unit ⊕ G) from id) (Retry.refill w) n
      rw [show L (n + 1 + 1) (.inl ()) =
          Weight.bind (Retry.refill w (.inl ())) (L (n + 1)) from
          loopIter_succ_pos (show Retry.pending (Sum.inl () : Unit ⊕ G) from trivial) _ _,
        Retry.refill, Weight.add_bind, Weight.smul_bind, Weight.pure_bind,
        bind_pushforward, stop, Weight.mass_add, Weight.mass_smul, Weight.mass_bind_of_isProbability
          _ _ (fun a _ => Weight.isProbability_pure _), pow_succ', add_right_comm]
      change q * _ + q * _ + Weight.mass w = _
      rw [← mul_add, ih, mul_one]
      exact tsub_add_cancel_of_le sub
  rw [exhausted]
  exact ENNReal.sub_eq_of_eq_add
    (ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans_eq total))
    (by rw [add_comm]; exact total.symm)

/-! ## Four slots, two retained rewards

Prompt A has fast successes and slow failures. Prompt B has no latency
difference. Sorting the four rewards models completion order with stable
ties. A mixed pair is shuffled uniformly before training.
-/

def mixed (race prompt a b c d : Bool) : Bool :=
  let rows := [a,b,c,d]
  let ready := if race && prompt then rows.filter id ++ rows.filter (!·) else rows
  match ready with
  | x :: y :: _ => x != y
  | _ => false

private theorem mixed_test (race prompt a b c d : Bool) :
    mixed race prompt a b c d =
      if race && prompt then (a.toNat + b.toNat + c.toNat + d.toNat == 1) else a != b := by
  revert race prompt a b c d
  decide +kernel

/-- Four independent fair binary rewards, tested before refilling. -/
def rate (race prompt : Bool) : ℝ≥0∞ :=
  ∑' a : Bool, ∑' b : Bool, ∑' c : Bool, ∑' d : Bool,
    if mixed race prompt a b c d then (1/16 : ℝ≥0∞) else 0

def fair : Weight Bool := fun _ => 1/2

/-- The first coordinate is the prompt. The second indicates order 01 or 10. -/
def kept (race : Bool) : Weight (Bool × Bool) :=
  accepted fair fun p => rate race p • fair

def trained (race : Bool) := train (kept race)

theorem rates : rate false true = 1/2 ∧ rate true true = 1/4 ∧
    rate false false = 1/2 ∧ rate true false = 1/2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [rate, mixed_test, tsum_bool, Bool.toNat] <;> rol_num

theorem kept_mass (race : Bool) :
    Weight.mass (kept race) = if race then 3/8 else 1/2 := by
  obtain ⟨ft, tt, ff, tf⟩ := rates
  cases race <;>
    simp only [Weight.mass_eq_tsum, ENNReal.tsum_prod', tsum_bool, kept, accepted, fair,
      Pi.smul_apply, smul_eq_mul, ft, tt, ff, tf, Bool.false_eq_true, if_false, if_true] <;>
    rol_num

theorem kept_valid (race : Bool) :
    0 < Weight.mass (kept race) ∧ Weight.IsSubprob (kept race) := by
  rw [Weight.IsSubprob, kept_mass]
  cases race <;> constructor <;> simp only [Bool.false_eq_true, if_false, if_true] <;> rol_num

theorem trained_law (race : Bool) :
    trained race = normalize (kept race) ∧ Weight.IsProbability (trained race) ∧
      attempts (kept race) = (Weight.mass (kept race))⁻¹ :=
  Retry.refill_exact (kept_valid race).1 (kept_valid race).2

/-- Per-atom probabilities after arbitrarily many retries. -/
theorem trained_apply (race p o : Bool) :
    trained race (p,o) = if race then (if p then 1/6 else 1/3) else 1/4 := by
  obtain ⟨ft, tt, ff, tf⟩ := rates
  rw [(trained_law race).1, normalize, kept_mass]
  cases race <;> cases p <;>
    simp only [kept, accepted, fair, Pi.smul_apply, smul_eq_mul, ft, tt, ff, tf,
      Bool.false_eq_true, if_false, if_true] <;> rol_num

/-- The reward-order test passes, while the joint law fails equality coupling.
The inequalities come from the unbounded loops, before imposing a retry cap. -/
theorem scheduling_bias :
    Coupled Eq (margR (trained false)) (margR (trained true)) ∧
    margL (trained false) true = 1/2 ∧ margL (trained true) true = 1/3 ∧
    ¬ Coupled Eq (trained false) (trained true) := by
  refine ⟨coupled_eq_iff.mpr ?_, ?_, ?_, ?_⟩
  · funext o
    change (∑' p, trained false (p,o)) = ∑' p, trained true (p,o)
    simp only [tsum_bool, trained_apply, Bool.false_eq_true, if_false, if_true]
    rol_num
  · change (∑' o, trained false (true,o)) = _
    simp only [tsum_bool, trained_apply, Bool.false_eq_true, if_false]
    rol_num
  · change (∑' o, trained true (true,o)) = _
    simp only [tsum_bool, trained_apply, if_true]
    rol_num
  · intro h
    have e := congrFun (coupled_eq_iff.mp h) (true,true)
    simp only [trained_apply, Bool.false_eq_true, if_false, if_true] at e
    exact (show (1/4 : ℝ≥0∞) ≠ 1/6 by rol_num) e

/-- Cost is groups attempted per retained group, independently of wall time. -/
theorem work_and_cap :
    attempts (kept false) = 2 ∧ attempts (kept true) = 8/3 ∧
    exhausted (kept false) 3 = 1/8 ∧ exhausted (kept true) 3 = 125/512 := by
  rw [(trained_law false).2.2, (trained_law true).2.2, exhaustion (kept_valid false).2,
    exhaustion (kept_valid true).2, kept_mass, kept_mass]
  simp only [Bool.false_eq_true, if_false, if_true]
  exact ⟨by rol_num, by rol_num, by rol_num, by rol_num⟩

end
end RelOL.Prob.RolloutFiltering
