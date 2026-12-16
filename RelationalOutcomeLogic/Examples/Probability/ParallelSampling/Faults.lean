import RelationalOutcomeLogic.Examples.Probability.ParallelSampling.Model
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Finiteness

/-!
# Faults

Completion-order races and duplicate delivery, each refuted by a certificate.
-/

/-!
## A completion-order race with value-dependent durations

Every job is accepted. A true job takes one tick, a false job two ticks. Jobs
start simultaneously and ties are resolved by launch order. Thus the value of
the first completed job is the disjunction of the independently drawn values.
The program below samples the entire finite launch batch before observing it;
the biased output law is a theorem about that program, not its definition.
-/

namespace RelOL.Prob.ParallelSampling

open scoped ENNReal
noncomputable section

/-- A job's value law; callers establish `θ ≤ 1` when using probability laws. -/
def raceCoin (θ : ℝ≥0∞) : Weight Bool := fun b => if b then θ else 1 - θ

@[simp] theorem raceCoin_false (θ : ℝ≥0∞) : raceCoin θ false = 1 - θ := rfl
@[simp] theorem raceCoin_true (θ : ℝ≥0∞) : raceCoin θ true = θ := rfl

theorem raceCoin_isProbability {θ : ℝ≥0∞} (hθ : θ ≤ 1) :
    Weight.IsProbability (raceCoin θ) := by
  change (∑' b, raceCoin θ b) = 1
  simp only [tsum_bool, raceCoin_true, raceCoin_false]
  exact tsub_add_cancel_of_le hθ

/-- Draw exactly `P` independent jobs in launch order. -/
def raceDraws (θ : ℝ≥0∞) : Nat → Weight (List Bool)
  | 0 => Weight.pure []
  | P + 1 => Weight.bind (raceCoin θ) fun b =>
      pushforward (List.cons b) (raceDraws θ P)

theorem raceDraws_isProbability {θ : ℝ≥0∞} (hθ : θ ≤ 1) (P : Nat) :
    Weight.IsProbability (raceDraws θ P) := by
  induction P with
  | zero => exact Weight.isProbability_pure _
  | succ P ih =>
      apply (raceCoin_isProbability hθ).bind
      intro b
      simpa only [Weight.IsProbability, mass_pushforward] using ih

/-- Duration is dependent on the sampled value. -/
def raceDuration (b : Bool) : Nat := if b then 1 else 2

/-- Actual job encoding: all jobs pass the acceptance test. -/
def raceJob (b : Bool) : Job Bool := ⟨b, true, if b then 0 else 1⟩

def raceJobLaw (θ : ℝ≥0∞) : Weight (Job Bool) := pushforward raceJob (raceCoin θ)

theorem raceJobLaw_probability {θ : ℝ≥0∞} (hθ : θ ≤ 1) :
    Weight.IsProbability (raceJobLaw θ) := by
  simpa only [Weight.IsProbability, raceJobLaw, mass_pushforward] using
    raceCoin_isProbability hθ

/-- The race's finite launches are the common case-study job sampler. -/
theorem draws_raceJobLaw (θ : ℝ≥0∞) (P : Nat) :
    draws (raceJobLaw θ) P = pushforward (List.map raceJob) (raceDraws θ P) := by
  induction P with
  | zero => simp [draws, raceDraws]
  | succ P ih =>
      rw [draws, raceDraws, ih]
      simp only [raceJobLaw, pushforward, Weight.bind_assoc,
        Weight.pure_bind, List.map_cons]

/-- Compare completion timestamps, resolving ties in launch order. The empty
batch's sentinel has the slowest runtime present in this specialized model. -/
def earliestRaceJob : List (Job Bool) → Job Bool
  | [] => raceJob false
  | j :: js =>
      let rest := earliestRaceJob js
      if j.duration ≤ rest.duration then j else rest

/-- Run the first-completion selection on the sampled, timed launch batch. -/
def firstCompletion (bs : List Bool) : Bool :=
  (earliestRaceJob (bs.map raceJob)).value

private theorem earliestRaceJob_map (bs : List Bool) :
    earliestRaceJob (bs.map raceJob) = raceJob (bs.any id) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      simp only [List.map_cons, earliestRaceJob, ih, List.any_cons]
      cases b <;> cases bs.any id <;> decide

theorem firstCompletion_eq_any (bs : List Bool) : firstCompletion bs = bs.any id := by
  simp only [firstCompletion, earliestRaceJob_map, raceJob]

/-- The faulty policy commits the first completed job and cancels the remainder. -/
def completionRace (θ : ℝ≥0∞) (P : Nat) : Weight Bool :=
  pushforward firstCompletion (raceDraws θ P)

@[simp] theorem firstCompletion_nil : firstCompletion [] = false := rfl

@[simp] theorem firstCompletion_cons (b : Bool) (bs : List Bool) :
    firstCompletion (b :: bs) = (b || firstCompletion bs) := by
  simp only [firstCompletion_eq_any, List.any_cons, id_eq]

/-- The selected value has minimal runtime whenever the batch is nonempty. -/
theorem firstCompletion_min_duration (bs : List Bool) (b : Bool) (hb : b ∈ bs) :
    raceDuration (firstCompletion bs) ≤ raceDuration b := by
  cases b with
  | false => cases firstCompletion bs <;> simp [raceDuration]
  | true =>
      have ht : firstCompletion bs = true := by
        simp only [firstCompletion_eq_any, List.any_eq_true]
        exact ⟨true, hb, rfl⟩
      simp [ht]

theorem completionRace_isProbability {θ : ℝ≥0∞} (hθ : θ ≤ 1) (P : Nat) :
    Weight.IsProbability (completionRace θ P) := by
  simpa only [Weight.IsProbability, completionRace, mass_pushforward] using
    raceDraws_isProbability hθ P

theorem completionRace_zero (θ : ℝ≥0∞) :
    completionRace θ 0 = Weight.pure false := by
  simp [completionRace, raceDraws]

/-- Unfold one independently sampled launch, then select the earliest completion. -/
theorem completionRace_succ (θ : ℝ≥0∞) (P : Nat) :
    completionRace θ (P + 1) = Weight.bind (raceCoin θ) fun b =>
      pushforward (fun c => b || c) (completionRace θ P) := by
  simp only [completionRace, raceDraws, pushforward,
    Weight.bind_assoc, Weight.pure_bind, firstCompletion_cons]

theorem completionRace_false (θ : ℝ≥0∞) (P : Nat) :
    completionRace θ P false = (1 - θ) ^ P := by
  induction P with
  | zero => simp [completionRace_zero, Weight.pure]
  | succ P ih =>
      rw [completionRace_succ]
      simp only [Weight.bind_apply, pushforward, tsum_bool, raceCoin_true, raceCoin_false]
      simp [Weight.pure, ih, pow_succ, mul_comm]

theorem completionRace_true {θ : ℝ≥0∞} (hθ : θ ≤ 1) (P : Nat) :
    completionRace θ P true = 1 - (1 - θ) ^ P := by
  apply ENNReal.eq_sub_of_add_eq' ENNReal.one_ne_top
  have h := completionRace_isProbability hθ P
  simpa only [Weight.IsProbability, Weight.mass_eq_tsum, tsum_bool, completionRace_false,
    add_comm] using h

private theorem power_strict_drop {x : ℝ≥0∞} (h₀ : 0 < x) (h₁ : x < 1)
    {P : Nat} (hP : 1 < P) : x ^ P < x := by
  have hf : x ≠ ∞ := ne_top_of_lt (h₁.trans ENNReal.one_lt_top)
  have h₀' : 0 < x.toNNReal := by
    simpa using (ENNReal.toNNReal_lt_toNNReal ENNReal.zero_ne_top hf).2 h₀
  have h₁' : x.toNNReal < 1 := by
    simpa using (ENNReal.toNNReal_lt_toNNReal hf ENNReal.one_ne_top).2 h₁
  have hp := pow_lt_self_of_lt_one₀ h₀' h₁' hP
  apply (ENNReal.toNNReal_lt_toNNReal (ENNReal.pow_ne_top hf) hf).1
  simpa only [ENNReal.toNNReal_pow] using hp

/-- Every additional contender strictly amplifies the fast value, away from endpoints. -/
theorem completionRace_false_lt {θ : ℝ≥0∞} (h₀ : 0 < θ) (h₁ : θ < 1)
    {P : Nat} (hP : 1 < P) : completionRace θ P false < raceCoin θ false := by
  rw [completionRace_false, raceCoin_false]
  exact power_strict_drop (tsub_pos_iff_lt.mpr h₁)
    (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero h₀.ne') hP

theorem completionRace_true_gt {θ : ℝ≥0∞} (h₀ : 0 < θ) (h₁ : θ < 1)
    {P : Nat} (hP : 1 < P) : θ < completionRace θ P true := by
  have hg := completionRace_false_lt h₀ h₁ hP
  have hm := completionRace_isProbability h₁.le P
  have hc := raceCoin_isProbability h₁.le
  change Weight.mass _ = 1 at hm hc
  simp only [Weight.mass_eq_tsum, tsum_bool, raceCoin_true, raceCoin_false] at hm hc
  by_contra hn
  have hle : completionRace θ P true ≤ θ := le_of_not_gt hn
  have hlt : completionRace θ P true + completionRace θ P false <
      θ + (1 - θ) := ENNReal.add_lt_add_of_le_of_lt
        (ne_top_of_le_ne_top ENNReal.one_ne_top (hle.trans h₁.le)) hle hg
  rw [add_comm (completionRace θ P true), hm, add_comm θ, hc] at hlt
  exact lt_irrefl _ hlt

theorem raceCoin_support {θ : ℝ≥0∞} (h₀ : 0 < θ) (h₁ : θ < 1) :
    Weight.support (raceCoin θ) = Set.univ := by
  ext b
  cases b <;> simp [Weight.support, h₀.ne', (tsub_pos_iff_lt.mpr h₁).ne']

theorem completionRace_same_support {θ : ℝ≥0∞} (h₀ : 0 < θ) (h₁ : θ < 1)
    {P : Nat} (hP : 1 < P) :
    Weight.support (completionRace θ P) = Weight.support (raceCoin θ) := by
  rw [raceCoin_support h₀ h₁]
  ext b
  cases b with
  | false => simp [Weight.support, completionRace_false, (tsub_pos_iff_lt.mpr h₁).ne']
  | true => simp [Weight.support, (h₀.trans (completionRace_true_gt h₀ h₁ hP)).ne']

end
end RelOL.Prob.ParallelSampling

/-!
## Quantitative certificates for completion-order commitment

Both policies return one accepted value. Ordered commitment retains the law of
the first launched job; racing commits the earliest completed job. The singleton
population certificate refutes the same equality-of-populations postcondition as
collector correctness. These are explicit mutants, not claims about shipped bugs.
-/

namespace RelOL.Prob.ParallelSampling

open scoped ENNReal
noncomputable section

/-- The complete one-person result, including its success tag. -/
def singletonPopulation (b : Bool) : Result Bool := .success [b]

def referenceRacePopulation (θ : ℝ≥0∞) : Weight (Result Bool) :=
  pushforward singletonPopulation (raceCoin θ)

def completionRacePopulation (θ : ℝ≥0∞) (P : Nat) : Weight (Result Bool) :=
  pushforward singletonPopulation (completionRace θ P)

/-- The correct one-person population obtained by ordering the actual timed jobs. -/
def orderedRacePopulation (θ : ℝ≥0∞) (P : Nat) : Weight (Result Bool) :=
  pushforward (select 1) (draws (raceJobLaw θ) P)

theorem orderedRacePopulation_succ {θ : ℝ≥0∞} (hθ : θ ≤ 1) (P : Nat) :
    orderedRacePopulation θ (P + 1) = referenceRacePopulation θ := by
  simp only [orderedRacePopulation, draws, raceJobLaw, pushforward,
    Weight.bind_assoc, Weight.pure_bind, select, raceJob, Result.prepend,
    referenceRacePopulation, singletonPopulation, ↓reduceIte]
  change Weight.bind (raceCoin θ) (fun b =>
    Weight.bind (draws (raceJobLaw θ) P) (fun _ => Weight.pure (singletonPopulation b))) =
    Weight.bind (raceCoin θ) (fun b => Weight.pure (singletonPopulation b))
  simp only [Weight.bind_const_of_isProbability _
    (draws_probability (raceJobLaw θ) (raceJobLaw_probability hθ) P)]

theorem singletonPopulation_weight (μ : Weight Bool) (b : Bool) :
    pushforward singletonPopulation μ (singletonPopulation b) = μ b := by
  cases b <;> simp [pushforward, Weight.bind, Weight.pure, singletonPopulation]

/-- A false output loses mass despite both programs being normalized and having
the same Boolean support. -/
def completionRaceDeficit {θ : ℝ≥0∞} (h₀ : 0 < θ) (h₁ : θ < 1)
    {P : Nat} (hP : 1 < P) :
    MassDeficitCert Eq (raceCoin θ) (completionRace θ P) where
  left := {false}
  right := {false}
  cover := by intro a ha b hab; simpa only [← hab] using ha
  deficit := by
    simpa only [Weight.eventMass, Finset.sum_singleton] using
      completionRace_false_lt h₀ h₁ hP

/-- The same deficit is certified on complete results, rather than just an
informal observation of their values. -/
def completionRacePopulationDeficit {θ : ℝ≥0∞} (h₀ : 0 < θ) (h₁ : θ < 1)
    {P : Nat} (hP : 1 < P) :
    MassDeficitCert Eq (referenceRacePopulation θ) (completionRacePopulation θ P) where
  left := {singletonPopulation false}
  right := {singletonPopulation false}
  cover := by intro a ha b hab; simpa only [← hab] using ha
  deficit := by
    simpa only [Weight.eventMass, Finset.sum_singleton, referenceRacePopulation,
      completionRacePopulation, singletonPopulation_weight] using
      completionRace_false_lt h₀ h₁ hP

/-- Unit-input sampling transformer, shared by the correct and mutant contracts. -/
def populationSampler {α : Type} (law : Weight α) (μ : Weight Unit) : Weight α :=
  Weight.bind μ (fun _ => law)

def completionRaceBug {θ : ℝ≥0∞} (h₀ : 0 < θ) (h₁ : θ < 1)
    {P : Nat} (hP : 1 < P) :
    BugCert (populationSampler (referenceRacePopulation θ))
      (populationSampler (completionRacePopulation θ P)) Eq where
  s₀ := ()
  s₀' := ()
  deficit := by
    simpa only [populationSampler, Weight.pure_bind] using
      completionRacePopulationDeficit h₀ h₁ hP

theorem completionRace_population_contract_refuted {θ : ℝ≥0∞}
    (h₀ : 0 < θ) (h₁ : θ < 1) {P : Nat} (hP : 1 < P) :
    ¬ quadSem (populationSampler (referenceRacePopulation θ))
      (populationSampler (completionRacePopulation θ P))
      (exactly (Weight.pure ()) (Weight.pure ())) (couple Eq) :=
  (completionRaceBug h₀ h₁ hP).refutes (exactly_self _ _)

/-- The two-job example has probability `3/4`, not `1/2`. -/
theorem fair_two_race : completionRace (1 / 2) 2 true = 3 / 4 := by
  rw [completionRace_true (by norm_num)]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_sub_of_le (pow_le_one₀ bot_le tsub_le_self) ENNReal.one_ne_top]
  rw [ENNReal.toReal_pow, ENNReal.toReal_sub_of_le (by norm_num) ENNReal.one_ne_top]
  norm_num

/-- More workers amplify the distortion: eight fair jobs give `255/256`. -/
theorem fair_eight_race : completionRace (1 / 2) 8 true = 255 / 256 := by
  rw [completionRace_true (by norm_num)]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_sub_of_le (pow_le_one₀ bot_le tsub_le_self) ENNReal.one_ne_top]
  rw [ENNReal.toReal_pow, ENNReal.toReal_sub_of_le (by norm_num) ENNReal.one_ne_top]
  norm_num

def fairTwoRaceBug :
    BugCert (populationSampler (referenceRacePopulation (1 / 2)))
      (populationSampler (completionRacePopulation (1 / 2) 2)) Eq :=
  completionRaceBug (by norm_num) (by norm_num) (by decide)

def fairEightRaceBug :
    BugCert (populationSampler (referenceRacePopulation (1 / 2)))
      (populationSampler (completionRacePopulation (1 / 2) 8)) Eq :=
  completionRaceBug (by norm_num) (by norm_num) (by decide)

end
end RelOL.Prob.ParallelSampling

/-!
## Duplicate delivery can preserve every marginal and still bias a population

The mutant samples the first value, then independently decides whether to reuse
that ticket as the second result. Otherwise it draws a fresh second ticket.
With fair values and a fair reuse decision both output marginals remain fair,
and all four populations retain positive mass, but the mixed pair loses half
its probability. The complete population contract detects this loss of independence.
-/

namespace RelOL.Prob.ParallelSampling

open scoped ENNReal
noncomputable section

def independentPair (θ : ℝ≥0∞) : Weight (Bool × Bool) :=
  Weight.bind (raceCoin θ) fun a => pushforward (fun b => (a, b)) (raceCoin θ)

def duplicationMutant (θ δ : ℝ≥0∞) : Weight (Bool × Bool) :=
  Weight.bind (raceCoin θ) fun a => Weight.bind (raceCoin δ) fun reuse =>
    if reuse then Weight.pure (a, a) else
      pushforward (fun b => (a, b)) (raceCoin θ)

theorem independentPair_apply (θ : ℝ≥0∞) (a b : Bool) :
    independentPair θ (a, b) = raceCoin θ a * raceCoin θ b := by
  cases a <;> cases b <;> simp [independentPair, pushforward, Weight.bind, Weight.pure]

theorem duplicationMutant_apply (θ δ : ℝ≥0∞) (a b : Bool) :
    duplicationMutant θ δ (a, b) =
      raceCoin θ a * ((1 - δ) * raceCoin θ b + if a = b then δ else 0) := by
  cases a <;> cases b <;> simp [duplicationMutant, pushforward, Weight.bind, Weight.pure, add_comm]

theorem independentPair_probability {θ : ℝ≥0∞} (hθ : θ ≤ 1) :
    Weight.IsProbability (independentPair θ) := by
  apply (raceCoin_isProbability hθ).bind
  intro a
  simpa only [Weight.IsProbability, mass_pushforward] using raceCoin_isProbability hθ

theorem duplicationMutant_probability {θ δ : ℝ≥0∞} (hθ : θ ≤ 1) (hδ : δ ≤ 1) :
    Weight.IsProbability (duplicationMutant θ δ) := by
  apply (raceCoin_isProbability hθ).bind
  intro a
  apply (raceCoin_isProbability hδ).bind
  intro reuse
  cases reuse with
  | false =>
      simpa only [Bool.false_eq_true, ↓reduceIte, Weight.IsProbability, mass_pushforward]
        using raceCoin_isProbability hθ
  | true => exact Weight.isProbability_pure _

theorem independentPair_fst {θ : ℝ≥0∞} (hθ : θ ≤ 1) :
    pushforward Prod.fst (independentPair θ) = raceCoin θ := by
  simp only [independentPair, pushforward, Weight.bind_assoc,
    Weight.pure_bind]
  simp only [Weight.bind_const_of_isProbability _ (raceCoin_isProbability hθ),
    Weight.bind_pure]

theorem independentPair_snd {θ : ℝ≥0∞} (hθ : θ ≤ 1) :
    pushforward Prod.snd (independentPair θ) = raceCoin θ := by
  simp only [independentPair, pushforward, Weight.bind_assoc,
    Weight.pure_bind, Weight.bind_pure,
    Weight.bind_const_of_isProbability _ (raceCoin_isProbability hθ)]

theorem duplicationMutant_fst {θ δ : ℝ≥0∞} (hθ : θ ≤ 1) (hδ : δ ≤ 1) :
    pushforward Prod.fst (duplicationMutant θ δ) = raceCoin θ := by
  rw [duplicationMutant, pushforward_bind]
  have hinner (a : Bool) :
      pushforward Prod.fst (Weight.bind (raceCoin δ) fun reuse =>
        if reuse then Weight.pure (a, a) else
          pushforward (fun b => (a, b)) (raceCoin θ)) = Weight.pure a := by
    rw [pushforward_bind]
    have hb (reuse : Bool) : pushforward Prod.fst
        (if reuse then Weight.pure (a, a) else
          pushforward (fun b => (a, b)) (raceCoin θ)) = Weight.pure a := by
      cases reuse with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, pushforward, Weight.bind_assoc,
            Weight.pure_bind]
          exact Weight.bind_const_of_isProbability _ (raceCoin_isProbability hθ) _
      | true => simp
    simp only [hb, Weight.bind_const_of_isProbability _ (raceCoin_isProbability hδ)]
  simp only [hinner, Weight.bind_pure]

theorem duplicationMutant_snd {θ δ : ℝ≥0∞} (hθ : θ ≤ 1) (hδ : δ ≤ 1) :
    pushforward Prod.snd (duplicationMutant θ δ) = raceCoin θ := by
  rw [duplicationMutant, Weight.bind_comm, pushforward_bind]
  have hinner (reuse : Bool) :
      pushforward Prod.snd (Weight.bind (raceCoin θ) fun a =>
        if reuse then Weight.pure (a, a) else
          pushforward (fun b => (a, b)) (raceCoin θ)) = raceCoin θ := by
    cases reuse with
    | false => exact independentPair_snd hθ
    | true => simp [pushforward, Weight.bind_assoc, Weight.pure_bind, Weight.bind_pure]
  simp only [hinner, Weight.bind_const_of_isProbability _ (raceCoin_isProbability hδ)]

/-- A complete two-person population, retaining order. -/
def pairPopulation (p : Bool × Bool) : Result Bool := .success [p.1, p.2]

theorem pairPopulation_weight (μ : Weight (Bool × Bool)) (a b : Bool) :
    pushforward pairPopulation μ (pairPopulation (a, b)) = μ (a, b) := by
  cases a <;> cases b <;>
    simp [pushforward, Weight.bind, Fintype.sum_prod_type, Weight.pure, pairPopulation]

def duplicatePopulationDeficit :
    MassDeficitCert Eq (pushforward pairPopulation (independentPair (1 / 2)))
      (pushforward pairPopulation (duplicationMutant (1 / 2) (1 / 2))) where
  left := {pairPopulation (false, true)}
  right := {pairPopulation (false, true)}
  cover := by intro a ha b hab; simpa only [← hab] using ha
  deficit := by
    simp only [Weight.eventMass, Finset.sum_singleton, pairPopulation_weight,
      independentPair_apply, duplicationMutant_apply, raceCoin_false, raceCoin_true]
    apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
    norm_num

def duplicatePopulationBug :
    BugCert (populationSampler (pushforward pairPopulation (independentPair (1 / 2))))
      (populationSampler (pushforward pairPopulation
        (duplicationMutant (1 / 2) (1 / 2)))) Eq where
  s₀ := ()
  s₀' := ()
  deficit := by
    simpa only [populationSampler, Weight.pure_bind] using duplicatePopulationDeficit

theorem duplicate_population_contract_refuted :
    ¬ quadSem (populationSampler (pushforward pairPopulation (independentPair (1 / 2))))
      (populationSampler (pushforward pairPopulation
        (duplicationMutant (1 / 2) (1 / 2))))
      (exactly (Weight.pure ()) (Weight.pure ())) (couple Eq) :=
  duplicatePopulationBug.refutes (exactly_self _ _)

theorem fair_duplication_same_support :
    Weight.support (duplicationMutant (1 / 2) (1 / 2)) =
      Weight.support (independentPair (1 / 2)) := by
  ext ⟨a, b⟩
  cases a <;> cases b <;>
    norm_num [Weight.support, duplicationMutant_apply, independentPair_apply]

end
end RelOL.Prob.ParallelSampling
