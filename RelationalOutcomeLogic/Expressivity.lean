import RelationalOutcomeLogic.Subsumption
import RelationalOutcomeLogic.Generic.Completeness
import RelationalOutcomeLogic.Prob.Cost
import RelationalOutcomeLogic.Prob.FiniteCoupling

/-!
# Expressivity of relational outcome judgments

Each embedding characterizes derivability. Logical variables are carried by a
structural translation of commands. In particular, related inputs remain paired
when reasoning backwards from a pair of required outputs.

The separation theorems below specify the observations available to each
fragment. They do not restrict what can be done by changing the state space.
-/

universe u

namespace RelOL.Expressivity

open Generic (Derives derives_iff_quad)
open scoped ENNReal

section Sets

variable {α β γ : Type u} {c : Generic.Cmd Set α} {d : Generic.Cmd Set β}

/-- An exact input pair reduces a derivation to the postcondition on the two
sets of all reachable results. -/
theorem derives_exact_iff {X : Set α} {Y : Set β} {Q : RAssn α β} :
    Derives (Generic.exactly X Y) c d Q ↔
      Q (kleisli (Generic.sem c) X) (kleisli (Generic.sem d) Y) := by
  rw [derives_iff_quad, Generic.quad, Generic.quadSem_exactly_iff]
  rfl

/-- Unary Outcome Logic ignores the second outcome. -/
theorem ol_iff_derives {P Q : OL.Assn State} {c : Cmd} :
    OL.triple P c Q ↔ Derives (embedU P) c .skip (embedU Q) := by
  rw [derives_iff_quad]
  exact ⟨fun h X _ hp => h X hp, fun h X hp => h X ∅ hp⟩

/-- Hoare partial correctness bounds the reachable set from above. -/
theorem hoare_iff_derives {P Q : Set α} :
    (∀ x ∈ P, Generic.sem c x ⊆ Q) ↔
      Derives (Generic.exactly P (∅ : Set α)) c .skip (fun X _ => X ⊆ Q) := by
  rw [derives_exact_iff]
  constructor
  · intro h y hy
    obtain ⟨x, hx, hxy⟩ := mem_kleisli.mp hy
    exact h x hx hxy
  · exact fun h x hx _ hy => h (mem_kleisli.mpr ⟨x, hx, hy⟩)

/-- Incorrectness Logic bounds the reachable set from below. -/
theorem incorrectness_iff_derives {P Q : Set α} :
    (∀ y ∈ Q, ∃ x ∈ P, y ∈ Generic.sem c x) ↔
      Derives (Generic.exactly P (∅ : Set α)) c .skip (fun X _ => Q ⊆ X) := by
  rw [derives_exact_iff]
  exact ⟨fun h y hy => mem_kleisli.mpr (h y hy), fun h y hy => mem_kleisli.mp (h hy)⟩

/-- Extend states with an immutable valuation of the logical variables. -/
def withGhost (γ : Type u) : Generic.Cmd Set α → Generic.Cmd Set (γ × α)
  | .skip => .skip
  | .act k => .act fun p => {q | q.1 = p.1 ∧ q.2 ∈ k p.2}
  | .seq c d => .seq (withGhost γ c) (withGhost γ d)
  | .choice c d => .choice (withGhost γ c) (withGhost γ d)
  | .ite g c d => .ite (fun p => g p.2) (withGhost γ c) (withGhost γ d)
  | .while g c => .while (fun p => g p.2) (withGhost γ c)

private theorem ghost_bind {X : Set α} {Y : Set (γ × α)} {l : γ}
    {k : α → Set α} {k' : γ × α → Set (γ × α)}
    (input : ∀ m x, (m, x) ∈ Y ↔ m = l ∧ x ∈ X)
    (step : ∀ m x n y, (n, y) ∈ k' (m, x) ↔ n = m ∧ y ∈ k x) (n : γ) (y : α) :
    (n, y) ∈ kleisli k' Y ↔ n = l ∧ y ∈ kleisli k X := by
  simp only [mem_kleisli, Prod.exists, input, step]
  constructor
  · rintro ⟨m, x, ⟨rfl, hx⟩, rfl, hy⟩
    exact ⟨rfl, x, hx, hy⟩
  · rintro ⟨rfl, x, hx, hy⟩
    exact ⟨_, x, ⟨rfl, hx⟩, rfl, hy⟩

/-- Every command, including an unbounded loop, preserves the logical
valuation and has exactly its original outcomes on the program state. -/
theorem mem_withGhost (c : Generic.Cmd Set α) (l : γ) (x : α) (m : γ) (y : α) :
    (m, y) ∈ Generic.sem (withGhost γ c) (l, x) ↔ m = l ∧ y ∈ Generic.sem c x := by
  induction c generalizing l x m y with
  | skip =>
    change (m, y) ∈ ({(l, x)} : Set (γ × α)) ↔ m = l ∧ y ∈ ({x} : Set α)
    simp
  | act k => rfl
  | seq c d ih jh => exact ghost_bind (ih l x) jh m y
  | choice c d ih jh =>
    change (m, y) ∈ Generic.sem (withGhost γ c) (l, x) ∪ Generic.sem (withGhost γ d) (l, x) ↔
      m = l ∧ y ∈ Generic.sem c x ∪ Generic.sem d x
    rw [Set.mem_union, ih, jh, Set.mem_union, and_or_left]
  | ite g c d ih jh =>
    rw [withGhost]
    by_cases h : g x
    · rw [Generic.sem_ite_pos (a := (l, x)) (g := fun p => g p.2) h, Generic.sem_ite_pos h]
      exact ih l x m y
    · rw [Generic.sem_ite_neg (a := (l, x)) (g := fun p => g p.2) h, Generic.sem_ite_neg h]
      exact jh l x m y
  | «while» g c ih =>
    rw [withGhost, Generic.sem_while, Generic.sem_while, mem_loopSem, mem_loopSem,
      ← exists_and_left]
    apply exists_congr
    intro n
    induction n generalizing l x m y with
    | zero => simp
    | succ n jh =>
      by_cases h : g x
      · rw [loopIter_succ_pos (b := fun p => g p.2) (s := (l, x)) h, loopIter_succ_pos h]
        exact ghost_bind (ih l x) jh m y
      · rw [loopIter_succ_neg (b := fun p => g p.2) (s := (l, x)) h, loopIter_succ_neg h]
        simp

/-- Running an extended set transports each logical valuation independently. -/
theorem mem_ghost_image (X : Set (γ × α)) (l : γ) (y : α) :
    (l, y) ∈ kleisli (Generic.sem (withGhost γ c)) X ↔
      ∃ x, (l, x) ∈ X ∧ y ∈ Generic.sem c x := by
  simp only [mem_kleisli, Prod.exists, mem_withGhost]
  constructor
  · rintro ⟨m, x, hx, rfl, hy⟩
    exact ⟨x, hx, hy⟩
  · rintro ⟨x, hx, hy⟩
    exact ⟨l, x, hx, rfl, hy⟩

/-- A Hyper Hoare Logic triple over sets of valuations and program states.
An output can only come from an input carrying that same valuation. -/
def hyperTriple (P : OL.Assn (γ × α)) (c : Generic.Cmd Set α) (Q : OL.Assn (γ × α)) :=
  ∀ X, P X → Q {p | ∃ x, (p.1, x) ∈ X ∧ p.2 ∈ Generic.sem c x}

/-- Hyper-triples become unary outcome judgments on the extended state. -/
theorem hyperTriple_iff_derives {P Q : OL.Assn (γ × α)} :
    hyperTriple P c Q ↔ Derives (fun X _ => P X) (withGhost γ c)
      (.skip : Generic.Cmd Set α) (fun X _ => Q X) := by
  rw [derives_iff_quad]
  have image (X : Set (γ × α)) :
      kleisli (Generic.sem (withGhost γ c)) X =
        {p | ∃ x, (p.1, x) ∈ X ∧ p.2 ∈ Generic.sem c x} := by
    ext ⟨l, y⟩
    exact mem_ghost_image X l y
  unfold hyperTriple
  simp only [← image]
  exact ⟨fun h X _ hp => h X hp, fun h X hp => h X ∅ hp⟩

/-- Relational Hoare Logic quantifies over every reachable pair. -/
theorem rhl_iff_derives {R S : State → State → Prop} {c d : Cmd} :
    rhl R c d S ↔ Derives (atomW R) c d (atomW S) := by
  rw [derives_iff_quad]
  exact rhl_iff_quad

variable {R S : α → β → Prop}

/-- Relational incorrectness requires every specified output pair to be
reachable from some *related* input pair. The initial left state is a shared
logical variable. Joining on it prevents spurious pairs of unrelated runs. -/
theorem relational_incorrectness_iff_derives :
    (∀ u v, S u v → ∃ x y, R x y ∧ u ∈ Generic.sem c x ∧ v ∈ Generic.sem d y) ↔
      Derives (Generic.exactly {p : α × α | p.1 = p.2} {p : α × β | R p.1 p.2})
        (withGhost α c) (withGhost α d)
        (fun X Y => ∀ u v, S u v → ∃ x, (x, u) ∈ X ∧ (x, v) ∈ Y) := by
  rw [derives_exact_iff]
  simp only [mem_ghost_image, Set.mem_ofPred_eq]
  constructor
  · intro h u v s
    obtain ⟨x, y, r, hu, hv⟩ := h u v s
    exact ⟨x, ⟨x, rfl, hu⟩, y, r, hv⟩
  · intro h u v s
    obtain ⟨x, ⟨a, rfl, hu⟩, y, r, hv⟩ := h u v s
    exact ⟨_, y, r, hu, hv⟩

/-- Every left outcome has a matching right outcome, the ∀∃ fragment. -/
theorem forall_exists_iff_derives :
    (∀ x y, R x y → ∀ u ∈ Generic.sem c x, ∃ v ∈ Generic.sem d y, S u v) ↔
      Derives (coupleL R) c d (coupleL S) := by
  rw [derives_iff_quad]
  exact (quadSem_coupleL_lift_iff (k := Generic.sem c) (k' := Generic.sem d)).symm

/-- Refinement compares the sets of possible final states at each input. -/
theorem refinement_iff_derives {d : Generic.Cmd Set α} :
    (∀ x, Generic.sem c x ⊆ Generic.sem d x) ↔ Derives (coupleL Eq) c d (coupleL Eq) := by
  rw [← forall_exists_iff_derives]
  constructor
  · rintro h x _ rfl u hu
    exact ⟨u, h x hu, rfl⟩
  · intro h x u hu
    obtain ⟨_, hv, rfl⟩ := h x x rfl u hu
    exact hv

/-- Generalized noninterference matches the observable result from every
pair of input states. The match may depend on the left run. -/
theorem gni_iff_derives (low : α → γ) :
    (∀ x y, ∀ u ∈ Generic.sem c x, ∃ v ∈ Generic.sem c y, low u = low v) ↔
      Derives (coupleL (fun _ _ => True)) c c (coupleL (fun u v => low u = low v)) := by
  rw [← forall_exists_iff_derives]
  simp

/-- An ∃∃ violation needs just one bad pair among the reachable outcomes. -/
theorem violation_iff_derives {x : α} {y : β} :
    (∃ u ∈ Generic.sem c x, ∃ v ∈ Generic.sem d y, S u v) ↔
      Derives (Generic.exactly {x} {y}) c d (Generic.oplus (atom S) Generic.rtop) := by
  rw [derives_exact_iff, kleisli_singleton, kleisli_singleton, atom_oplus_top_iff]

/-- Equality of the two output sets cannot be factored into two independent
unary OL postconditions. This holds even on singleton Boolean outcomes. -/
theorem equality_not_independent_ol :
    ¬ ∃ P Q : OL.Assn Bool, ∀ x y : Bool, couple Eq {x} {y} ↔ P {x} ∧ Q {y} := by
  rintro ⟨P, Q, h⟩
  have p := ((h false false).mp (couple_singleton_iff.mpr rfl)).1
  have q := ((h true true).mp (couple_singleton_iff.mpr rfl)).2
  exact Bool.false_ne_true (couple_singleton_iff.mp ((h false true).mpr ⟨p, q⟩))

end Sets

section Weights

variable {α β : Type u} {c : Prob.Cmd α} {d : Prob.Cmd β}
  {R S : α → β → Prop} {P Q : Prob.RAssn α β}

/-- Exact semantic pRHL coincides with derivable coupling judgments. -/
theorem prhl_iff_derives :
    Generic.prhl R (Generic.sem c) (Generic.sem d) S ↔
      Derives (Generic.couple R) c d (Generic.couple S) :=
  Generic.prhl_iff_quad.trans derives_iff_quad.symm

/-- A failed coupling judgment over finite-support outputs has a related
input pair and a checked deficit, possibly with the sides exchanged. -/
theorem not_derives_couple_iff_deficit
    (finite : ∀ x y, R x y → (Weight.support (Generic.sem c x)).Finite ∧
      (Weight.support (Generic.sem d y)).Finite) :
    ¬ Derives (Generic.couple R) c d (Generic.couple S) ↔
      ∃ x y, R x y ∧
        let μ := Generic.sem c x
        let ν := Generic.sem d y
        Nonempty (Generic.MassDeficitCert (Prob.supportRel S μ ν) μ ν) ∨
          Nonempty (Generic.MassDeficitCert (flip (Prob.supportRel S μ ν)) ν μ) := by
  rw [← prhl_iff_derives, Generic.prhl]
  push Not
  refine exists_congr fun x => exists_congr fun y => and_congr_right fun h => ?_
  exact Prob.not_coupled_iff_deficit (finite x y h).1 (finite x y h).2

/-- For finite states and probability outputs, the existing program bug
certificate is complete. Its witness states must satisfy the input relation. -/
theorem not_derives_couple_iff_bugCert [Finite α] [Finite β]
    (prob : ∀ x y, R x y → Weight.IsProbability (Generic.sem c x) ∧
      Weight.IsProbability (Generic.sem d y)) :
    ¬ Derives (Generic.couple R) c d (Generic.couple S) ↔
      ∃ C : Generic.BugCert (Prob.semLift c) (Prob.semLift d) S, R C.s₀ C.s₀' := by
  rw [← prhl_iff_derives]
  constructor
  · intro h
    unfold Generic.prhl at h
    push Not at h
    obtain ⟨x, y, hr, bad⟩ := h
    obtain ⟨p, q⟩ := prob x y hr
    obtain ⟨cert⟩ := (Prob.not_coupled_iff_massDeficitCert p q).mp bad
    exact ⟨⟨x, y, by simpa only [Prob.semLift_pure] using cert⟩, hr⟩
  · rintro ⟨C, hr⟩
    exact C.refutes_prhl hr

/-- A derivable pair of expectation bounds is equivalent to bounding the
two backward expectations on every permitted input. -/
theorem expectation_iff_derives {f : α → ℝ≥0∞} {g : β → ℝ≥0∞} {p q : ℝ≥0∞} :
    (∀ μ ν, P μ ν →
      Weight.expectation μ (fun x => Weight.expectation (Generic.sem c x) f) ≤ p ∧
      Weight.expectation ν (fun y => Weight.expectation (Generic.sem d y) g) ≤ q) ↔
    Derives P c d (Prob.expectationLe f g p q) := by
  rw [derives_iff_quad]
  change _ ↔ ∀ μ ν, P μ ν → Weight.expectation (Weight.bind μ (Generic.sem c)) f ≤ p ∧
    Weight.expectation (Weight.bind ν (Generic.sem d)) g ≤ q
  simp only [Weight.expectation_bind]

/-- With an explicit cost for each starting state, expected-cost judgments
are a family of derivations. The pre-pair fixes the running cost and budget,
while the post-pair determines the terminal potential. -/
theorem cost_iff_derives {costL preL postL : α → ℝ≥0∞} {costR preR postR : β → ℝ≥0∞} :
    Prob.CostQuad P ⟨Generic.sem c, costL⟩ ⟨Generic.sem d, costR⟩ Q preL preR postL postR ↔
      ∀ μ ν, P μ ν → Derives (Generic.exactly μ ν) c d (fun μ' ν' =>
        Q μ' ν' ∧
        Weight.expectation μ costL + Weight.expectation μ' postL ≤ Weight.expectation μ preL ∧
        Weight.expectation ν costR + Weight.expectation ν' postR ≤ Weight.expectation ν preR) := by
  simp only [derives_iff_quad, Generic.quad, Generic.quadSem_exactly_iff]
  constructor
  · intro h μ ν hp
    have left := h.left μ ν hp
    have right := h.right μ ν hp
    rw [Prob.CostedKernel.expectation_wp] at left right
    exact ⟨h.outcome μ ν hp, left, right⟩
  · intro h
    refine ⟨fun μ ν hp => (h μ ν hp).1, ?_, ?_⟩
    · intro μ ν hp
      rw [Prob.CostedKernel.expectation_wp]
      exact (h μ ν hp).2.1
    · intro μ ν hp
      rw [Prob.CostedKernel.expectation_wp]
      exact (h μ ν hp).2.2

/-- Split off weight `p` at a chosen state on both sides. The rest is unconstrained. -/
noncomputable def commonMassAt (x : α) (p : ℝ≥0∞) : Prob.RAssn α α :=
  Generic.oplus (Generic.exactly (p • Weight.pure x) (p • Weight.pure x)) Generic.rtop

/-- The quantitative split tests a lower bound on both point probabilities. -/
theorem commonMassAt_iff {x : α} {p : ℝ≥0∞} {μ ν : Weight α} :
    commonMassAt x p μ ν ↔ p ≤ μ x ∧ p ≤ ν x := by
  classical
  constructor
  · rintro ⟨_, μ', _, ν', rfl, rfl, ⟨rfl, rfl⟩, _⟩
    simp [Weight.outcome_add, Weight.pure_apply]
  · rintro ⟨hμ, hν⟩
    have piece {τ : Weight α} (h : p ≤ τ x) : p • Weight.pure x ≤ τ := by
      intro i
      by_cases hi : i = x <;> simp [Weight.pure_apply, hi, h]
    let m : Weight α := p • Weight.pure x
    exact ⟨m, μ - m, m, ν - m, funext fun i => (add_tsub_cancel_of_le (piece hμ i)).symm,
      funext fun i => (add_tsub_cancel_of_le (piece hν i)).symm, ⟨rfl, rfl⟩, trivial⟩

/-- Even on normalized outcomes no single pRHL postrelation can test this
quantitative split. A joint for a two-point mixture permits a point-mass
coupling at the other state, where the lower bound fails. -/
theorem split_not_single_coupling {x y : α} (hne : x ≠ y)
    {p q : ℝ≥0∞} (hp : p ≠ 0) (hq : q ≠ 0) (total : p + q = 1) :
    ¬ ∃ T : α → α → Prop, ∀ μ ν : Weight α, Weight.IsProbability μ → Weight.IsProbability ν →
      (commonMassAt x p μ ν ↔ Prob.Coupled T μ ν) := by
  classical
  rintro ⟨T, test⟩
  let μ : Weight α := p • Weight.pure x + q • Weight.pure y
  have prob : Weight.IsProbability μ := by
    simp [Weight.IsProbability, μ, Weight.mass_add, Weight.mass_smul, total]
  have ok : commonMassAt x p μ μ :=
    Prob.oplus_intro (Generic.exactly_self _ _) (show Generic.rtop _ _ from trivial)
  have joint := (test μ μ prob prob).mp ok
  have sy : y ∈ Weight.support μ := by
    simp [Weight.mem_support_iff, μ, Weight.pure_apply, hne.symm, hq]
  obtain ⟨z, _, edge⟩ := joint.support_couple.1 y sy
  have point := (test _ _ (Weight.isProbability_pure y) (Weight.isProbability_pure z)).mpr
    (Prob.Coupled.pure edge)
  have bad := (commonMassAt_iff.mp point).1
  simp [Weight.pure_apply, hne, hp] at bad

/-- An assertion with access only to the two supports cannot distinguish
equal probabilities from unequal ones with the same support. -/
theorem equality_not_support_only {μ ν : Weight α}
    (p : Weight.IsProbability μ) (q : Weight.IsProbability ν)
    (same : Weight.support μ = Weight.support ν) (ne : μ ≠ ν) :
    ¬ ∃ H : Set α → Set α → Prop, ∀ η ξ : Weight α,
      Weight.IsProbability η → Weight.IsProbability ξ →
      (Prob.Coupled Eq η ξ ↔ H (Weight.support η) (Weight.support ξ)) := by
  rintro ⟨H, test⟩
  have good := (test μ μ p p).mp (Prob.coupled_eq_iff.mpr rfl)
  apply ne
  apply Prob.coupled_eq_iff.mp
  apply (test μ ν p q).mpr
  rwa [← same]

end Weights

end RelOL.Expressivity
