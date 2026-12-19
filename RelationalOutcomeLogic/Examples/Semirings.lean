import RelationalOutcomeLogic.Algebra.Instances
import RelationalOutcomeLogic.Generic.Refutation
import RelationalOutcomeLogic.Generic.Asynchronous
import RelationalOutcomeLogic.Tactics
import Mathlib.Tactic.NormNum

/-!
# One program, many semirings

Countdown, route and trace programs are proved once over any summation semiring,
then read as reachability, path counts, probabilities, minimum costs and traces.
-/

open scoped ENNReal

/-!
## Programs whose interpretation changes with the scalar model

The countdown proof is shared by reachability, trace counts, probability weights,
and tropical costs. Each guarded step multiplies its path weight by `r`; the
choice of scalar operations determines what that weight means.
-/

namespace RelOL.Generic.WeightedPrograms

open RelOL.Algebra

variable {K : Type*} [Semiring K] [CompleteLattice K]
variable [SummationSemiring.{0} K] [OmegaSummationSemiring.{0} K]

noncomputable section

/-- A weighted step consumes one unit of the natural-number counter. -/
def countdownStep (r : K) (n : ℕ) : Weighted.Weight K ℕ :=
  Weighted.scale r (Weighted.pure (n - 1))

/-- A loop program expressed using the common outcome semantics. -/
def countdown (r : K) (n : ℕ) : Weighted.Weight K ℕ :=
  Generic.loopSem (fun i : ℕ => 0 < i) (countdownStep r) n

/-- One loop proof works for every scalar instance, including noncommutative ones. -/
theorem countdown_sem (r : K) (n : ℕ) :
    countdown r n = Weighted.scale (r ^ n) (Weighted.pure 0) := by
  induction n with
  | zero =>
      rw [countdown, Generic.loopSem_neg (by decide)]
      change Weighted.pure 0 = Weighted.scale (r ^ 0) (Weighted.pure 0)
      funext i
      simp [Weighted.scale]
  | succ n ih =>
      rw [countdown, Generic.loopSem_pos (Nat.zero_lt_succ n)]
      change Weighted.bind (Weighted.scale r (Weighted.pure n))
        (countdown r) = Weighted.scale (r ^ (n + 1)) (Weighted.pure 0)
      rw [Weighted.scale_bind, Weighted.pure_bind, ih]
      funext i
      simp only [Weighted.scale_apply, pow_succ', mul_assoc]

/-- The loop's total outcome weight is the same scalar power. -/
theorem countdown_mass (r : K) (n : ℕ) : Weighted.mass (countdown r n) = r ^ n := by
  rw [countdown_sem, Weighted.mass_scale, Weighted.mass_pure, mul_one]

end

end RelOL.Generic.WeightedPrograms

/-!
## One weighted asynchronous client in four scalar models

The fast machine performs one weighted countdown step. The slow machine separates
that step into a weighted transition and a unit-weight bookkeeping transition.
Joint steps contribute the arbitrary scalar `r`; the intervening left-only steps
decrease a phase rank. Counting and cost instances therefore exercise quantitative
behavior as well as scheduling, rather than only instantiating pure computations.
-/

namespace RelOL.Generic.AsyncExamples

open RelOL.Algebra Algebra.Weighted WeightedPrograms

noncomputable section

abbrev SlowState := ℕ × Bool

def catchUp (s : SlowState) : SlowState := (s.1 - 1, false)
def draw (s : SlowState) : SlowState := (s.1, true)

def Related (s : SlowState) (n : ℕ) : Prop :=
  if s.2 = true then s.1 = n + 1 else s.1 = n

def mode (p : SlowState × ℕ) : AsyncMode :=
  if p.1.2 = true then .left else if 0 < p.1.1 then .both else .done

def phaseRank (p : SlowState × ℕ) : ℕ := if p.1.2 = true then 1 else 0

section Algebraic

variable {K : Type*} [Semiring K] [SummationSemiring.{0} K]

def slowStep (r : K) (s : SlowState) : Weighted.Weight K SlowState :=
  if s.2 = true then Weighted.pure (catchUp s) else scale r (Weighted.pure (draw s))

/-- The same schedule works whether joint weight denotes probability, traces, or cost. -/
def schedule (r : K) :
    AsyncSchedule Related (fun s => 0 < s.1) (fun n => 0 < n)
      (slowStep r) (countdownStep r) where
  mode := mode
  rank := phaseRank
  guards := by
    intro s n hrel
    simp only [mode]
    split_ifs with hp hn
    · simp only [Related, ite_eq_left hp] at hrel
      omega
    · simp only [Related, ite_eq_right hp] at hrel
      exact ⟨hn, by omega⟩
    · simp only [Related, ite_eq_right hp] at hrel
      exact ⟨hn, by omega⟩
  left := by
    intro s n hrel hm
    have hp : s.2 = true := by
      by_cases hp : s.2 = true
      · exact hp
      · by_cases hn : 0 < s.1 <;> simp [mode, hp, hn] at hm
    rw [slowStep, ite_eq_left hp]
    apply Coupled.pure
    simp only [Related, ite_eq_left hp] at hrel
    constructor
    · simp only [Related, catchUp, Bool.false_eq_true, ite_false]
      omega
    · simp [phaseRank, catchUp, hp]
  right := by
    intro s n _ hm
    by_cases hp : s.2 = true <;> by_cases hn : 0 < s.1 <;>
      simp [mode, hp, hn] at hm
  both := by
    intro s n hrel hm
    have hphase : s.2 ≠ true ∧ 0 < s.1 := by
      by_cases hp : s.2 = true
      · simp [mode, hp] at hm
      · by_cases hn : 0 < s.1
        · exact ⟨hp, hn⟩
        · simp [mode, hp, hn] at hm
    rw [slowStep, ite_eq_right hphase.1]
    change Coupled Related (scale r (Weighted.pure (draw s)))
      (scale r (Weighted.pure (n - 1)))
    apply Coupled.scale
    apply Coupled.pure
    simp only [Related, ite_eq_right hphase.1] at hrel
    simp only [Related, draw, ite_true]
    omega

theorem schedule_joint_phase (r : K) (n : ℕ) :
    (schedule r).mode ((n + 1, false), n + 1) = .both := by simp [schedule, mode]

theorem schedule_left_phase (r : K) (n : ℕ) :
    (schedule r).mode ((n + 1, true), n) = .left := rfl

end Algebraic

section Ordered

variable {K : Type*} [Semiring K] [CompleteLattice K]
variable [SummationSemiring.{0} K] [OmegaSummationSemiring.{0} K]

def slowLoop (r : K) : SlowState → Weighted.Weight K SlowState :=
  Generic.loopSem (fun s => 0 < s.1) (slowStep r)

/-- The public mixed-loop rule proves the client for arbitrary scalar weights. -/
theorem async_spec (r : K) :
    prhl Related (slowLoop r) (countdown r)
      (fun s n => Related s n ∧ ¬ 0 < s.1 ∧ ¬ 0 < n) :=
  prhl_while_async (schedule r)

theorem initial_coupled (r : K) (n : ℕ) :
    Coupled (fun s i => Related s i ∧ ¬ 0 < s.1 ∧ ¬ 0 < i)
      (slowLoop r (n, false)) (countdown r n) :=
  async_spec r (n, false) n (by simp [Related])

/-- Forgetting the slow machine's phase preserves the complete weighted output. -/
theorem observed_equal (r : K) (n : ℕ) :
    pushforward Prod.fst (slowLoop r (n, false)) = countdown r n := by
  apply coupled_eq_iff.mp
  have h := (initial_coupled r n).bind
    (fun s => Weighted.pure s.1) Weighted.pure (fun s i hsi =>
      Coupled.pure (R := Eq) (by omega : s.1 = i))
  simpa only [Weighted.bind_pure, pushforward] using h

/-- The unit-weight bookkeeping leaves the product of joint weights unchanged. -/
theorem slow_mass (r : K) (n : ℕ) : mass (slowLoop r (n, false)) = r ^ n :=
  (initial_coupled r n).mass_eq.trans (countdown_mass r n)

end Ordered

/-- Boolean weights record that the common terminal outcome is reachable. -/
theorem boolean_observed (n : ℕ) :
    pushforward Prod.fst (slowLoop (1 : Reachability) (n, false)) = Weighted.pure 0 := by
  rw [observed_equal, countdown_sem]
  funext i
  simp

/-- Two distinguishable joint choices per round yield exactly `2^n` traces. -/
theorem counting_slow_mass (n : ℕ) : mass (slowLoop (2 : ℕ∞) (n, false)) = 2 ^ n :=
  slow_mass 2 n

/-- Counting weight two is exactly two additive unit-weight transitions. -/
theorem counting_joint_choices (n : ℕ) :
    slowStep (2 : ℕ∞) (n, false) =
      (Weighted.pure (n, true) : Weighted.Weight ℕ∞ SlowState) +
        Weighted.pure (n, true) := by
  funext s
  simp only [slowStep, Bool.false_eq_true, ite_false, draw, scale_apply,
    Pi.add_apply, two_mul]

/-- A probabilistic test of weight `q` is multiplied once per joint round. -/
theorem probability_slow_mass (q : ℝ≥0∞) (n : ℕ) :
    mass (slowLoop q (n, false)) = q ^ n := slow_mass q n

theorem probability_slow_subprob (q : ℝ≥0∞) (hq : q ≤ 1) (n : ℕ) :
    mass (slowLoop q (n, false)) ≤ 1 := by
  rw [slow_mass]
  exact pow_le_one₀ zero_le hq

/-- Numerical tropical costs accumulate per joint round, with no bookkeeping cost. -/
theorem tropical_slow_mass (d : ℝ≥0∞) (n : ℕ) :
    Cost.value (mass (slowLoop (Cost.ofValue d) (n, false))) = n • d := by
  rw [slow_mass]
  exact MinTropical.untrop_pow (MinTropical.trop d) n

end
end RelOL.Generic.AsyncExamples

/-!
## The same weighted programs in four models

A two-route graph and a bounded loop are defined once. The concrete scalar
instances turn their generic proofs into reachability, trace-counting,
probability-weight, and minimum-cost results.
-/

namespace RelOL.Generic.InstanceExamples

open RelOL.Algebra Algebra.Weighted WeightedPrograms

noncomputable section

section Routes

variable {K : Type*} [Semiring K] [SummationSemiring.{0} K]

/-- A direct edge to node 2, or two successive edges through node 1. -/
def routes (direct first second : K) : Weighted.Weight K ℕ :=
  scale direct (pure 2) + bind (scale first (pure 1)) (fun _ => scale second (pure 2))

/-- Choice adds route weights and sequencing multiplies edge weights. -/
theorem routes_sem (direct first second : K) :
    routes direct first second = scale (direct + first * second) (pure 2) := by
  rw [routes, scale_bind, Weighted.pure_bind]
  funext i
  simp only [Pi.add_apply, scale_apply, add_mul, mul_assoc]

/-- The generic coupling logic certifies the route-collapsing transformation. -/
theorem routes_coupled (direct first second : K) :
    Coupled Eq (routes direct first second) (scale (direct + first * second) (pure 2)) :=
  coupled_eq_iff.mpr (routes_sem direct first second)

/-- A direct route or two edges in sequence can be compiled to one action.
The computation rule compares the two command trees. The scalar calculation
works without commuting the two edge weights. -/
theorem routes_derivation [CompleteLattice K] (direct first second : K) :
    Derives (couple Eq)
      (.choice (.act fun _ : ℕ => scale direct (pure 2))
        (.seq (.act fun _ => scale first (pure 1)) (.act fun _ => scale second (pure 2))))
      (.act fun _ => scale (direct + first * second) (pure 2)) (couple Eq) := by
  rol_vcg
  exact fun _ _ _ => routes_sem direct first second

theorem routes_mass (direct first second : K) :
    mass (routes direct first second) = direct + first * second := by
  rw [routes_sem, mass_scale, mass_pure, mul_one]

theorem routes_at_destination (direct first second : K) :
    routes direct first second 2 = direct + first * second := by
  rw [routes_sem]
  simp

theorem routes_elsewhere (direct first second : K) {i : ℕ} (hi : i ≠ 2) :
    routes direct first second i = 0 := by
  rw [routes_sem]
  simp [hi]

end Routes

/-- Both alternatives reach the target; Boolean choice forgets multiplicity. -/
theorem boolean_routes : Reachability.holds (routes (1 : Reachability) 1 1 2) := by
  rw [routes_at_destination]
  exact Or.inl True.intro

/-- The two distinct routes have total trace count two. -/
theorem counting_routes : routes (1 : ℕ∞) 1 1 2 = 2 := by
  rw [routes_at_destination]
  norm_num

/-- A direct quarter-weight route and two half-weight steps have total weight one half. -/
theorem probability_routes : routes (1 / 4 : ℝ≥0∞) (1 / 2) (1 / 2) 2 = 1 / 2 := by
  rw [routes_at_destination]
  have hquarter : (1 / 2 : ℝ≥0∞) / 2 = 1 / 4 := by
    simp only [div_eq_mul_inv, one_mul]
    rw [← ENNReal.mul_inv (a := 2) (b := 2) (Or.inl (by norm_num))
      (Or.inl (by norm_num))]
    norm_num
  rw [← hquarter]
  simpa only [div_eq_mul_inv, one_mul] using ENNReal.add_halves (1 / 2 : ℝ≥0∞)

/-- The two-edge route costs 2+3, beating the direct edge of cost 7. -/
theorem tropical_routes :
    Cost.value (routes (Cost.ofValue 7) (Cost.ofValue 2) (Cost.ofValue 3) 2) = 5 := by
  rw [routes_at_destination]
  norm_num

/-- The common loop proof specializes to certain reachability. -/
theorem boolean_countdown (n : ℕ) : countdown (1 : Reachability) n = Weighted.pure 0 := by
  rw [countdown_sem]
  funext i
  simp

/-- Two distinguishable choices at each iteration give exactly `2^n` traces. -/
theorem counting_countdown (n : ℕ) : mass (countdown (2 : ℕ∞) n) = 2 ^ n :=
  countdown_mass 2 n

/-- Weight two really is the sum of two distinguishable unit-weight branches. -/
theorem counting_countdown_step (n : ℕ) :
    countdownStep (2 : ℕ∞) n =
      (Weighted.pure (n - 1) : Weighted.Weight ℕ∞ ℕ) + Weighted.pure (n - 1) := by
  funext i
  simp only [countdownStep, scale_apply, Pi.add_apply, two_mul]

/-- A repeated weighted test contributes one factor of `q` per iteration. -/
theorem probability_countdown (q : ℝ≥0∞) (n : ℕ) : mass (countdown q n) = q ^ n :=
  countdown_mass q n

/-- Unit-or-less test weights remain a subprobability in this loop. -/
theorem probability_countdown_subprob (q : ℝ≥0∞) (hq : q ≤ 1) (n : ℕ) :
    mass (countdown q n) ≤ 1 := by
  rw [countdown_mass]
  exact pow_le_one₀ zero_le hq

/-- Tropical multiplication accumulates the numerical cost of all iterations. -/
theorem tropical_countdown (d : ℝ≥0∞) (n : ℕ) :
    Cost.value (mass (countdown (Cost.ofValue d) n)) = n • d := by
  rw [countdown_mass]
  exact MinTropical.untrop_pow (MinTropical.trop d) n

/-- Dropping an alternative preserves reachable answers in the Boolean model. -/
theorem boolean_drop_route : routes (1 : Reachability) 1 1 = Weighted.pure 2 := by
  rw [routes_sem]
  have h : (1 : Reachability) + 1 * 1 = 1 := propext ⟨fun _ => True.intro, fun h => Or.inl h⟩
  rw [h]
  funext i
  simp

/-- In the counting model the same transformation still preserves support. -/
theorem counting_drop_route_same_support :
    support (routes (1 : ℕ∞) 1 1) = support (pure 2 : Weighted.Weight ℕ∞ ℕ) := by
  ext i
  by_cases hi : i = 2
  · subst i
    simp [mem_support_iff, counting_routes]
  · simp [mem_support_iff, routes_elsewhere (1 : ℕ∞) 1 1 hi, hi]

/-- Exact relational equivalence detects the lost trace despite equal supports. -/
theorem counting_drop_route_not_coupled :
    ¬ Coupled Eq (routes (1 : ℕ∞) 1 1) (pure 2) := by
  intro h
  have he := congrFun (coupled_eq_iff.mp h) 2
  rw [counting_routes] at he
  norm_num at he

/-- A reusable finite-event certificate records the lost counting weight. -/
def counting_drop_route_certificate :
    MassDeficitCert Eq (routes (1 : ℕ∞) 1 1) (Weighted.pure 2) :=
  MassDeficitCert.singletonEq 2 (by rw [counting_routes]; norm_num)

/-- Discarding the cheaper path loses minimum-cost equivalence. The scalar order
is reversed, so the numerical inequality is `5 < 7`. -/
def tropical_drop_route_certificate :
    MassDeficitCert Eq (routes (Cost.ofValue 7) (Cost.ofValue 2) (Cost.ofValue 3))
      (scale (Cost.ofValue 7) (Weighted.pure 2)) :=
  MassDeficitCert.singletonEq 2 (by
    rw [Cost.lt_iff, tropical_routes]
    norm_num)

theorem tropical_drop_route_not_coupled :
    ¬ Coupled Eq (routes (Cost.ofValue 7) (Cost.ofValue 2) (Cost.ofValue 3))
      (scale (Cost.ofValue 7) (Weighted.pure 2)) :=
  tropical_drop_route_certificate.refutes

end
end RelOL.Generic.InstanceExamples

/-!
## Noncommutative finite-trace examples

Sequencing two log actions preserves their order. The same generic weighted
semantics and countdown theorem used for numeric weights also record finite
trace languages. No infinite traces are represented by this instance.
-/

namespace RelOL.Generic.TraceExamples

open RelOL.Algebra Algebra.Weighted WeightedPrograms

noncomputable section

/-- Log one alphabet symbol. -/
def emit (a : Bool) : Language Bool := {[a]}

theorem emit_mul (a b : Bool) : emit a * emit b = ({[a, b]} : Language Bool) := by
  change Set.image2 (· ++ ·) ({[a]} : Set (List Bool)) {[b]} = {[a, b]}
  simp

/-- Two logging actions composed with the generic weighted bind. -/
def logPair (a b : Bool) : Weighted.Weight (Language Bool) Unit :=
  Weighted.bind (Weighted.scale (emit a) (Weighted.pure ()))
    (fun _ => Weighted.scale (emit b) (Weighted.pure ()))

theorem logPair_value (a b : Bool) : logPair a b () = ({[a, b]} : Language Bool) := by
  rw [logPair, scale_bind, Weighted.pure_bind]
  simpa using emit_mul a b

/-- The instance's multiplication really does not commute. -/
theorem emit_noncommutative : emit false * emit true ≠ emit true * emit false := by
  rw [emit_mul, emit_mul]
  intro h
  have he : ({[false, true]} : Set (List Bool)) = {[true, false]} := h
  have hm := Set.ext_iff.mp he [false, true]
  simp at hm

/-- Swapping two log actions is refuted by the generic exact coupling relation. -/
theorem swapped_logs_not_coupled : ¬ Coupled Eq (logPair false true) (logPair true false) := by
  intro h
  have he := congrFun (coupled_eq_iff.mp h) ()
  rw [logPair_value, logPair_value] at he
  change ({[false, true]} : Set (List Bool)) = {[true, false]} at he
  have hm := Set.ext_iff.mp he [false, true]
  simp at hm

/-- Branching between the two execution orders records both words. -/
theorem log_choice_value :
    (logPair false true + logPair true false) () =
      ({[false, true], [true, false]} : Language Bool) := by
  rw [Pi.add_apply, logPair_value, logPair_value, Language.add_def]
  change ({[false, true]} : Set (List Bool)) ∪ {[true, false]} =
    ({[false, true], [true, false]} : Set (List Bool))
  ext w
  simp [or_comm]

/-- The shared loop theorem counts iterations by concatenating the emitted word. -/
theorem logging_countdown (a : Bool) (n : ℕ) :
    Weighted.mass (countdown (emit a) n) = emit a ^ n := countdown_mass _ _

/-- A concrete two-iteration loop emits exactly two copies of its symbol. -/
theorem logging_countdown_two (a : Bool) :
    Weighted.mass (countdown (emit a) 2) = ({[a, a]} : Language Bool) := by
  rw [logging_countdown, pow_two, emit_mul]

end
end RelOL.Generic.TraceExamples
