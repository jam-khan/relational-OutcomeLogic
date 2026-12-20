import RelationalOutcomeLogic
import Kuno.Schedule.Pack
import Kuno.Logic.Kernels
import Kuno.Compiler.Alias
import Kuno.Compiler.Recovery
import Kuno.Compiler.Shuffle
import Kuno.Compiler.Subset
import Kuno.Compiler.Weighted

/-!
Check both model instances, exercise the public tactics, and inspect proof
dependencies of command derivations separately from their semantic clients.
-/

open RelOL
open RelOL.Generic (Derives)
open scoped ENNReal

universe u

section Instances

example (P Q : RelOL.RAssn State State) (c d : RelOL.Cmd) :
    Derives P c d Q ↔ ⦃P⦄ c ~ d ⦃Q⦄ := Generic.derives_iff_quad

example {α β : Type u} (P Q : Prob.RAssn α β) (c : Prob.Cmd α) (d : Prob.Cmd β) :
    Derives P c d Q ↔ Generic.quad P (Generic.sem c) (Generic.sem d) Q :=
  Generic.derives_iff_quad

end Instances

section Tactics

example : (1 / 2 : ℝ≥0∞) - 1 / 3 = 1 / 6 := by rol_num
example : (1 / 6 : ℝ≥0∞) < 1 / 3 := by rol_num
example : (3 / 8 : ℝ≥0∞)⁻¹ = 8 / 3 := by rol_num

-- Comparing only real projections would conflate zero with infinite weight.
example : True := by
  fail_if_success
    suffices (∞ : ℝ≥0∞) = 0 by trivial
    rol_num
  trivial

-- A coupling contains an existential joint. Opening it as an arbitrary
-- shared witness would destroy the information needed by the sampling rule.
example (c : Prob.Cmd Bool) (d : Prob.Cmd ℕ) (R S : Bool → ℕ → Prop)
    (h : Derives (Generic.couple R) c d (Generic.couple S)) :
    Derives (Generic.couple R) c d (Generic.couple S) := by
  fail_if_success rol_step
  exact h

-- With one active side, fixed inputs should leave exactly the local postcondition.
example (μ : Weight Bool) (ν : Weight ℕ) (k : ℕ → Weight ℕ)
    (Q : Prob.RAssn Bool ℕ) (localStep : Q μ (Weight.bind ν k)) :
    Derives (Generic.exactly μ ν) .skip (.act k) Q := by
  rol_step
  exact localStep

example (P Q : RelOL.RAssn Bool ℕ) :
    Generic.entail (Generic.both P Q) (Generic.both Q P) := by rol_entail

example (P : ℕ → Prob.RAssn Bool ℕ) :
    Generic.entail (Generic.existsA fun i => Generic.both (P i) (Prob.massEq 1 1))
      (Prob.massEq 1 1) := by rol_entail

example (P : Prop) (Q : Prob.RAssn Bool ℕ) :
    Derives (Generic.existsA fun _ : P => Q) .skip .skip Q := by rol

example (k : Bool → Weight Bool)
    (hk : ∀ a, Weight.IsProbability (k a)) (r : ℝ≥0∞) :
    Derives (Prob.scale r (Prob.massEq 1 1)) (.act k) (.act k)
      (Prob.scale r (Prob.massEq 1 1)) := by
  rol

example (g : Bool → Prop) :
    Derives (Generic.couple Eq : Prob.RAssn Bool Bool) (.ite g .skip .skip)
      (.ite g .skip .skip) (Generic.couple Eq) := by
  rol_step
  · rintro a _ rfl
    exact Iff.rfl
  · exact .skip_of_entail (Generic.couple_mono fun _ _ h => h.1)
  · exact .skip_of_entail (Generic.couple_mono fun _ _ h => h.1)

example (f : Bool → ℝ≥0∞) (r : ℝ≥0∞) :
    Derives (Prob.expectationLe f f r r) (.act Weight.pure) (.act Weight.pure)
      (Prob.expectationLe f f r r) := by rol

example (k : Bool → Weight Bool) (l : ℕ → Weight ℕ) :
    Derives (Generic.onSupport (fun _ => True) (fun _ => True)) (.act k) (.act l)
      (Generic.both Generic.rtop (Generic.onSupport (fun _ => True) (fun _ => True))) := by rol

example (P : Set Bool → Set ℕ → Prop) (g : Bool → Bool) (h : ℕ → ℕ)
    (R : Bool → ℕ → Prop) (c : Generic.Cmd Set Bool) (d : Generic.Cmd Set ℕ)
    (mid : Derives P c d (atom fun x y => R (g x) (h y))) :
    Derives P (.seq c (.assign g)) (.seq d (.assign h)) (atom R) := by
  rol_step
  exact mid

example (r : ℝ≥0∞) (f : Bool → ℝ≥0∞) (g : ℕ → ℝ≥0∞) :
    Generic.entail (Prob.scale r (Prob.expectationLe f g 1 2))
      (Prob.expectationLe f g (r * 1) (r * 2)) := by rol_entail

example (μ : Weight Bool) (r : ℝ≥0∞) (n : ℕ) :
    OutcomeModel.SupportedIn (fun x : ℕ × Bool => x.1 = n)
      (r • Prob.pushforward (fun b => (n, b)) μ) := by rol_support

example (R : Bool → ℕ → Prop) (k : Bool → Weight Bool)
    (hk : ∀ a, Weight.IsProbability (k a))
    (pres : ∀ a b, R a b → ∀ t ∈ Weight.support (k a), R t b) :
    Derives (Generic.couple R) (.act k) .skip (Generic.couple R) := by rol

-- A fixed budget is limit-closed, but repeating it at every exit cannot
-- be justified by an instance of sum closure.
example (p q : ℝ≥0∞) :
    Generic.Admissible (Prob.massEq p q : Prob.RAssn Bool Bool) := by
  fail_if_success
    have : Generic.SumClosed (Prob.massEq p q : Prob.RAssn Bool Bool) := by infer_instance
  infer_instance

example (R : Bool → ℕ → Prop) (p q : ℕ → ℝ≥0∞) (f : Bool → ℝ≥0∞) (g : ℕ → ℝ≥0∞) :
    Generic.SumConverges
      (fun n => Generic.both (Generic.couple R)
        (Generic.both (Prob.massEq (p n) (q n)) (Prob.expectationLe f g (p n) (q n))))
      (Generic.both (Generic.couple R)
        (Generic.both (Prob.massEq (∑' n, p n) (∑' n, q n))
          (Prob.expectationLe f g (∑' n, p n) (∑' n, q n)))) := by
  rol_converges

example (R : Bool → ℕ → Prop) (p : ℕ → ℝ≥0∞) (ε : ℝ≥0∞) (h : (∑' n, p n) ≤ ε) :
    Generic.SumConverges (fun n => Prob.approxCouple (p n) R) (Prob.approxCouple ε R) := by
  rol_converges
  exact h

example (R : Bool → ℕ → Prop) :
    Generic.SumClosed (Generic.both (Prob.approxCouple 0 R) (Prob.massEq 0 0)) := by
  infer_instance

example (R : Bool → ℕ → Prop) (B : Bool → Weight ℕ) :
    Generic.SumClosed (Generic.both (Generic.couple R) (Generic.lifted B)) := by
  infer_instance

example (R : Bool → ℕ → Prop) :
    Generic.SumConverges (fun _ => RelOL.coupleL R) (RelOL.coupleL R) := by
  rol_converges

example (g : Bool → Prop) (h : ℕ → Prop) (R : Bool → ℕ → Prop)
    (c : Prob.Cmd Bool) (d : Prob.Cmd ℕ) (A : Prob.RAssn Bool ℕ)
    (active : Generic.entail A (Generic.onSupport g h))
    (step : Derives A c d (Generic.oplus A (Generic.both (Generic.couple R)
      (Generic.onSupport (fun a => ¬ g a) (fun b => ¬ h b))))) :
    let E : Prob.RAssn Bool ℕ := Generic.both (Generic.couple R)
      (Generic.onSupport (fun a => ¬ g a) (fun b => ¬ h b))
    Derives (Generic.oplus A E) (.while g c) (.while h d) E := by
  intro E
  rol_vcg (active := fun _ => A) (exits := fun _ => E)

example (k : Bool → Weight Bool) :
    Derives (Generic.couple Eq) (.act k) (.act k) (Generic.couple Eq) := by rol

example (law : Weight Bool) :
    Derives (Generic.couple Eq)
      (Prob.Cmd.draw (fun _ : ℕ => law) (fun n b => if b then n + 1 else n))
      (Prob.Cmd.draw (fun _ : ℕ => law) (fun n b => if b then n + 1 else n))
      (Generic.couple Eq) := by
  rol_rnd fun _ _ _ => Equiv.refl Bool
  · intros; rfl
  · rintro a _ rfl _ _
    rfl

example : Derives ⌈x = y' ∧ z = z'⌉ʷ (x ::= x + 1) (y ::= y + 1) ⌈x = y' ∧ z = z'⌉ʷ := by
  rol_frame {"x"} {"y"}
  rol_assign

-- Neither a write to the frame nor an opaque store predicate can be
-- silently treated as independent.
example (F : State → State → Prop) (h : State.Stable {"x"} {"y"} F) :
    State.Stable {"x"} {"y"} F := by
  fail_if_success rol_stable
  exact h

example (h : State.Stable {"x"} {"y"} (fun s t => s "x" = t "y")) :
    State.Stable {"x"} {"y"} (fun s t => s "x" = t "y") := by
  fail_if_success rol_stable
  exact h

end Tactics

section VCG

-- A synchronized loop may start with a stronger relation than its invariant.
example :
    Derives (Generic.couple (fun a b : ℕ => a = b ∧ a ≤ 10) : Prob.RAssn ℕ ℕ)
      (.while (· > 0) (.assign (· - 1))) (.while (· > 0) (.assign (· - 1)))
      (Generic.couple fun a b => a = 0 ∧ b = 0) := by
  fail_if_success rol_compute
  relol_vcg (invariant := Eq)

example (k : Bool → Weight Bool) :
    Derives (Generic.couple Eq) (.seq (.act k) (.ite (· = true) .skip .skip))
      (.act k) (Generic.couple Eq) := by
  rol_vcg

-- The two programs have different shapes. The remaining fact is about
-- a Boolean expression, with no command semantics to unfold.
example (k : Bool → Weight Bool) :
    Derives (Generic.couple Eq) (.seq (.act k) (.ite (· = true) (.assign (!·)) .skip))
      (.seq (.act k) (.assign (fun _ => false))) (Generic.couple Eq) := by
  rol_compute
  rintro a _ rfl
  congr 1
  funext b
  cases b <;> simp

example : Derives (Generic.exactly (Weight.pure true) (Weight.pure false) : Prob.RAssn Bool Bool)
    (.seq .skip (.ite (· = true) (.assign (!·)) .skip)) .skip
    (Generic.exactly (Weight.pure false) (Weight.pure false)) := by
  rol_vcg

example (p q : ℝ≥0∞) :
    Prob.semLift (.seq (.act (fun _ => p • Weight.pure true + q • Weight.pure false))
      (.ite (· = true) (.assign (!·)) .skip)) (Weight.pure true) =
      p • Weight.pure false + q • Weight.pure false := by symexec

example (k : Bool → Weight Bool) :
    Derives (Generic.couple Eq) (.seq (.act k) (.assign id)) (.seq (.act k) (.assign id))
      (Generic.couple Eq) := by
  relol_step
  relol

example (k : Bool → Weight Bool) (x : Bool) :
    Derives (Generic.exactly (Weight.pure x) (Weight.pure x)) (.choice (.act k) .skip)
      (.act k) (Generic.exactly (k x + Weight.pure x) (k x)) := by rol_vcg

example (x : Bool) :
    Derives (Generic.exactly ({x} : Set Bool) ({x} : Set Bool))
      (.choice .skip .skip) .skip (Generic.exactly ({x} : Set Bool) ({x} : Set Bool)) := by
  rol_vcg

example (k : ℕ → Weight ℕ) :
    Derives (Generic.couple Eq)
      (.seq (.act k) (.seq (.while (· > 0) (.assign (· - 1))) (.assign (· + 1))))
      (.seq (.act k) (.seq (.while (· > 0) (.assign (· - 1))) (.assign (· + 1))))
      (Generic.couple (fun a b => a = b)) := by
  rol_vcg (invariant := Eq)

-- After substituting the assignments, equality coupling is enough.
example (k : ℕ → Weight ℕ) :
    Derives (Generic.couple Eq)
      (.seq (.act k) (.assign (· + 1)))
      (.seq (.act k) (.assign (· + 1))) (Generic.couple Eq) := by
  rol_vcg

-- Exact inputs, heterogeneous kernels and guards should leave only the local fact.
example (f : Bool → Weight ℕ) (g : Bool → Weight Unit)
    (Q : Prob.RAssn ℕ Unit) (ok : Prop) (s : Bool) (localStep : ok → Q (f s) (g s)) :
    Generic.quad (Generic.guardedInput ok s) f g Q := by
  rol_vcg

example (f : Bool → Weight ℕ) (g : Bool → Weight Unit) (μ ν : Weight Bool)
    (Q : Prob.RAssn ℕ Unit) (localStep : Q (Weight.bind μ f) (Weight.bind ν g)) :
    Generic.quad (Generic.exactly μ ν) f g Q := by
  rol_vcg

example (f : Bool → Weight ℕ) (g : Unit → Weight ℕ)
    (B : Bool → Weight Unit) (step : ∀ b, Weight.bind (B b) g = f b) :
    Generic.quad (Generic.lifted B) f g (Generic.lifted Weight.pure) := by
  rol_vcg

example (k : ℕ → Weight Bool) (l : Unit → Weight Bool) (eq : ∀ n u, k n = l u) :
    Generic.quad (Generic.couple fun _ _ => True) k l (Generic.couple Eq) := by
  rol_vcg
  exact fun a b _ => eq a b

-- The two guard tests disagree. Each loop still preserves its own support.
example : Derives (Generic.onSupport (fun _ => True) (fun _ => True))
    (.while (fun _ : Bool => True) (.skip : Generic.Cmd Set Bool))
    (.while (fun _ : Bool => False) .skip)
    (Generic.onSupport (fun _ => True ∧ ¬ True) (fun _ => True ∧ ¬ False)) := by
  rol_vcg

-- Normalization in a single step must leave sibling goals untouched.
example (k l : Bool → Weight ℕ) (Q : Prob.RAssn ℕ ℕ) (h : Q (k true) (l true)) :
    Generic.quad (Generic.exactly (Weight.pure true) (Weight.pure true)) k l Q ∧
    Weight.bind (Weight.pure true) k = k true := by
  constructor
  rol_quad
  exact h
  exact Weight.pure_bind _ _

-- The kernel tactic must leave plain assertion applications alone.
example (P : Prob.RAssn Bool Bool) (μ : Weight Bool) (h : P μ μ) : P μ μ := by
  fail_if_success rol_quad
  exact h

end VCG

section FiniteChecks

open Prob.Finite
open scoped NNRat

private def half : Row Bool := fun _ => 1/2
private def bits := [false, true]

-- A joint needs both marginals and support. This one splits one row in two.
example : IsJoint (fun _ _ => True) (point true) half
    (fun p => if p.1 then 1/2 else 0) := by decide +kernel
example : ¬ IsJoint Eq half half (fun _ => 1/4) := by decide +kernel
example : ¬ IsJoint (fun _ _ => True) half half
    (fun p => if p.2 then 1/2 else 0) := by decide +kernel
example : ¬ IsDeficit Eq half half {true} ∅ := by decide +kernel
example : (search (· ≠ ·) half half bits bits).verdict = some true := by decide +kernel

-- Missing outcomes and exhausted cut budgets must never manufacture evidence.
example : (search Eq half half [true] [true]).verdict = none := by decide +kernel
example : (search Eq half (point true) bits bits 0).verdict = none := by decide +kernel

-- In this order greedy matching strands the second row, despite a feasible joint.
private def edge (a b : Bool) : Prop := a = false ∨ b = false
private instance : DecidableRel edge := fun a b =>
  inferInstanceAs (Decidable (a = false ∨ b = false))
example : (search edge half half bits bits).verdict = none := by decide +kernel
example : (search edge half half bits bits.reverse).verdict = some true := by decide +kernel

-- One test enters the body but leaves no fuel for an exit. Only a reverse
-- cut witnesses the missing mass. With two tests the finite run completes.
private def trial (n : ℕ) := Program.truncate id (Program.assign (!·)) n
example : (search Eq ((trial 1).run true) (point false) bits bits).verdict = some false := by
  decide +kernel
example : (search Eq ((trial 2).run true) (point false) bits bits).verdict = some true := by
  decide +kernel

-- Additive choice sums both rows without normalizing them.
example : (Program.choice (.act fun _ => half) .skip).run true true = 3/2 := by decide +kernel

end FiniteChecks

section SamplerChecks

open Kuno.Lang Kuno.Logic Kuno.Schedule.Pack

-- Composition keeps the observation fixed, including for a randomized client.
example {β γ : Type} {w : ℕ} {g : Shape} {I : Contract w g β}
    {a b c : Stmt w g} (ab : I.Equivalent a b) (cb : I.Equivalent c b)
    (s : Store w g) (u : Supply w) (ok : I.allowed s u) (k : β → Weight γ) :
    Weight.bind (u.law a s) (fun r => k (I.observe r)) =
      Weight.bind (u.law c s) (fun r => k (I.observe r)) :=
  (ab.trans cb.symm).bind s u ok k

-- A closed caller can repeat the replacement. Exposing the cursor breaks it.
example (client : contract.Client) (n : ℕ) :
    contract.transcript original.body client n [] = contract.transcript packed.body client n [] :=
  equivalent.transcript client n

example : ¬ (Contract.mk contract.allowed id).Equivalent original.body packed.body := by
  intro law
  have ok : contract.allowed initial (.finite 2) := ⟨rfl, le_rfl⟩
  apply full_ne (.finite 2) ok
  simpa only [Prob.pushforward, id_eq, Weight.bind_pure] using law initial (.finite 2) ok

-- Hiding the cursor cannot authorize a one-word buffer.
example : ¬ Claim initial (.finite 1) original.body packed.body
    (fun x y => x.closed = y.closed) := by
  intro proof
  have eq := Prob.coupled_eq_iff.mp
    (proof.sound.pushforward Result.closed Result.closed (fun _ _ h => h))
  exact (finite_closed_iff 1).mp eq rfl

-- Public and private bits are each fair, but the history reveals the residual.
private noncomputable def copiedBit : Weight (Bool × ℕ) :=
  fun p => if p.2 = p.1.toNat then 1 / 2 else 0

example : Weight.bind copiedBit (Kuno.redraw (fun _ => 2)) ≠ copiedBit := by
  intro eq
  obtain ⟨_, row⟩ := Kuno.redraw_eq_iff.mp eq
  have zero := row false 0
  have one := row false 1
  norm_num [copiedBit] at zero one
  have contradiction := zero.trans one.symm
  norm_num at contradiction

open Kuno.Lang.Programs.Weighted

-- Pass a ticket equality directly to the compiler result, including exhaustion.
open RelOL.Prob in
example {a : Table} {m d : ℕ} (h : Blocks a m d) (sync : 2 ^ 64 % (m * d) = 2 ^ 64 % m)
    (k : ℕ) :
    pushforward (observe ∘ answer a (m * d) (fun i => label a d (i / d))) (iid (Kuno.uniform (2 ^ 64)) k) =
      pushforward (observe ∘ answer (compact a m d) m (label a d)) (iid (Kuno.uniform (2 ^ 64)) k) := by
  let : Nonempty (Fin d) := ⟨⟨0, h.factor⟩⟩
  exact (compiled_of_law h.source h.target
    (ticket_eq (C := Fin d) finProdFinEquiv.symm (fun _ => rfl)) sync).2 k

#guard compact #[2,2,8] 6 2 == #[0,2,2,2,3,3]

-- Dividing these weights by two preserves observable exhaustion at every capacity.
example : Blocks #[2,2,8] 6 2 := by
  constructor <;> try decide
  intro i j hi hj
  have check : ∀ a b : Fin 3, a.val ≤ b.val →
      BitVec.toNat (#[2,2,8] : Table)[a.val] ≤ BitVec.toNat (#[2,2,8] : Table)[b.val] := by decide
  exact check ⟨i,hi⟩ ⟨j,hj⟩

-- Shrinking the threshold from four to zero invalidates that same finite promise.
#guard (12 : ℕ) / 3 == 4 && 2^64 % 12 != 2^64 % 4

-- When the proposal is public, x = 0 and output = 3 is a distinguishing event.
open Kuno.Speculative RelOL.Prob
private def draft4 (x : ℕ) := if x < 2 then 1 else 0
private def target4 (x : ℕ) := if x < 2 then 0 else 1
private theorem balanced4 :
    ∑ i ∈ Finset.range 4, draft4 i = ∑ i ∈ Finset.range 4, target4 i := by decide

example : ¬ Draws
    (fun t : Ticket draft4 target4 4 => (t.1, report balanced4 t))
    (fun d : Decision draft4 4 => (d.1, rankedReport balanced4 d)) := by
  intro proof
  let t : Ticket draft4 target4 4 := ⟨0, ⟨0, by decide⟩, ⟨1, by decide⟩⟩
  have reached : (0, 3) ∈ Weight.support
      (pushforward (fun x : Ticket draft4 target4 4 => (x.1, report balanced4 x))
        (flat (Ticket draft4 target4 4))) := by
    rw [pushforward, Weight.mem_support_bind_iff]
    refine ⟨t, ?_, ?_⟩
    · exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
    · have h : (t.1, report balanced4 t) = (0, 3) := by decide +revert
      simp [h]
  rw [proof.sound, pushforward, Weight.mem_support_bind_iff] at reached
  obtain ⟨d, _, out⟩ := reached
  have impossible : ∀ d : Decision draft4 4,
      (d.1, rankedReport balanced4 d) ≠ (0, 3) := by decide
  simp [Ne.symm (impossible d)] at out

end SamplerChecks

open Lean

-- Traverse types and proofs, including private helpers. Semantic clients may
-- use soundness. A direct derivation must be independent of that interpretation.
private def dependencies (env : Environment) (proof : Name) (direct : Bool) :
    CoreM NameSet := do
  let semantic := [``Generic.sem, ``Generic.loopSem, ``Generic.loopIter, ``Derives.sound]
  let mut todo := [proof]
  let mut seen : NameSet := {}
  while let name :: rest := todo do
    todo := rest
    if seen.contains name then continue
    seen := seen.insert name
    let some i := env.getModuleIdxFor? name | continue
    let m := env.header.moduleNames[i.toNat]!
    unless (`RelationalOutcomeLogic).isPrefixOf m || (`Kuno).isPrefixOf m do continue
    if m == `RelationalOutcomeLogic.Generic.Completeness || m == `Kuno.Logic.Completeness ||
        (direct && semantic.contains name) then
      throwError "{proof} depends on {name} via {m}"
    let some ci := env.find? name | continue
    todo := ci.getUsedConstantsAsSet.toList ++ todo
  return seen

run_cmd Elab.Command.liftCoreM do
  let env ← getEnv
  let some (.inductInfo core) := env.find? ``Derives | throwError "missing calculus"
  let primitives := [``Derives.adapt, ``Derives.symm, ``Derives.seq, ``Derives.splitFam,
    ``Derives.pair, ``Derives.skip, ``Derives.act, ``Derives.choice, ``Derives.branch,
    ``Derives.while_fam, ``Derives.fuel]
  unless core.ctors == primitives do throwError "unexpected primitive rules: {core.ctors}"
  -- Discover new command proofs from their conclusions, including private helpers.
  -- Completeness constructs exact semantic postconditions by design.
  let mut examples := 0
  let mut rules := 0
  for (n, ci) in env.constants.toList do
    unless ci matches .thmInfo _ do continue
    let result := ci.type.getForallBody
    unless result.isAppOf ``Derives || result.isAppOf ``Generic.Executes do continue
    let some i := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[i.toNat]!
    unless (`RelationalOutcomeLogic).isPrefixOf m do continue
    if m == `RelationalOutcomeLogic.Generic.Completeness then continue
    if (`RelationalOutcomeLogic.Examples).isPrefixOf m then
      examples := examples + 1
    else
      rules := rules + 1
    discard <| dependencies env n true

  -- Check a substantive rule behind each main result, including kernel and cost clients.
  let studies := [
    (``Prob.Speculative.decoder_cost_quad, ``Generic.quad_recursion_guarded),
    (``Prob.ParallelSampling.collector_contract, ``Prob.ParallelSampling.accounting_derivation),
    (``Prob.Search.search_derivation, ``Derives.while_ranked),
    (``Prob.OutcomeLoops.Rejection.costed_reporting_contract, ``Prob.CostQuad.seq),
    (``Prob.AsyncReconstruction.Retry.retry_quad, ``Prob.quad_reconstruct_while_probabilistic),
    (``Prob.ExpertCapacity.random_quota_derivation, ``Prob.bind_fiberLaw),
    (``Prob.RolloutFiltering.refill_contract, ``Prob.Retry.adaptive),
    (``Prob.NucleusSampling.sampler_contract, ``Prob.Retry.adaptive),
    (``Prob.DropoutReplay.seeded_derivation, ``Derives.rnd_map),
    (``Prob.ImportanceCorrection.corrected_training_iff, ``Prob.CostQuad.of_derivation)]
  for (proof, rule) in studies do
    unless (← dependencies env proof false).contains rule do
      throwError "{proof} no longer uses {rule}"
  -- The law interface must also work without constructing a pRelOL derivation.
  for proof in [``Kuno.Logic.reindex, ``Kuno.Logic.ticket_eq,
      ``Kuno.Lang.Contract.Equivalent.bind, ``Kuno.Lang.Contract.Equivalent.ofCoupling,
      ``Kuno.Lang.Contract.Equivalent.transcript, ``Kuno.Schedule.Rule.ofEquivalent,
      ``Kuno.Logic.Improves.ofCoupling, ``Kuno.Logic.Improves.trans,
      ``Kuno.Schedule.rankDivision, ``Kuno.Speculative.delay,
      ``Kuno.Lang.Programs.Weighted.compiled_of_law,
      ``Kuno.Lang.Programs.Weighted.fresh_equivalent_of_law] do
    if (← dependencies env proof false).contains ``Derives then
      throwError "{proof} requires a pRelOL derivation"
  -- Check that the actual sampler derivations use the local rules and never
  -- appeal to semantics, soundness or the relative completeness theorem.
  let samplers := [
    (``Kuno.Schedule.Pack.proof, [``Kuno.Logic.inputs_pair, ``Kuno.Logic.Align.fuse]),
    (``Kuno.Logic.ModMul.proof, [``Kuno.Logic.Align.retry, ``Prob.coupled_observe_iff]),
    (``Kuno.Subset.floydTickets, [``Kuno.Logic.fuseTickets]),
    (``Kuno.Subset.slotTickets, [``Kuno.Logic.fuseTickets]),
    (``Kuno.Shuffle.tickets, [``Kuno.Logic.fuseTickets]),
    (``Kuno.Speculative.rankedProof, [``Kuno.Logic.fuseTickets, ``Kuno.Speculative.trade]),
    (``Kuno.Lang.Programs.Weighted.Blocks.tickets, [``Kuno.Logic.Draws.divide, ``Kuno.Logic.compress]),
    (``Kuno.Logic.reuse_after_split, [``Kuno.redraw_eq_iff, ``Kuno.UniformState.step])]
  for (proof, required) in samplers do
    let used ← dependencies env proof true
    for rule in required do
      unless used.contains rule do throwError "{proof} no longer uses {rule}"
  for proof in [``Kuno.Subset.compiled, ``Kuno.Subset.Bits.compiled,
      ``Kuno.Subset.replacement, ``Kuno.Subset.Bits.client] do
    let used ← dependencies env proof false
    for rule in [``Kuno.Subset.floydTickets, ``Kuno.Subset.slotTickets,
        ``Kuno.Subset.complementTickets] do
      unless used.contains rule do throwError "{proof} lost {rule}"
  for proof in [``Kuno.Shuffle.compiled, ``Kuno.Shuffle.fresh] do
    unless (← dependencies env proof false).contains ``Kuno.Shuffle.tickets do
      throwError "{proof} lost its paired index derivation"
  for proof in [``Kuno.Alias.compiled, ``Kuno.Alias.alternatives, ``Kuno.Alias.cumulative_law,
      ``Kuno.Speculative.recovery_compiled,
      ``Kuno.Speculative.ranked_compiled, ``Kuno.Lang.Programs.Weighted.Blocks.compiled,
      ``Kuno.Lang.Programs.Weighted.Blocks.fresh] do
    unless (← dependencies env proof false).contains ``Kuno.Logic.fuseTickets do
      throwError "{proof} lost its probabilistic derivation"
  logInfo m!"derivation gate: {primitives.length} primitives, {rules} library proofs, \
    {examples} example proofs, {studies.length} case studies and {samplers.length} Kuno rewrites checked"
