import RelationalOutcomeLogic.Prob.Logic.OutcomeLoop
import RelationalOutcomeLogic.Prob.Semantics.ExpectedCost

/-!
# Compositional outcome and expected-cost contracts

A `CostedKernel` records terminating outcomes and expected work separately.
Sequential composition charges the first computation on all its executions and
the second computation only where the first returns. Loops charge finite stopped
prefixes before taking their limit, so diverging work is retained.

`CostQuad` carries an arbitrary relational outcome assertion and two expected
potential budgets through one derivation. Its loop rule combines outcome-family
reasoning with local cost/potential inequalities. Normalization is unnecessary
for these algebraic rules; finite-cost termination additionally needs the
normalized-transition hypotheses in `Semantics.ExpectedTermination`.

Costs are supplied by the model. This interface does not certify an external
implementation's instrumentation or physical runtime.
-/

namespace RelOL.Prob

open scoped ENNReal

variable {α β γ δ ε ζ : Type*}

/-- An abstract computation with its terminating outcomes and expected work.
The cost includes work on executions that fail to return. -/
structure CostedKernel (α β : Type*) where
  run : α → Weight β
  cost : α → ℝ≥0∞

noncomputable section

namespace CostedKernel

/-- Returning unchanged incurs no modeled work. -/
def skip : CostedKernel α α := ⟨Weight.pure, fun _ => 0⟩

/-- Invoke the second computation only on outputs of the first. -/
def seq (F : CostedKernel α β) (G : CostedKernel β γ) : CostedKernel α γ :=
  ⟨fun a => Weight.bind (F.run a) G.run,
    fun a => F.cost a + Weight.expectation (F.run a) G.cost⟩

/-- Expected work plus a potential charged on terminating outputs. -/
def wp (F : CostedKernel α β) (post : β → ℝ≥0∞) (a : α) : ℝ≥0∞ :=
  F.cost a + Weight.expectation (F.run a) post

@[simp] theorem wp_skip (post : α → ℝ≥0∞) : skip.wp post = post := by
  funext a
  simp [wp, skip]

/-- Expected potentials compose without normalization or finiteness assumptions. -/
theorem wp_seq (F : CostedKernel α β) (G : CostedKernel β γ)
    (post : γ → ℝ≥0∞) : (F.seq G).wp post = F.wp (G.wp post) := by
  funext a
  change (F.cost a + Weight.expectation (F.run a) G.cost) +
    Weight.expectation (Weight.bind (F.run a) G.run) post =
    F.cost a + Weight.expectation (F.run a)
      (fun b => G.cost b + Weight.expectation (G.run b) post)
  rw [Weight.expectation_bind, Weight.expectation_add_cost, add_assoc]

theorem expectation_wp (F : CostedKernel α β) (μ : Weight α)
    (post : β → ℝ≥0∞) :
    Weight.expectation μ (F.wp post) = Weight.expectation μ F.cost +
      Weight.expectation (Weight.bind μ F.run) post := by
  rw [Weight.expectation_bind]
  exact Weight.expectation_add_cost μ _ _

/-- Repeated invocation, charging all finite running prefixes. -/
def loop (g : α → Prop) (body : CostedKernel α α) : CostedKernel α α :=
  ⟨loopSem g body.run, costSem g body.run body.cost (fun _ => 0)⟩

theorem loop_wp_eq_costSem (g : α → Prop) (body : CostedKernel α α)
    (post : α → ℝ≥0∞) :
    (body.loop g).wp post = costSem g body.run body.cost post := by
  funext a
  exact (costSem_eq_running_add_terminal g body.run body.cost post a).symm

end CostedKernel

/-- A relational outcome contract together with expected potential budgets on
both sides. Inputs may have arbitrary mass, so budgets scale with input weight. -/
structure CostQuad (P : RAssn α β) (F : CostedKernel α γ) (G : CostedKernel β δ)
    (Q : RAssn γ δ) (preL : α → ℝ≥0∞) (preR : β → ℝ≥0∞)
    (postL : γ → ℝ≥0∞) (postR : δ → ℝ≥0∞) : Prop where
  outcome : quadSem (fun μ => Weight.bind μ F.run) (fun ν => Weight.bind ν G.run) P Q
  left : ∀ μ ν, P μ ν → Weight.expectation μ (F.wp postL) ≤ Weight.expectation μ preL
  right : ∀ μ ν, P μ ν → Weight.expectation ν (G.wp postR) ≤ Weight.expectation ν preR

namespace CostQuad

/-- Attach pointwise local cost obligations to an outcome-rule application. -/
theorem of_pointwise {P : RAssn α β} {F : CostedKernel α γ} {G : CostedKernel β δ}
    {Q : RAssn γ δ} {preL : α → ℝ≥0∞} {preR : β → ℝ≥0∞}
    {postL : γ → ℝ≥0∞} {postR : δ → ℝ≥0∞}
    (hout : quadSem (fun μ => Weight.bind μ F.run) (fun ν => Weight.bind ν G.run) P Q)
    (hL : ∀ a, F.wp postL a ≤ preL a) (hR : ∀ b, G.wp postR b ≤ preR b) :
    CostQuad P F G Q preL preR postL postR :=
  ⟨hout, fun μ _ _ => Weight.expectation_mono_on_support μ (fun a _ => hL a),
    fun _ ν _ => Weight.expectation_mono_on_support ν (fun b _ => hR b)⟩

theorem skip (P : RAssn α β) (V : α → ℝ≥0∞) (W : β → ℝ≥0∞) :
    CostQuad P .skip .skip P V W V W := by
  apply of_pointwise
  · intro μ ν h
    simpa only [CostedKernel.skip, Weight.bind_pure] using h
  · intro a; exact le_of_eq (congrFun (CostedKernel.wp_skip V) a)
  · intro b; exact le_of_eq (congrFun (CostedKernel.wp_skip W) b)

/-- Thread an intermediate assertion and its remaining potential through two
proofs. Neither proof needs to inspect the other computation's implementation. -/
theorem seq {P : RAssn α β} {Q : RAssn γ δ} {R : RAssn ε ζ}
    {F : CostedKernel α γ} {G : CostedKernel β δ}
    {F' : CostedKernel γ ε} {G' : CostedKernel δ ζ}
    {preL : α → ℝ≥0∞} {preR : β → ℝ≥0∞}
    {midL : γ → ℝ≥0∞} {midR : δ → ℝ≥0∞}
    {postL : ε → ℝ≥0∞} {postR : ζ → ℝ≥0∞}
    (h₁ : CostQuad P F G Q preL preR midL midR)
    (h₂ : CostQuad Q F' G' R midL midR postL postR) :
    CostQuad P (F.seq F') (G.seq G') R preL preR postL postR := by
  constructor
  · intro μ ν h
    simpa only [CostedKernel.seq, Weight.bind_assoc] using
      h₂.outcome _ _ (h₁.outcome μ ν h)
  · intro μ ν h
    rw [CostedKernel.wp_seq, CostedKernel.expectation_wp]
    calc
      _ ≤ Weight.expectation μ F.cost + Weight.expectation (Weight.bind μ F.run) midL :=
        add_le_add le_rfl (h₂.left _ _ (h₁.outcome μ ν h))
      _ = Weight.expectation μ (F.wp midL) := (F.expectation_wp μ midL).symm
      _ ≤ Weight.expectation μ preL := h₁.left μ ν h
  · intro μ ν h
    rw [CostedKernel.wp_seq, CostedKernel.expectation_wp]
    calc
      _ ≤ Weight.expectation ν G.cost + Weight.expectation (Weight.bind ν G.run) midR :=
        add_le_add le_rfl (h₂.right _ _ (h₁.outcome μ ν h))
      _ = Weight.expectation ν (G.wp midR) := (G.expectation_wp ν midR).symm
      _ ≤ Weight.expectation ν preR := h₁.right μ ν h

/-- Outcome-family loop reasoning and expected potentials in a single rule.
The premises concern one body step, exits, and additive convergence of the exit
assertions; no completed-loop cost or outcome theorem is assumed. -/
theorem while_fam (g : α → Prop) (h : β → Prop)
    (F : CostedKernel α α) (G : CostedKernel β β)
    {φ ψ : ℕ → RAssn α β} {Q : RAssn α β}
    (V : α → ℝ≥0∞) (W : β → ℝ≥0∞)
    (postL : α → ℝ≥0∞) (postR : β → ℝ≥0∞)
    (hφ : ∀ n μ ν, φ n μ ν →
      (∀ a ∈ Weight.support μ, g a) ∧ (∀ b ∈ Weight.support ν, h b))
    (hψ : ∀ n μ ν, ψ n μ ν →
      (∀ a ∈ Weight.support μ, ¬g a) ∧ (∀ b ∈ Weight.support ν, ¬h b))
    (hbody : ∀ n, quadSem (fun μ => Weight.bind μ F.run) (fun ν => Weight.bind ν G.run)
      (φ n) (oplus (φ (n + 1)) (ψ (n + 1))))
    (hconv : SumConverges ψ Q)
    (hstepL : ∀ a, g a → F.wp V a ≤ V a)
    (hstepR : ∀ b, h b → G.wp W b ≤ W b)
    (hexitL : ∀ a, ¬g a → postL a ≤ V a)
    (hexitR : ∀ b, ¬h b → postR b ≤ W b) :
    CostQuad (oplus (φ 0) (ψ 0)) (F.loop g) (G.loop h) Q V W postL postR := by
  apply of_pointwise (quadSem_while_fam g h F.run G.run hφ hψ hbody hconv)
  · intro a
    rw [CostedKernel.loop_wp_eq_costSem]
    exact costSem_le_of_potential g F.run F.cost postL V hstepL hexitL a
  · intro b
    rw [CostedKernel.loop_wp_eq_costSem]
    exact costSem_le_of_potential h G.run G.cost postR W hstepR hexitR b

end CostQuad

end

end RelOL.Prob
