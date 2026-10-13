import RelationalOutcomeLogic.Prob.Logic.Convergence
import RelationalOutcomeLogic.Prob.Semantics.Commands
import RelationalOutcomeLogic.Prob.Semantics.LoopOutcomes

/-!
# Probabilistic loops with families of outcome assertions

`φ n` describes the outcomes still running after `n` body steps; `ψ n`
describes the outcomes that exit at that step. A local body judgment splits
each active pair into the next active pair and newly exited pair. The final
postcondition follows from `SumConverges`, applied to the countable sums of
exit weights. Exit pieces may overlap: their probabilities add.

The rule uses arbitrary relational assertions, rather than only state couplings
or reconstruction kernels. It does not infer termination from body losslessness,
nor assume that arbitrary assertions are closed under limits. The convergence
premise must establish the advertised postcondition, including any mass claim.
The two active sides take synchronized body steps; this is not an asynchronous
alignment rule.
-/

namespace RelOL.Prob

variable {α β : Type*}

noncomputable section

/-- Outcome-family iteration over kernels. The local body splits continuing and
newly terminated outcomes; countable additive convergence supplies the result. -/
theorem quadSem_while_fam
    (g : α → Prop) (h : β → Prop) (k : α → Weight α) (l : β → Weight β)
    {φ ψ : ℕ → RAssn α β} {Q : RAssn α β}
    (hφ : ∀ n μ ν, φ n μ ν →
      (∀ a ∈ Weight.support μ, g a) ∧ (∀ b ∈ Weight.support ν, h b))
    (hψ : ∀ n μ ν, ψ n μ ν →
      (∀ a ∈ Weight.support μ, ¬g a) ∧ (∀ b ∈ Weight.support ν, ¬h b))
    (hbody : ∀ n, quadSem (fun μ => Weight.bind μ k) (fun ν => Weight.bind ν l)
      (φ n) (oplus (φ (n + 1)) (ψ (n + 1))))
    (hconv : SumConverges ψ Q) :
    quadSem (fun μ => Weight.bind μ (loopSem g k))
      (fun ν => Weight.bind ν (loopSem h l)) (oplus (φ 0) (ψ 0)) Q := by
  classical
  rintro μ ν ⟨μ₀, e₀, ν₀, e₀', rfl, rfl, h0, he0⟩
  have hstep : ∀ n (p : {p : Weight α × Weight β // φ n p.1 p.2}),
      ∃ q : {q : Weight α × Weight β // φ (n + 1) q.1 q.2} ×
        (Weight α × Weight β),
        ψ (n + 1) q.2.1 q.2.2 ∧ Weight.bind p.1.1 k = q.1.1.1 + q.2.1 ∧
          Weight.bind p.1.2 l = q.1.1.2 + q.2.2 := by
    intro n ⟨⟨μn, νn⟩, hp⟩
    obtain ⟨μ₁, e, ν₁, e', hμ, hν, hφ', hψ'⟩ := hbody n μn νn hp
    exact ⟨(⟨(μ₁, ν₁), hφ'⟩, (e, e')), hψ', hμ, hν⟩
  choose nxt hnxt using hstep
  let chain : (n : ℕ) → {p : Weight α × Weight β // φ n p.1 p.2} :=
    fun n => Nat.rec ⟨(μ₀, ν₀), h0⟩ (fun j acc => (nxt j acc).1) n
  let e : ℕ → Weight α := fun n => Nat.casesOn n e₀ fun j => (nxt j (chain j)).2.1
  let e' : ℕ → Weight β := fun n => Nat.casesOn n e₀' fun j => (nxt j (chain j)).2.2
  have hψe : ∀ n, ψ n (e n) (e' n) := fun n => by
    cases n with
    | zero => exact he0
    | succ j => exact (hnxt j (chain j)).1
  have hL : Weight.bind (μ₀ + e₀) (loopSem g k) = fun a => ∑' n, e n a :=
    bind_loopSem_eq_tsum_exits g k (fun n => (chain n).1.1) e
      (fun n => (hφ n _ _ (chain n).2).1)
      (fun n => (hψ n _ _ (hψe n)).1) (fun n => (hnxt n (chain n)).2.1)
  have hR : Weight.bind (ν₀ + e₀') (loopSem h l) = fun b => ∑' n, e' n b :=
    bind_loopSem_eq_tsum_exits h l (fun n => (chain n).1.2) e'
      (fun n => (hφ n _ _ (chain n).2).2)
      (fun n => (hψ n _ _ (hψe n)).2) (fun n => (hnxt n (chain n)).2.2)
  change Q (Weight.bind (μ₀ + e₀) (loopSem g k))
    (Weight.bind (ν₀ + e₀') (loopSem h l))
  rw [hL, hR]
  exact hconv e e' hψe

/-- Command-language form of the outcome-family loop rule. -/
theorem quad_while_fam
    (g : α → Prop) (h : β → Prop) {c : Cmd α} {d : Cmd β}
    {φ ψ : ℕ → RAssn α β} {Q : RAssn α β}
    (hφ : ∀ n μ ν, φ n μ ν →
      (∀ a ∈ Weight.support μ, g a) ∧ (∀ b ∈ Weight.support ν, h b))
    (hψ : ∀ n μ ν, ψ n μ ν →
      (∀ a ∈ Weight.support μ, ¬g a) ∧ (∀ b ∈ Weight.support ν, ¬h b))
    (hbody : ∀ n, quad (φ n) c d (oplus (φ (n + 1)) (ψ (n + 1))))
    (hconv : SumConverges ψ Q) :
    quad (oplus (φ 0) (ψ 0)) (.while g c) (.while h d) Q :=
  quadSem_while_fam g h (sem c) (sem d) hφ hψ hbody hconv

end

end RelOL.Prob
