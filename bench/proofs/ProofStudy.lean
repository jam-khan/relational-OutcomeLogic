import ProofStudy.Direct
import ProofStudy.Relational
import ProofStudy.Equational
import ProofStudy.Reservoir
import Kuno.Sampling.Logic.Refinement

/-! All three implementations export the same decoded contracts and the
same theorem for public proposals. Run the independent audit and kernel
replay with `python3 bench/proofs/run.py --check`. -/

namespace Kuno.Study
open RelOL RelOL.Prob Logic

-- Fix the rejected judgment too. Merely refuting an arbitrary relation is vacuous.
example : Counter.Invalid (fun f g => pushforward f (flat _) = pushforward g (flat _)) :=
  Direct.rejects
example : Counter.Invalid (fun f g => Draws f g) := Relational.rejects
example : Counter.Invalid (fun f g => Equational.Rewrite f g) := Equational.rejects

-- Check compatibility after the measured proofs. The private ticket has a
-- probability law only while the reservoir size is positive.
namespace Reservoir
open Sampling (Boundary Refines)

private noncomputable def boundary : Boundary {h : View // 0 < h.size} View State :=
  .reconstructOn (fun h => 0 < h.size) seed (by
    intro h pos
    rw [seed, redraw, Weight.IsProbability, mass_pushforward]
    exact uniform_prob pos)

-- No request cap or almost-sure termination assumption is needed.
example (p : Policy) : Refines boundary (loopSem p.live (sem (slow p)))
    (loopSem (fun s => p.live s.1) (sem (fast p))) boundary
    (fun h t => loopSem p.live (sem (slow p)) h.val t.val) := by
  refine Refines.reconstructOn ?_ ?_ (fun h _ => Relational.correct p h)
  · intro h _
    apply loopSem_isSubprob
    intro t
    simp only [slow, sem_seq, sem_act, Weight.pure_bind, pick, seed, redraw,
      Weight.IsSubprob, mass_pushforward]
    by_cases hz : (expand p t).size = 0
    · rw [hz, Weight.mass_eq_tsum, tsum_fintype]
      simp
    · exact (uniform_prob (Nat.pos_of_ne_zero hz)).isSubprob
  · intro h pos t ht
    exact (loopSem_support_invariant p.live (sem (slow p)) (fun v => 0 < v.size)
      (fun a _ _ b hb => (progress p a b hb).1) h pos t ht).1

end Reservoir

end Kuno.Study
