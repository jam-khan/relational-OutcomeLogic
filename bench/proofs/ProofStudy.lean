import ProofStudy.Direct
import ProofStudy.Relational
import ProofStudy.Equational
import ProofStudy.Reservoir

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

end Kuno.Study
