import Kuno.Sampling.Examples
import Kuno.Schedule

/-!
# From a sampling law to a Kraken contract

The compiler uses each actual finite tape. The probability calculation
takes the limit of completed calls on independent tapes. Checkpoints
are visible to the finite caller and drop out only in that limit.
-/

namespace Kuno.Sampling
open Lang RelOL RelOL.Prob
open Lowering

/-- A lowered sampler with a result on every finite tape has one output
function for all compiler plans. Its completed law agrees with the sampling
program on control and memory. The counter agrees under `Cmd.OneWord`. -/
theorem Program.compiled {g : Shape} {p : Program 64 g} {extra : Option String}
    {d : Entry 64 (frame g extra)} (code : p.lower? extra = some d)
    (t : Store 64 (frame g extra)) (live : t.control = .running)
    (fit : Compiler.TagsFit (frame g extra))
    (out : Tape 64 → Result 64)
    (spec : ∀ xs, ∃ r, Exec d.body { store := t, tape := xs } r ∧ r.result = out xs) :
    (∀ xs, Compiler.Implements d { store := t, tape := xs } (out xs)) ∧
    (∀ k, finiteLaw d.body t k = pushforward out (iid (Kuno.uniform (2 ^ 64)) k)) ∧
    pushforward Result.closed (completedLaw out) = pushforward Result.closed (p.law (trim t)) ∧
    (p.body.OneWord → completedLaw out = p.law (trim t)) := by
  obtain ⟨laws, machine⟩ := Compiler.finite_correct d fit t out spec
  have limit := freshLaw_of_exec d.body t (by rw [live]; rfl) out spec
  refine ⟨machine, laws, ?_⟩
  rw [← limit]
  exact ⟨lower_closed code t, fun one => lower_counting code one t⟩

namespace Examples

/-- The compiled pair sampler implements the exact finite replies, including
the saved first value on a second-draw checkpoint. With independent refill
its returned pair is uniform over the product, even if `a * b` exceeds 64 bits. -/
theorem draws_compiled (a b : Word 64) (ha : 0 < a.toNat) (hb : 0 < b.toNat) :
    let t := extend (extra := none) (arguments a b)
    (∀ xs, Compiler.Implements draws.lower { store := t, tape := xs } (pairReply a b xs)) ∧
    pushforward Result.closed (completedLaw (pairReply a b)) =
      pushforward (fun ij => (pair ij).closed) (Logic.flat (Fin a.toNat × Fin b.toNat)) := by
  intro t
  have fit : Compiler.TagsFit (frame draws.shape none) := by unfold Compiler.TagsFit; decide
  obtain ⟨machine, _, law, _⟩ :=
    Program.compiled draws.lower_ok t rfl fit (pairReply a b) (draws_exec a b ha hb)
  refine ⟨machine, law.trans ?_⟩
  rw [show trim t = arguments a b from trim_extend _, draws_law a b ha hb,
    pushforward_pushforward]

end Examples
end Kuno.Sampling
