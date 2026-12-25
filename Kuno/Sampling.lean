import Kuno.Scheduling.Recipe
import Kuno.Sampling.Notation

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

/-- Compile a loop-free optimized sampler against its reference. The same
output function describes the optimized tape execution and every valid
Kraken call. The reference law is recovered after independent refill. -/
theorem Contract.Equivalent.compiled {g : Shape} {p q : Program 64 g} {extra : Option String}
    {d : Entry 64 (frame g extra)} {ok : Store 64 g → Prop}
    (same : (Contract.closed ok).Equivalent p q) (code : q.lower? extra = some d)
    (finite : q.body.LoopFree) (t : Store 64 (frame g extra)) (live : t.control = .running)
    (allowed : ok (trim t)) (fit : Compiler.TagsFit (frame g extra)) :
    ∃ out : Tape 64 → Result 64,
      (∀ xs, ∃ r, Exec d.body { store := t, tape := xs } r ∧ r.result = out xs) ∧
      (∀ xs, Compiler.Implements d { store := t, tape := xs } (out xs)) ∧
      pushforward Result.closed (completedLaw out) =
        pushforward Result.closed (p.law (trim t)) := by
  choose run exec using fun xs => Program.lower_total code finite { store := t, tape := xs }
  let out := fun xs => (run xs).result
  have spec : ∀ xs, ∃ r, Exec d.body { store := t, tape := xs } r ∧ r.result = out xs :=
    fun xs => ⟨_, exec xs, rfl⟩
  obtain ⟨machine, _, law, _⟩ := Program.compiled code t live fit out spec
  exact ⟨out, spec, machine, law.trans (same _ allowed).symm⟩

/-- A loop-free optimized program has a total finite-tape implementation.
Its fresh call terminates, so we can recover the exact expected word cost
of the completed Kraken replies, including all rejected words. -/
theorem Contract.Equivalent.compiled_words {g : Shape} {p q : Program 64 g} {extra : Option String}
    {d : Entry 64 (frame g extra)} {ok : Store 64 g → Prop}
    (same : (Contract.closed ok).Equivalent p q) (code : q.lower? extra = some d)
    (finite : q.body.LoopFree) (t : Store 64 (frame g extra)) (live : t.control = .running)
    (allowed : ok (trim t)) (fit : Compiler.TagsFit (frame g extra)) :
    ∃ out : Tape 64 → Result 64,
      (∀ xs, Compiler.Implements d { store := t, tape := xs } (out xs)) ∧
      pushforward Result.closed (completedLaw out) =
        pushforward Result.closed (p.law (trim t)) ∧
      exitWords (completedLaw out) = q.words (trim t) := by
  obtain ⟨out, spec, machine, law⟩ := same.compiled code finite t live allowed fit
  refine ⟨out, machine, law, ?_⟩
  rw [← freshLaw_of_exec d.body t (by rw [live]; rfl) out spec]
  exact Program.lower_words code t (q.probability finite _)

end Kuno.Sampling
