import Kuno.Sampling.Compilation
import Kuno.Sampling.Digits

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

/-- The 64-bit implementation of the dependent pair uses a factor of five.
Each compiled plan realizes the optimized tape behavior, and completed
outputs satisfy the two-draw reference law. -/
theorem fused_compiled :
    let source := pair64
    let target := five.target
    let t := extend (extra := some "Empty") (initial (w := 64) (g := dependent.shape))
    let d := target.lower (some "Empty")
    ∃ out : Tape 64 → Result 64,
      (∀ xs, ∃ r, Exec d.body { store := t, tape := xs } r ∧ r.result = out xs) ∧
      (∀ xs, Compiler.Implements d { store := t, tape := xs } (out xs)) ∧
      pushforward Result.closed (completedLaw out) =
        pushforward Result.closed (source.law initial) := by
  intro source target t d
  have same := five.correct
  have proof := same.compiled (target.lower_ok (some "Empty")) (by repeat' constructor)
    t rfl trivial (by unfold Compiler.TagsFit; decide)
  rw [show trim t = initial from trim_extend _] at proof
  exact proof

/-- Six is a multiple of all possible second bounds. The optimized
64-bit entry therefore only pays for the scan below 18. -/
theorem six_compiled :
    let source := pair64
    let target := six.target
    let t := extend (extra := some "Empty") (initial (w := 64) (g := dependent.shape))
    let d := target.lower (some "Empty")
    ∃ out : Tape 64 → Result 64,
      (∀ xs, Compiler.Implements d { store := t, tape := xs } (out xs)) ∧
      pushforward Result.closed (completedLaw out) =
        pushforward Result.closed (source.law initial) ∧
      exitWords (completedLaw out) = drawWords 64 18 := by
  intro source target t d
  have same := six.correct
  have proof := same.compiled_words (target.lower_ok (some "Empty")) (by repeat' constructor)
    t rfl trivial (by unfold Compiler.TagsFit; decide)
  have cost : target.words initial = drawWords 64 18 := by
    rw [show target = fusedWith (w := 64) 3 6 (by decide) (by decide) (by decide) from rfl,
      fusedWith_words]
    have no (i : Fin 3) : 6 % (i.val + 1) = 0 := by fin_cases i <;> decide
    simp only [no, Nat.cast_zero, ENNReal.zero_div, zero_mul, Weight.expectation_const_zero,
      add_zero]
  rw [show trim t = initial from trim_extend _, cost] at proof
  exact proof

/-! ## End-to-end recipes -/

/-- Fuse dependent draws, peel the first retry loop in the lowered code,
and allocate registers with the ordinary full-frame calling convention. -/
def pairKernel := pair64.compile {
  sampling := fusePair dependent.slots.x 5
  fallback := some "Empty"
  machine := [.find "retry" "loop" 0, .edit "retry" .peel,
    .registers 3, .allocate, .analyze .sample] }

/-- The selected full-frame procedure implements the optimized tape reply
and the original two-draw law on independent refill. -/
theorem pairKernel_correct (s : Store 64 (frame dependent.shape (some "Empty")))
    (live : s.control = .running) : ∃ out, pairKernel.Correct s out :=
  pairKernel.correct s live

/-- Batch the adaptive loop twice, keep the buffer pointer in a register
and reuse dead private cells under the scratch calling convention. -/
def bitKernel := bitRun.compile {
  sampling := [.find "loop" .loop, .batch "loop", .batch "loop"]
  fallback := some "Empty"
  machine := [.find "outer" "loop" 0, .registers 4, .allocate, .allocateAt "outer",
    .analyze .sample, .buffer 0, .color true, .trim]
  scratch := true }

/-- Every finite tape, including exhaustion after a partial write, has a
decoded reply. Its completed law agrees with the unbatched sampler and
its expected word consumption pays for at most three unused bits. -/
theorem bitKernel_correct (s : Store 64 (frame bitRun.shape (some "Empty")))
    (live : s.control = .running) :
    ∃ out, bitKernel.Correct s out ∧
      4 * exitWords (completedLaw out) ≤ bitRun.words (trim s) + 3 :=
  bitKernel.correctWithCost s live fourBits.target (bitRun_budget _).1
    (fun n => 4 * n ≤ bitRun.words (trim s) + 3) (fourBits_words _)

end Examples
end Kuno.Sampling
