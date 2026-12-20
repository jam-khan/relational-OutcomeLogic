import Kuno.Batch
import Kuno.Recycle

/-!
# Rules for private randomness

These rules concern mathematical draws. Neither authorizes replacing a
finite-buffer entry without a proof of its requests, writes and cursor.
-/

namespace Kuno.Logic
open RelOL RelOL.Prob
open Generic (Derives)
open scoped ENNReal
noncomputable section

variable {H : Type}

/-- Both sides have the same joint history and reservoir law. -/
def reservoir (size : H → ℕ) : Prob.RAssn (H × ℕ) (H × ℕ) :=
  fun μ ν => μ = ν ∧ UniformState size ν

/-- Eliminate a redraw. The postcondition retains the invariant for the
next step, so an arbitrary subsequent proof can be sequenced with this one. -/
theorem reuse (size : H → ℕ) :
    Derives (reservoir size) (.act (redraw size)) .skip (reservoir size) := by
  apply Derives.act_left
  rintro _ ν ⟨rfl, h⟩
  exact ⟨redraw_eq_iff.mpr h, h⟩

/-- After an accepted value or rejection, choosing the bound from the full
history and keeping the rescaled residual justifies the next redraw elimination. -/
theorem reuse_after_split {size : H → ℕ} {μ : Weight (H × ℕ)}
    (inv : UniformState size μ) (bound : H → ℕ) (pos : ∀ h, 0 < bound h) :
    let out := pushforward (reveal size bound) μ
    let next := remaining size bound
    Derives (Generic.exactly out out) (.act (redraw next)) .skip (reservoir next) :=
  (reuse _).pre (Generic.exactly_entail_iff.mpr ⟨rfl, inv.step bound pos⟩)

/-- Strict expected savings survive any common continuation with finite
expected charge, even if its cost depends on the sampled value. -/
theorem cheaper_seq {α β : Type} (src dst : CostedKernel Unit α)
    (law : dst.run () = src.run ()) (less : dst.cost () < src.cost ())
    (next : CostedKernel α β) (fin : Weight.expectation (src.run ()) next.cost ≠ ∞) :
    (dst.seq next).run () = (src.seq next).run () ∧
    (dst.seq next).cost () < (src.seq next).cost () := by
  simp only [CostedKernel.seq, law, true_and]
  rw [add_comm (dst.cost ()), add_comm (src.cost ())]
  exact ENNReal.add_lt_add_left fin less

/-- Under unlimited independent refill, batching two bounded draws saves
words even when the caller uses both samples to choose its next action. -/
theorem batch {a b M : ℕ} {β : Type} (ha : 0 < a) (hb : 0 < b) (le : a * b ≤ M)
    (next : CostedKernel (Fin a × Fin b) β)
    (fin : Weight.expectation (separate M a b) next.cost ≠ ∞) :
    let src : CostedKernel Unit (Fin a × Fin b) :=
      ⟨fun _ => separate M a b, fun _ => words M a + words M b⟩
    let dst : CostedKernel Unit (Fin a × Fin b) :=
      ⟨fun _ => batched M a b, fun _ => words M (a * b)⟩
    (dst.seq next).run () = (src.seq next).run () ∧
    (dst.seq next).cost () < (src.seq next).cost () := by
  obtain ⟨law, less⟩ := batch_contract ha hb le
  exact cheaper_seq _ _ law less next fin

end
end Kuno.Logic
