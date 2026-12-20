import Kuno.Logic.Compression
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Change the range of a bounded draw

The successful tickets may be compressed or relabelled. Equal rejection
probabilities synchronize the two retry loops on every iid buffer including
exhaustion. Unlimited refill can also hide a change in rejection probability.
-/

namespace Kuno.Logic
open RelOL RelOL.Prob
open scoped ENNReal
noncomputable section

variable {X : Type} {n m d M : ℕ} {f g : ℕ → X}

/-- Drop a common multiplicity. Each block of d consecutive tickets must
produce the same public value. -/
theorem Draws.divide (hd : 0 < d) (same : ∀ i < m * d, f i = g (i / d)) :
    Draws (fun i : Fin (m * d) => f i) (fun j : Fin m => g j) := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact Draws.of_equiv finProdFinEquiv.symm (fun i => same i i.isLt)

/-- Observable answer including the cursor, also on an exhausted call. -/
def scanned (n : ℕ) (f : ℕ → X) (i : ℕ) (xs : List (Fin M)) : Option X × ℕ :=
  let r := scan n i xs
  (r.1.map f, r.2)

private theorem hit_factor (hn : 0 < n) (le : n ≤ M) :
    hits M n = Weight.mass (hits M n) • flat (Fin n) := by
  have eq : normalize (hits M n) = flat (Fin n) := by
    funext j
    rw [Kuno.normalized hn le, flat, Fintype.card_fin]
  rw [← eq, mass_smul_normalize (ne_top_of_le_ne_top ENNReal.one_ne_top (hitBounds hn le).2)]

private theorem trial_map (hn : 0 < n) (le : n ≤ M) (f : ℕ → X) :
    pushforward (fun x : Fin M => (trial M n x.val).map f) (uniform M) =
      (1 - Weight.mass (hits M n)) • Weight.pure none +
      Weight.mass (hits M n) • pushforward some
        (pushforward (fun j : Fin n => f j) (flat (Fin n))) := by
  rw [← pushforward_pushforward (fun x : Fin M => trial M n x.val) (Option.map f),
    ← first, first_split (hn.trans_le le) hn, pushforward_add, pushforward_smul,
    pushforward_pure, pushforward_pushforward, pushforward_pushforward]
  conv_lhs => arg 2; arg 2; rw [hit_factor hn le]
  rw [pushforward_smul]
  rfl

/-- A replacement of the accepted ticket lifts to arbitrary finite retry
loops if the remainders agree. No alignment of the actual words is needed. -/
theorem Draws.bounded (proof : Draws (fun i : Fin n => f i) (fun j : Fin m => g j))
    (hn : 0 < n) (hm : 0 < m) (ln : n ≤ M) (lm : m ≤ M)
    (same : M % n = M % m) (i k : ℕ) :
    pushforward (scanned n f i) (iid (uniform M) k) =
      pushforward (scanned m g i) (iid (uniform M) k) := by
  have pos := hn.trans_le ln
  have equal : Weight.mass (hits M n) = Weight.mass (hits M m) := by
    rw [mass_hits pos, mass_hits pos, same]
  have step := (coupled_observe_iff
    (fun x : Fin M => (trial M n x.val).map f)
    (fun y : Fin M => (trial M m y.val).map g)
    (ne_top_of_le_ne_top ENNReal.one_ne_top (uniform_prob pos).isSubprob)).mpr
      (by rw [trial_map hn ln, trial_map hm lm, equal, proof.sound])
  apply coupled_eq_iff.mp
  apply (coupled_iid step k).pushforward
  intro xs ys h
  induction h generalizing i with
  | nil => rfl
  | @cons x y xs ys pair tail ih =>
    cases a : trial M n x.val <;> cases b : trial M m y.val <;>
      simp only [a, b, Option.map, reduceCtorEq, Option.some.injEq] at pair
    · simpa only [scanned, scan, a, b] using ih (i + 1)
    · simp [scanned, scan, a, b, pair]

/-- Run the continuation only when the ticket is available. -/
def onHit (f : ℕ → X) : Option ℕ → Weight X
  | none => 0
  | some i => Weight.pure (f i)

private theorem prefix_law (hn : 0 < n) (le : n ≤ M) (f : ℕ → X) (i k : ℕ) (x : X) :
    Weight.bind (tapeLaw M n i k) (onHit f) x =
    (∑ j ∈ Finset.range k, (1 - Weight.mass (hits M n)) ^ j) *
      pushforward (fun j : Fin n => f j) (hits M n) x := by
  induction k generalizing i with
  | zero => simp [tapeLaw, iid, scan, onHit]
  | succ k ih =>
    rw [tape_step (hn.trans_le le) hn, Weight.add_bind, Weight.smul_bind, bind_pushforward,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, ih, Finset.sum_range_succ', pow_zero]
    simp_rw [pow_succ', ← Finset.mul_sum]
    rw [add_mul, one_mul, mul_assoc]
    rfl

/-- Discard requests only in the unlimited-refill limit. The limit has
the uniform ticket law even for non-dyadic bounds. -/
theorem bounded_limit (hn : 0 < n) (le : n ≤ M) (f : ℕ → X) (i : ℕ) :
    (⨆ k, Weight.bind (tapeLaw M n i k) (onHit f)) =
      pushforward (fun j : Fin n => f j) (flat (Fin n)) := by
  have sub := (hitBounds hn le).2
  have eq : flat (Fin n) = normalize (hits M n) := by
    funext j
    rw [Kuno.normalized hn le, flat, Fintype.card_fin]
  funext x
  rw [iSup_apply, eq, normalize, pushforward_smul, Pi.smul_apply, smul_eq_mul,
    ← ENNReal.sub_sub_cancel ENNReal.one_ne_top (show Weight.mass (hits M n) ≤ 1 from sub),
    ← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_right, ENNReal.tsum_eq_iSup_nat]
  apply iSup_congr
  intro k
  rw [prefix_law hn le, Finset.sum_mul]

end
end Kuno.Logic
