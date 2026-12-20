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
theorem bounded_of_law
    (law : pushforward (fun i : Fin n => f i) (flat _) =
      pushforward (fun j : Fin m => g j) (flat _))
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
      (by rw [trial_map hn ln, trial_map hm lm, equal, law])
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

/-- The accepted-ticket law can also come from a command derivation. -/
theorem Draws.bounded (proof : Draws (fun i : Fin n => f i) (fun j : Fin m => g j))
    (hn : 0 < n) (hm : 0 < m) (ln : n ≤ M) (lm : m ≤ M)
    (same : M % n = M % m) (i k : ℕ) :
    pushforward (scanned n f i) (iid (uniform M) k) =
      pushforward (scanned m g i) (iid (uniform M) k) :=
  bounded_of_law proof.sound hn hm ln lm same i k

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

private theorem cancel_retry {p x y : ℝ≥0∞} (pos : 0 < p) (le : p ≤ 1) (fin : x ≠ ∞)
    (eq : x = (1 - p) * x + p * y) : x = y := by
  have fp := ne_top_of_le_ne_top ENNReal.one_ne_top le
  apply (ENNReal.mul_right_inj pos.ne' fp).mp
  apply (ENNReal.add_right_inj (ENNReal.mul_ne_top
    (ne_top_of_le_ne_top ENNReal.one_ne_top (tsub_le_self : 1 - p ≤ 1)) fin)).mp
  rw [← add_mul, tsub_add_cancel_of_le le, one_mul]
  exact eq

/-- Unfolding one word with a self-loop on rejection suffices for an
exact bounded draw through any continuation. -/
theorem retry_bind {b : ℕ} (pos : 0 < b) (le : b ≤ M) (k : Option ℕ → Weight X)
    (finite : ∀ a, k none a ≠ ∞)
    (eq : k none = Weight.bind (first M b) k) :
    k none = Weight.bind (flat (Fin b)) (fun j => k (some j)) := by
  have factor := hit_factor (M := M) pos le
  rw [first_split (pos.trans_le le) pos, Weight.add_bind, Weight.smul_bind, Weight.pure_bind,
    bind_pushforward] at eq
  conv at eq => rhs; arg 2; arg 1; rw [factor]
  rw [Weight.smul_bind] at eq
  funext a
  exact cancel_retry (hitBounds pos le).1 (hitBounds pos le).2 (finite a) (congrFun eq a)

/-- Eliminate a retrying draw inside a sampler. Each extra tape word
unfolds a step. Rejection restarts at the same state and acceptance
passes a uniform bounded ticket to the rest of the computation. -/
theorem retry_limit {S : Type} {b : ℕ} (pos : 0 < b) (le : b ≤ M)
    (seg : S → ℕ → Weight X) (mono : ∀ s, Monotone (seg s))
    (go : Option ℕ → S) (sub : ∀ k, Weight.IsSubprob (seg (go none) k))
    (unroll : ∀ k, seg (go none) (k + 1) =
      Weight.bind (first M b) (fun x => seg (go x) k)) :
    (⨆ k, seg (go none) k) =
      Weight.bind (flat (Fin b)) (fun j => ⨆ k, seg (go (some j)) k) := by
  let limit := fun x => ⨆ k, seg (go x) k
  apply retry_bind pos le limit
  · intro a
    have mass : Weight.IsSubprob (limit none) := Weight.IsSubprob.iSup (mono _) sub
    apply ne_top_of_le_ne_top ENNReal.one_ne_top
    apply le_trans _ (show Weight.mass (limit none) ≤ 1 from mass)
    rw [Weight.mass_eq_tsum]
    exact le_tsum (limit none) a
  · let f := fun k x => seg (go x) k
    have eq : limit = ⨆ k, f k := by funext x; rw [iSup_apply]
    conv => rhs; rw [eq, Weight.bind_iSup_right _ f (fun _ _ h x => mono _ h)]
    simp only [f, ← unroll]
    exact le_antisymm (iSup_le fun k =>
      le_iSup_of_le k (mono _ (Nat.le_succ k))) (iSup_le fun k => le_iSup _ (k+1))

end
end Kuno.Logic
