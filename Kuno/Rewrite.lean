import Kuno.Lang.Distributions
import Kuno.Samplers.Rejection
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Rewriting observable laws -/

/-!
## Contract equivalence and word savings

The public judgment is `Kuno.Lang.Contract.Equivalent`. Composition keeps the
input policy and observation fixed. A stochastic continuation can inspect only
the public reply. For different ticket or state types compare the projected
weights directly. `Kuno.Logic.Improves` adds a bound on expected word use.
-/

namespace Kuno.Lang.Contract.Equivalent
open RelOL RelOL.Prob
variable {w : ℕ} {g : Shape} {β γ : Type} {I : Contract w g β} {a b c : Stmt w g}

protected theorem refl (I : Contract w g β) (a : Stmt w g) : I.Equivalent a a :=
  fun _ _ _ => rfl

protected theorem symm (ab : I.Equivalent a b) : I.Equivalent b a :=
  fun s u ok => (ab s u ok).symm

protected theorem trans (ab : I.Equivalent a b) (bc : I.Equivalent b c) : I.Equivalent a c :=
  fun s u ok => (ab s u ok).trans (bc s u ok)

/-- A joint law matching the visible replies suffices. -/
theorem ofCoupling (same : ∀ s u, I.allowed s u →
    Coupled (fun x y => I.observe x = I.observe y) (u.law a s) (u.law b s)) :
    I.Equivalent a b := fun s u ok =>
  coupled_eq_iff.mp ((same s u ok).pushforward I.observe I.observe fun _ _ e => e)

/-- Run the same randomized client on the visible result of either call. -/
theorem bind (ab : I.Equivalent a b) (s : Store w g) (u : Supply w) (ok : I.allowed s u)
    (next : β → Weight γ) :
    Weight.bind (u.law a s) (fun r => next (I.observe r)) =
      Weight.bind (u.law b s) (fun r => next (I.observe r)) := by
  rw [← bind_pushforward I.observe _ next, ← bind_pushforward I.observe _ next, ab s u ok]

/-- Every bounded adaptive caller with independent supplies sees the same history. -/
theorem transcript (ab : I.Equivalent a b) (client : I.Client) (n : ℕ) :
    I.transcript a client n [] = I.transcript b client n [] :=
  (I.equivalent_iff_transcript _ _).mp ab client n

end Kuno.Lang.Contract.Equivalent

namespace Kuno.Logic
open RelOL RelOL.Prob
open scoped ENNReal
noncomputable section

open Lang
variable {w : ℕ} {g : Shape} {β : Type} {I : Contract w g β}
  {a b c : Stmt w g} {s : Store w g} {u : Supply w}

/-- A lower bound on words saved per call. Finite, normalized source costs
exclude claims based on missing mass or infinite expected consumption. -/
structure Improves (I : Contract w g β) (a b : Stmt w g) (saving : ℝ≥0∞) : Prop where
  same : I.Equivalent a b
  total : ∀ s u, I.allowed s u → Weight.IsProbability (u.law a s)
  finite : ∀ s u, I.allowed s u → exitWords (u.law a s) ≠ ∞
  bound : ∀ s u, I.allowed s u → exitWords (u.law b s) + saving ≤ exitWords (u.law a s)

/-- A pathwise cursor bound in a coupling suffices for expected savings.
The paired runs need not receive identical random words. -/
theorem Improves.ofCoupling {saving : ℝ≥0∞}
    (proof : ∀ s u, I.allowed s u → Coupled (fun x y =>
      I.observe x = I.observe y ∧ (y.cursor : ℝ≥0∞) + saving ≤ x.cursor) (u.law a s) (u.law b s))
    (total : ∀ s u, I.allowed s u → Weight.IsProbability (u.law a s))
    (finite : ∀ s u, I.allowed s u → exitWords (u.law a s) ≠ ∞) :
    Improves I a b saving := by
  refine ⟨Contract.Equivalent.ofCoupling (fun s u ok => (proof s u ok).mono fun _ _ h => h.1),
    total, finite, ?_⟩
  intro s u ok
  have pair := proof s u ok
  have one : Weight.mass (u.law b s) = 1 := pair.mass_eq.symm.trans (total s u ok)
  have cost := pair.swap.expectation_le (fun y => (y.cursor : ℝ≥0∞) + saving)
    (fun x => x.cursor) (fun _ _ h => h.2)
  rw [Weight.expectation_add_cost, Weight.expectation_const, one, one_mul] at cost
  exact cost

variable {m n : ℝ≥0∞}

/-- The target inherits normalization and finite expected cost. -/
theorem Improves.target (h : Improves I a b m) (ok : I.allowed s u) :
    Weight.IsProbability (u.law b s) ∧ exitWords (u.law b s) ≠ ∞ := by
  have mass := congrArg Weight.mass (h.same s u ok)
  rw [mass_pushforward, mass_pushforward] at mass
  exact ⟨mass.symm.trans (h.total s u ok),
    ne_top_of_le_ne_top (h.finite s u ok) (le_self_add.trans (h.bound s u ok))⟩

/-- Consecutive optimizations under the same interface add their savings. -/
theorem Improves.trans (first : Improves I a b m) (second : Improves I b c n) :
    Improves I a c (m + n) := by
  refine ⟨first.same.trans second.same, first.total, first.finite, ?_⟩
  intro s u ok
  rw [add_comm m n, ← add_assoc]
  exact (add_le_add (second.bound s u ok) le_rfl).trans (first.bound s u ok)

end
/-! ## Uniform tickets -/

noncomputable section

/-- Uniform weight on a finite ticket space, including dependent pairs. -/
def flat (A : Type) [Fintype A] : Weight A := fun _ => (Fintype.card A : ℝ≥0∞)⁻¹

variable {A B C X : Type} [Fintype A] [Fintype B]

/-- Expose independent uniform coordinates under a continuation. -/
theorem flat_product (f : A × B → Weight X) :
    Weight.bind (flat (A × B)) f =
    Weight.bind (flat A) (fun a => Weight.bind (flat B) (fun b => f (a,b))) := by
  funext x
  simp only [Weight.bind_apply, tsum_fintype, Fintype.sum_prod_type, flat, Fintype.card_prod,
    Nat.cast_mul, ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _))
      (Or.inl (ENNReal.natCast_ne_top _)), Finset.mul_sum, mul_assoc]

theorem flat_prob [Nonempty A] : Weight.IsProbability (flat A) := by
  simp only [Weight.IsProbability, Weight.mass_eq_tsum, tsum_fintype, flat,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero) (by simp)

theorem flat_fst [Fintype C] [Nonempty C] :
    pushforward (Prod.fst : B × C → B) (flat (B × C)) = flat B := by
  classical
  funext b
  rw [pushforward, Weight.bind_apply, tsum_fintype, Fintype.sum_prod_type]
  simp [flat, Weight.pure_apply, Fintype.card_prod, ENNReal.mul_inv, mul_left_comm,
    ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card C : ℝ≥0∞) ≠ 0)
      (by simp)]

/-- A proof-only coordinate can be projected away after matching the two
uniform inputs. A zero-sized coordinate could erase all probability mass. -/
theorem compress [Finite C] [Nonempty C] (e : A ≃ B × C) {R : A → B → Prop}
    (step : ∀ a, R a (e a).1) : Coupled R (flat A) (flat B) := by
  let := Fintype.ofFinite C
  have pair : Coupled (fun a z => R a z.1) (flat A) (flat (B × C)) :=
    coupled_bijection e (fun _ => by simp only [flat, Fintype.card_congr e]) (fun a _ => step a)
  have h := pair.pushforward id Prod.fst (S := R) (fun _ _ h => h)
  rw [flat_fst] at h
  simpa only [pushforward, id_eq, Weight.bind_pure] using h

/-- Change coordinates before a possibly randomized continuation. -/
theorem reindex (e : A ≃ B) (k : B → Weight X) :
    Weight.bind (flat A) (fun a => k (e a)) = Weight.bind (flat B) k := by
  have eq : pushforward e (flat A) = flat B :=
    pushforward_equiv e (fun _ => by simp only [flat, Fintype.card_congr e])
  rw [← bind_pushforward e _ k, eq]

/-- Remove an independent, nonempty coordinate when the reply is preserved. -/
theorem ticket_eq [Finite C] [Nonempty C] {f : A → X} {g : B → X}
    (e : A ≃ B × C) (same : ∀ a, f a = g (e a).1) :
    pushforward f (flat A) = pushforward g (flat B) :=
  coupled_eq_iff.mp ((compress e (R := fun a b => f a = g b) same).pushforward f g
    fun _ _ h => h)

end
/-!
## Bounded rejection

The successful tickets may be compressed or relabelled. Equal rejection
probabilities synchronize the two retry loops on every iid buffer including
exhaustion. Unlimited refill can also hide a change in rejection probability.
-/

noncomputable section

variable {X : Type} {n m M : ℕ} {f g : ℕ → X}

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
/-!
## Expected cursor under refill

The k-word approximation charges completed scans only. Summing over the
possible positions of the first accepted word recovers the full cost.
-/

noncomputable section

variable {n M : ℕ}

/-- The next word is charged on completion even after an arbitrary
number of rejected words. Requests carry no mass in the refill limit. -/
def completedCursor (r : Answer) : ℝ≥0∞ := if r.1.isSome then r.2 else 0

private theorem prefix_cost (hn : 0 < n) (le : n ≤ M) (i k : ℕ) :
    Weight.expectation (iid (uniform M) k) (fun xs => completedCursor (scan n i xs)) =
      ∑ j ∈ Finset.range k, (1 - Weight.mass (hits M n)) ^ j *
        (Weight.mass (hits M n) * ↑(i + j + 1)) := by
  induction k generalizing i with
  | zero => simp [iid, completedCursor, scan]
  | succ k ih =>
    let next : Option ℕ → ℝ≥0∞
      | none => Weight.expectation (iid (uniform M) k)
          (fun xs => completedCursor (scan n (i + 1) xs))
      | some _ => ↑(i + 1)
    have step : Weight.expectation (iid (uniform M) (k + 1))
        (fun xs => completedCursor (scan n i xs)) = Weight.expectation (first M n) next := by
      rw [iid, Weight.expectation_bind, first, Weight.expectation_pushforward]
      apply congrArg (Weight.expectation _)
      funext x
      rw [Weight.expectation_pushforward]
      cases h : trial M n x.val with
      | none => simp only [scan, h]; rfl
      | some y =>
        simp only [scan, h, completedCursor, Option.isSome_some, ite_true, Weight.expectation_const,
          show Weight.mass (iid (uniform M) k) = 1 from iid_probability (uniform_prob
            (hn.trans_le le)) k, one_mul]
        rfl
    rw [step, first_split (hn.trans_le le) hn, Weight.expectation_add, Weight.expectation_smul,
      Weight.expectation_pure, Weight.expectation_pushforward]
    change _ * Weight.expectation _ (fun xs => completedCursor (scan n (i + 1) xs)) +
      Weight.expectation (hits M n) (fun _ => ↑(i + 1)) = _
    rw [ih, Weight.expectation_const, Finset.sum_range_succ', pow_zero, one_mul,
      Nat.add_zero, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_succ', mul_assoc, Nat.add_right_comm i 1 j, Nat.add_assoc i j 1]

/-- A success after j rejections incurs j+1 word charges. Index each
charge by the number of preceding and following failed trials. -/
private theorem geometric_cost (a : ℝ≥0∞) (pos : 0 < a) (sub : a ≤ 1) :
    (∑' j : ℕ, (1 - a) ^ j * (a * ↑(j + 1))) = a⁻¹ := by
  let e : (Σ j : ℕ, Fin (j+1)) ≃ ℕ × ℕ := {
    toFun z := (z.2.val, z.1 - z.2.val)
    invFun z := ⟨z.1 + z.2, ⟨z.1, by omega⟩⟩
    left_inv := by
      rintro ⟨j, ⟨i, h⟩⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show i ≤ j by omega)
      apply Sigma.ext
      · simp
      · have eq {m n : ℕ} (x : Fin m) (y : Fin n) (h : m = n) (val : x.val = y.val) :
            HEq x y := by subst n; exact heq_of_eq (Fin.ext val)
        exact eq _ _ (by simp) rfl
    right_inv := by rintro ⟨i,j⟩; simp }
  let r := 1 - a
  have series : (∑' z : ℕ × ℕ, r ^ z.1 * (r ^ z.2 * a)) = a⁻¹ := by
    have geom : ∑' i : ℕ, r ^ i = a⁻¹ := by
      rw [ENNReal.tsum_geometric, ENNReal.sub_sub_cancel ENNReal.one_ne_top sub]
    rw [tsum_prod (f := fun i j : ℕ => r ^ i * (r ^ j * a))]
    simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, geom,
      ENNReal.inv_mul_cancel pos.ne' (ne_top_of_le_ne_top ENNReal.one_ne_top sub), mul_one]
  rw [← series, ← e.tsum_eq]
  change _ = ∑' z : Σ j : ℕ, Fin (j+1), r ^ z.2.val * (r ^ (z.1 - z.2.val) * a)
  rw [tsum_sigma (fun j (i : Fin (j+1)) => r ^ i.val * (r ^ (j - i.val) * a))]
  apply tsum_congr
  intro j
  have term (i : Fin (j+1)) : r ^ i.val * (r ^ (j - i.val) * a) = r ^ j * a := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (show i.val ≤ j by omega)]
  simp only [term, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, r]
  ac_rfl

/-- Every successful scan pays the incoming cursor once. Rejections
increase only the incremental cost, independently of the starting position. -/
theorem cursor_limit_from (hn : 0 < n) (le : n ≤ M) (i : ℕ) :
    (⨆ k, Weight.expectation (iid (uniform M) k)
      (fun xs => completedCursor (scan n i xs))) =
      i + (M : ℝ≥0∞) / ↑(M - M % n) := by
  have ⟨pos, sub⟩ := hitBounds hn le
  let a := Weight.mass (hits M n)
  have one : (∑' j : ℕ, (1 - a) ^ j * (a * i)) = i := by
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric,
      ENNReal.sub_sub_cancel ENNReal.one_ne_top sub,
      ENNReal.inv_mul_cancel_left pos.ne' (ne_top_of_le_ne_top ENNReal.one_ne_top sub)]
  simp only [prefix_cost hn le, Nat.add_assoc i, Nat.cast_add i, mul_add]
  rw [← ENNReal.tsum_eq_iSup_nat, tsum_add, one, geometric_cost _ pos sub,
    mass_hits (hn.trans_le le)]
  exact congrArg (fun x => (i : ℝ≥0∞) + x)
    (ENNReal.inv_div (Or.inl (by simp)) (Or.inl (by exact_mod_cast (hn.trans_le le).ne')))

theorem cursor_limit (hn : 0 < n) (le : n ≤ M) :
    (⨆ k, Weight.expectation (iid (uniform M) k)
      (fun xs => completedCursor (scan n 0 xs))) =
      (M : ℝ≥0∞) / ↑(M - M % n) := by
  simpa using cursor_limit_from hn le 0

end
end Kuno.Logic
