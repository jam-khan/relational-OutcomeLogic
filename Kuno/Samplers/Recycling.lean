import Kuno.Samplers.Rejection

/-! # Recycling conditional randomness -/

/-!
## Uniformity given the observed history

A public history selects the next bound. All states in each private range have
equal point weight. The history includes the decision even on rejection.
Zero-width branches are impossible and never require normalization.
-/

section
open RelOL RelOL.Prob
open scoped ENNReal

namespace Kuno

variable {m n u r : ℕ}

/-- An out-of-range tag describes an empty fiber. -/
def width (m n : ℕ) (tag : Option ℕ) : ℕ :=
  if tag.getD 0 < n then residualSize m n tag else 0

def recover (m n : ℕ) : Option ℕ → ℕ → ℕ
  | none, r => m - m % n + r
  | some k, r => n * r + k

/-- Injectivity, surjectivity and support of one step, for either branch. -/
theorem inverse_step (hn : 0 < n) (tag : Option ℕ) :
    u < m ∧ recycle m n u = (tag, r) ↔
      r < width m n tag ∧ u = recover m n tag r := by
  have cut : m - m % n = m / n * n := by
    rw [Nat.mul_comm]
    have := Nat.mod_add_div m n
    omega
  cases tag with
  | none =>
    simp only [width, Option.getD_none, ite_eq_left hn, residualSize, recover, recycle]
    have := Nat.mod_le m n
    split
    · constructor
      · simp
      · rintro ⟨_, eq⟩
        omega
    · simp only [Prod.mk.injEq, true_and]
      constructor <;> rintro ⟨_, _⟩ <;> constructor <;> omega
  | some k =>
    have bound : u < m - m % n ↔ u / n < m / n := by
      rw [cut, Nat.div_lt_iff_lt_mul hn]
    constructor
    · rintro ⟨_, eq⟩
      unfold recycle at eq
      split at eq
      · rename_i h
        obtain ⟨rfl, rfl⟩ := (show u % n = k ∧ u / n = r by simpa using eq)
        simp only [width, Option.getD_some, ite_eq_left (Nat.mod_lt u hn), residualSize, recover]
        exact ⟨bound.mp h, (Nat.div_add_mod u n).symm⟩
      · simp at eq
    · simp only [width, Option.getD_some, residualSize, recover]
      rintro ⟨hr, rfl⟩
      by_cases hk : k < n
      · rw [ite_eq_left hk] at hr
        have q : (n*r+k) / n = r := by rw [Nat.mul_add_div hn, Nat.div_eq_of_lt hk, Nat.add_zero]
        have h := bound.mpr (by rwa [q])
        refine ⟨h.trans_le (Nat.sub_le _ _), ?_⟩
        rw [recycle, ite_eq_left h, Nat.mul_add_mod, Nat.mod_eq_of_lt hk, q]
      · simp [hk] at hr

noncomputable section

variable {H : Type}

/-- Within each public history the private value is uniform on [0, size).
The density includes the probability of reaching that history. -/
def UniformState (size : H → ℕ) (μ : Weight (H × ℕ)) : Prop :=
  ∃ d : Weight H, ∀ h u, μ (h, u) = if u < size h then d h else 0

def reveal (size bound : H → ℕ) (p : H × ℕ) : (H × Option ℕ) × ℕ :=
  let v := recycle (size p.1) (bound p.1) p.2
  ((p.1, v.1), v.2)

def remaining (size bound : H → ℕ) (p : H × Option ℕ) :=
  width (size p.1) (bound p.1) p.2

variable {size : H → ℕ} {μ : Weight (H × ℕ)}

/-- Revealing a sample or a rejection preserves the private invariant.
In particular, the next bound may depend on the entire new history. -/
theorem reveal_point {d : Weight H}
    (law : ∀ h u, μ (h, u) = if u < size h then d h else 0)
    (bound : H → ℕ) (pos : ∀ h, 0 < bound h) :
    ∀ p r, pushforward (reveal size bound) μ (p,r) =
      if r < remaining size bound p then d p.1 else 0 := by
  rintro ⟨h, tag⟩ r
  let v := recover (size h) (bound h) tag r
  have inv (u : ℕ) := inverse_step (u := u) (r := r) (m := size h) (pos h) tag
  rw [pushforward, Weight.bind_apply, tsum_eq_single (h,v)]
  · change μ (h,v) * _ = if r < width (size h) (bound h) tag then d h else 0
    by_cases hr : r < width (size h) (bound h) tag
    · obtain ⟨lt, eq⟩ := (inv v).mpr ⟨hr, rfl⟩
      simp [reveal, law, eq, lt, hr]
    · by_cases hv : v < size h
      · have ne : recycle (size h) (bound h) v ≠ (tag,r) :=
          fun e => hr ((inv v).mp ⟨hv, e⟩).1
        have hn : ((h,tag),r) ≠ reveal size bound (h,v) := by
          intro e
          apply ne
          exact (congrArg (fun p => (p.1.2,p.2)) e).symm
        simp [hn, hr]
      · simp [law, hv, hr]
  · rintro ⟨g,u⟩ ne
    by_cases lt : u < size g
    · have diff : ((h,tag),r) ≠ reveal size bound (g,u) := by
        intro e
        have eg : h = g := congrArg (fun p => p.1.1) e
        subst g
        have eq : recycle (size h) (bound h) u = (tag,r) :=
          (congrArg (fun p => (p.1.2,p.2)) e).symm
        exact ne (Prod.ext rfl ((inv u).mp ⟨lt, eq⟩).2)
      simp [diff]
    · simp [law, lt]

/-- After a history-dependent request the new private integer is uniform conditional
on the extended history, including an observed rejection. -/
theorem UniformState.step (hμ : UniformState size μ) (bound : H → ℕ) (pos : ∀ h, 0 < bound h) :
    UniformState (remaining size bound) (pushforward (reveal size bound) μ) := by
  obtain ⟨d, law⟩ := hμ
  exact ⟨fun p => d p.1, reveal_point law bound pos⟩

private theorem row_mass (d : Weight H)
    (law : ∀ h u, μ (h, u) = if u < size h then d h else 0) (h : H) :
    Weight.mass (fun v => μ (h,v)) = (size h : ℝ≥0∞) * d h := by
  rw [Weight.mass_eq_tsum, tsum_eq_sum (s := Finset.range (size h))]
  · rw [Finset.sum_congr rfl (g := fun _ => d h) (fun i hi => by
      rw [law, ite_eq_left (Finset.mem_range.mp hi)]), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
  · intro v hv
    simp [law, Finset.mem_range.mpr.mt hv]

/-- Replace a private residual by an independent uniform integer in the
range determined by the public history. An empty range has zero weight. -/
def redraw (size : H → ℕ) (p : H × ℕ) : Weight (H × ℕ) :=
  pushforward (fun i : Fin (size p.1) => (p.1, i.val)) (uniform (size p.1))

private theorem redraw_point (size : H → ℕ) (μ : Weight (H × ℕ)) (h : H) (u : ℕ) :
    Weight.bind μ (redraw size) (h, u) =
      if u < size h then Weight.mass (fun v => μ (h, v)) * (size h : ℝ≥0∞)⁻¹ else 0 := by
  rw [Weight.bind_apply, tsum_prod', tsum_eq_single h]
  · change (∑' v, μ (h, v) * redraw size (h, 0) (h, u)) = _
    rw [ENNReal.tsum_mul_right, ← Weight.mass_eq_tsum, redraw, pushforward, Weight.bind_apply]
    by_cases hu : u < size h
    · rw [ite_eq_left hu, tsum_eq_single (⟨u, hu⟩ : Fin (size h))]
      · simp [uniform]
      · intro i ne
        have diff : u ≠ i.val := fun e => ne (Fin.ext e.symm)
        simp [diff]
    · have diff (i : Fin (size h)) : u ≠ i.val := by omega
      simp [hu, diff]
  · intro j ne
    simp [redraw, pushforward, Ne.symm ne]

/-- Redrawing a private residual is redundant exactly when it is uniform
conditional on the entire history. This includes histories of weight zero. -/
theorem redraw_eq_iff : Weight.bind μ (redraw size) = μ ↔ UniformState size μ := by
  constructor
  · intro eq
    refine ⟨fun h => Weight.mass (fun v => μ (h, v)) * (size h : ℝ≥0∞)⁻¹, fun h u => ?_⟩
    exact (congrFun eq (h, u)).symm.trans (redraw_point size μ h u)
  · rintro ⟨d, law⟩
    funext ⟨h, u⟩
    rw [redraw_point, row_mass d law, law]
    split
    · next hu =>
      rw [mul_comm _ (d h), mul_assoc, ENNReal.mul_inv_cancel
        (by exact_mod_cast (Nat.zero_lt_of_lt hu).ne') (by simp), mul_one]
    · rfl

/-- Recover the normalized conditional law for a reachable history. -/
theorem UniformState.conditional (hμ : UniformState size μ) (h : H)
    (pos : 0 < Weight.mass (fun u => μ (h, u))) (fin : Weight.mass (fun u => μ (h, u)) ≠ ∞)
    (u : Fin (size h)) :
    normalize (fun v => μ (h,v)) u.val = (size h : ℝ≥0∞)⁻¹ := by
  obtain ⟨d, law⟩ := hμ
  have mass := row_mass d law h
  change (Weight.mass (fun v => μ (h,v)))⁻¹ * μ (h,u.val) = _
  rw [law, ite_eq_left u.isLt, ← ENNReal.div_eq_inv_mul, ← one_div,
    ENNReal.div_eq_div_iff (by exact_mod_cast (Nat.zero_lt_of_lt u.isLt).ne') (by simp)
      pos.ne' fin, mul_one, mass]

/-- Forgetting past decisions preserves the invariant if the new history
still determines the size. This is the side condition for merging paths. -/
theorem UniformState.forget {G : Type} (hμ : UniformState size μ)
    (f : H → G) (newSize : G → ℕ) (compatible : ∀ h, newSize (f h) = size h) :
    UniformState newSize (pushforward (fun p => (f p.1, p.2)) μ) := by
  obtain ⟨d, law⟩ := hμ
  refine ⟨pushforward f d, fun g r => ?_⟩
  rw [pushforward, Weight.bind_apply, tsum_prod']
  have eq (h : H) :
      (∑' u, μ (h, u) * (Weight.pure (f h, u) : Weight _) (g, r)) =
        if r < newSize g then d h * Weight.pure (f h) g else 0 := by
    rw [tsum_eq_single r]
    · by_cases e : g = f h
      · subst g
        simp [compatible, law]
      · simp [e]
    · intro u ne
      simp [Ne.symm ne]
  simp_rw [eq]
  split <;> simp [pushforward]

/-- Append a fresh independent digit to the private reservoir. -/
def refill (B : ℕ) (μ : Weight (H × ℕ)) : Weight (H × ℕ) :=
  Weight.bind μ fun p =>
    pushforward (fun x : Fin B => (p.1, B*p.2 + x.val)) (uniform B)

theorem refill_apply {B : ℕ} (hB : 0 < B) (h : H) (r : ℕ) :
    refill B μ (h,r) = μ (h,r/B) * (B : ℝ≥0∞)⁻¹ := by
  let digit : Fin B := ⟨r % B, Nat.mod_lt _ hB⟩
  have inv (i : ℕ) (j : Fin B) (e : r = B*i + j.val) : r/B = i ∧ r%B = j.val := by
    rw [e, Nat.mul_add_div hB, Nat.div_eq_of_lt j.isLt, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    simp
  rw [refill, Weight.bind_apply, tsum_eq_single (h,r/B), pushforward, Weight.bind_apply,
    tsum_eq_single digit]
  · simp [digit, Nat.div_add_mod, uniform]
  · intro j ne
    have diff : r ≠ B*(r/B) + j.val := fun e => ne (Fin.ext (inv _ j e).2.symm)
    simp [diff]
  · rintro ⟨g,i⟩ ne
    have diff (j : Fin B) : (h,r) ≠ (g, B*i + j.val) := by
      intro eq
      obtain ⟨rfl, e⟩ := Prod.mk.inj eq
      exact ne (Prod.ext rfl (inv i j e).1.symm)
    simp [pushforward, diff]

theorem UniformState.refill {B : ℕ} (hμ : UniformState size μ) (hB : 0 < B) :
    UniformState (fun h => size h * B) (Kuno.refill B μ) := by
  obtain ⟨d, law⟩ := hμ
  refine ⟨fun h => d h * (B : ℝ≥0∞)⁻¹, fun h r => ?_⟩
  simp only [refill_apply hB, law, Nat.div_lt_iff_lt_mul hB]
  split <;> simp

/-- A fresh uniform reservoir with a single public history. -/
def fresh (m : ℕ) : Weight (Unit × ℕ) :=
  pushforward (fun u : Fin m => ((),u.val)) (uniform m)

theorem fresh_point (m : ℕ) (h : Unit) (u : ℕ) :
    fresh m (h,u) = if u < m then (m : ℝ≥0∞)⁻¹ else 0 := by
  rw [fresh, pushforward, Weight.bind_apply]
  by_cases hu : u < m
  · rw [tsum_eq_single (⟨u,hu⟩ : Fin m)]
    · simp [hu, uniform]
    · intro i ne
      have diff : u ≠ i.val := fun e => ne (Fin.ext e.symm)
      simp [diff]
  · have diff (i : Fin m) : u ≠ i.val := by omega
    simp [hu, diff]

theorem fresh_uniform (m : ℕ) : UniformState (fun _ => m) (fresh m) :=
  ⟨fun _ => (m : ℝ≥0∞)⁻¹, fresh_point m⟩

/-- A second sampler may inspect the first tag, including rejection, and
take a fresh digit before splitting again. -/
theorem two_steps {B : ℕ} (hμ : UniformState size μ) (hB : 0 < B)
    (a : H → ℕ) (b : H × Option ℕ → ℕ) (ha : ∀ h, 0 < a h) (hb : ∀ h, 0 < b h) :
    let out := pushforward (reveal size a) μ
    let size' := fun p => remaining size a p * B
    UniformState (remaining size' b) (pushforward (reveal size' b) (refill B out)) :=
  ((hμ.step a ha).refill hB).step b hb

/-- Two decisions on the same initial reservoir, with no new entropy. -/
def joint (m n : ℕ) (b : Option ℕ → ℕ) :=
  let size := fun _ : Unit => m
  let a := fun _ : Unit => n
  let firstState := pushforward (reveal size a) (fresh m)
  pushforward (reveal (remaining size a) (fun p => b p.2)) firstState

/-- The probability of any ordered pair of tags is its final residual
width divided by the original width. Either tag may denote rejection. -/
theorem joint_mass (m : ℕ) (hn : 0 < n) (b : Option ℕ → ℕ) (hb : ∀ t, 0 < b t)
    (t s : Option ℕ) :
    Weight.mass (fun r => joint m n b ((((),t),s),r)) =
      (width (width m n t) (b t) s : ℝ≥0∞) / m := by
  let size := fun _ : Unit => m
  let a := fun _ : Unit => n
  let d := fun _ : Unit => (m : ℝ≥0∞)⁻¹
  have law := reveal_point (size := size) (μ := fresh m) (d := d)
    (fresh_point m) a (fun _ => hn)
  have both := reveal_point (size := remaining size a) (d := fun p => d p.1)
    law (fun p => b p.2) (fun p => hb p.2)
  rw [div_eq_mul_inv]
  exact row_mass (fun p => d p.1.1) both (((),t),s)

/-- In a 14-state reservoir a bound of 4 leaves three states on success
and two on rejection. A second draw can use *either* branch exactly. -/
theorem fourteen (t : Option ℕ) (ht : t.getD 0 < 4)
    (k : ℕ) (hk : k < width 14 4 t) :
    Weight.mass (fun r => joint 14 4 (fun w => if w.isSome then 3 else 2)
      ((((),t),some k),r)) = 1/14 := by
  rw [joint_mass 14 (by decide : 0 < 4) _ (by intro w; split <;> decide)]
  have w : width 14 4 t = if t.isSome then 3 else 2 := by
    rw [width, ite_eq_left ht]
    cases t <;> rfl
  rw [← w]
  have lt : 0 < width 14 4 t := by omega
  simp only [width, Option.getD_some, ite_eq_left ht] at hk lt ⊢
  rw [ite_eq_left hk, residualSize, Nat.div_self lt]
  simp

end
end Kuno
end

/-! ## Eliminating a redraw -/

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

end
end Kuno.Logic
