import Kuno.Samplers.Shuffle
import Mathlib.Logic.Equiv.Fintype

/-!
# Distributed data-loader epochs

One shuffle feeds all ranks. The reference repeats the start of the permutation
or trims the tail to get equal lengths. The shared implementation reads directly
from the original permutation. Positions distinguish even identical examples.
-/

namespace Kuno.Distributed
open RelOL RelOL.Prob Logic Shuffle Equiv Finset

variable {n w t : ℕ} {drop : Bool}

/-- Number of examples per rank. A partial final round is dropped or filled. -/
def width (n w : ℕ) (drop : Bool) : ℕ :=
  n / w + if drop ∨ n % w = 0 then 0 else 1

def total (n w : ℕ) (drop : Bool) : ℕ := width n w drop * w

theorem drop_size (n w : ℕ) : total n w true = n - n % w := by
  have e := Nat.div_add_mod n w
  simp only [total, width, true_or, ↓reduceIte, Nat.add_zero, Nat.mul_comm (n / w)]
  omega

theorem pad_size (n : ℕ) (hw : 0 < w) : n ≤ total n w false ∧ total n w false < n + w := by
  have e := Nat.div_add_mod n w
  have h := Nat.mod_lt n hw
  simp only [total, width, Bool.false_eq_true, false_or, Nat.add_mul, Nat.mul_comm (n / w)]
  split <;> simp only [Nat.zero_mul, Nat.one_mul] <;> omega

/-- Reference order before striding, also when there are more ranks than rows. -/
def materialize (w : ℕ) (drop : Bool) (a : Rows) : Rows :=
  Array.ofFn fun i : Fin (total a.size w drop) => a[i.val % a.size]?.getD 0

/-- Read directly without constructing the padded array. -/
def streams (w : ℕ) (drop : Bool) (a : Rows) (r : Fin w) (j : ℕ) : Option (Lang.Word 64) :=
  if j < width a.size w drop then a[(r.val + j * w) % a.size]? else none

private theorem in_range (r : Fin w) (j m : ℕ) : r.val + j * w < m * w ↔ j < m := by
  rw [← Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt r.isLt), Nat.add_mul_div_right _ _
    (Nat.zero_lt_of_lt r.isLt), Nat.div_eq_of_lt r.isLt, Nat.zero_add]

private theorem nonempty (j : ℕ) (h : j < width n w drop) : 0 < n := by
  by_contra! eq
  simp [width, Nat.eq_zero_of_le_zero eq] at h

/-- No rank is short, including the zero-row and drop-all cases. -/
theorem balanced (a : Rows) (r : Fin w) (j : ℕ) :
    (streams w drop a r j).isSome ↔ j < width a.size w drop := by
  unfold streams
  split
  · rename_i h
    rw [Array.getElem?_eq_getElem (Nat.mod_lt _ (nonempty j h))]
    simp [h]
  · simp_all

/-- The host copies an ordinary stride and appends at most one wrapped ID. -/
theorem wrap_last (r : Fin w) {j : ℕ} (inside : j < width n w drop)
    (past : n ≤ r.val + j * w) : drop = false ∧ j + 1 = width n w drop := by
  have le : n / w ≤ j := by
    by_contra! lt
    exact (not_lt.mpr past) ((in_range r j (n / w)).mpr lt |>.trans_le (Nat.div_mul_le_self n w))
  unfold width at *
  split at inside
  · omega
  · rename_i h
    simp only [not_or, Bool.not_eq_true] at h
    simp [h.1, h.2]
    omega

/-- A single publication agrees pointwise with every rank rebuilding the
same shuffle, applying the reference adjustment and taking its stride. -/
theorem share (a : Rows) (replay : Fin w → Rows) (agree : ∀ r, replay r = a) (drop : Bool) :
    (fun r => worker (materialize w drop (replay r)) r) = streams w drop a := by
  funext r j
  rw [agree, worker, materialize, Array.getElem?_ofFn, streams, total]
  by_cases h : j < width a.size w drop
  · rw [dite_eq_left ((in_range r j _).mpr h), ite_eq_left h,
      Array.getElem?_eq_getElem (Nat.mod_lt _ (nonempty j h))]
    simp
  · rw [dite_eq_right (mt (in_range r j _).mp h), ite_eq_right h]

/-- Each rank checks the same immutable snapshot of the requested epochs
and sampler settings before consuming the published array. -/
def publish {Key : Type} [DecidableEq Key] (request : Fin w → Key) (a : Rows)
    (drop : Bool) (r : Fin w) : Option (ℕ → Option (Lang.Word 64)) :=
  if ∀ s, request s = request r then some (streams w drop a r) else none

/-- The local decisions either all reject or give exactly the reference
streams for the requested keys. This assumes publication of one snapshot. -/
theorem synchronized {Key : Type} [DecidableEq Key] (request : Fin w → Key)
    (generate : Key → Rows) (leader : Fin w) (drop : Bool) :
    publish request (generate (request leader)) drop =
      if ∀ s, request s = request leader then
        fun r => some (worker (materialize w drop (generate (request r))) r)
      else fun _ => none := by
  split
  · rename_i agree
    have law := share (generate (request leader)) (fun r => generate (request r))
      (fun r => congrArg generate (agree r)) drop
    funext r
    have localEq : ∀ s, request s = request r := fun s => (agree s).trans (agree r).symm
    rw [publish, ite_eq_left localEq, ← law]
  · rename_i disagree
    funext r
    have conflict : ¬ ∀ s, request s = request r :=
      fun h => disagree fun s => (h s).trans (h leader).symm
    rw [publish, ite_eq_right conflict]

/-- Global slots occupied by position i of the shuffled array. -/
def visits (t : ℕ) (i : Fin n) : Finset ℕ :=
  (range t).filter fun x => x % n = i.val

/-- The slots of the original positions partition the entire adjusted order. -/
theorem coverage (p : Perm (Fin n)) (hn : 0 < n) {x : ℕ} (hx : x < t) :
    ∃! i : Fin n, x ∈ visits t (p.symm i) := by
  let j : Fin n := ⟨x % n, Nat.mod_lt x hn⟩
  refine ⟨p j, mem_filter.mpr ⟨mem_range.mpr hx, by simp [j]⟩, ?_⟩
  intro i hi
  exact p.symm.injective (by rw [symm_apply_apply]; exact Fin.ext (mem_filter.mp hi).2.symm)

/-- Rank and ordinal of a copy identify the exact value returned in its slot. -/
theorem locate {a : Rows} (hw : 0 < w) (p : Perm (Fin a.size)) (i : Fin a.size)
    {x : ℕ} (hit : x ∈ visits (total a.size w drop) (p.symm i)) :
    ∃! q : Fin w × ℕ, q.1.val + q.2 * w = x ∧
      streams w drop (arrange a p) q.1 q.2 = some a[i.val] := by
  obtain ⟨bound, old⟩ := mem_filter.mp hit
  obtain ⟨q, eq, uniq⟩ := partition hw x
  have lt := (in_range q.1 q.2 (width a.size w drop)).mp (eq ▸ mem_range.mp bound)
  refine ⟨q, ⟨eq, ?_⟩, fun b h => uniq b h.1⟩
  rw [streams, arrange_size, ite_eq_left lt, eq, old, arrange, Array.getElem?_ofFn]
  simp

/-- Every copy has an ordinal u. Its global slot is i + u * n. -/
private theorem copy_bound (i : Fin n) (u t : ℕ) :
    i.val + u * n < t ↔ u < t / n + if i.val < t % n then 1 else 0 := by
  have hn := Nat.zero_lt_of_lt i.isLt
  have e : t % n + t / n * n = t := by rw [Nat.mul_comm]; exact Nat.mod_add_div _ _
  have a : i.val + u * n < t / n * n ↔ u < t / n := in_range i u _
  have b : t < u * n ↔ t / n < u := (Nat.div_lt_iff_lt_mul hn).symm
  rcases lt_trichotomy u (t / n) with h|h|h
  · have := a.mpr h
    omega
  · subst u
    split <;> omega
  · have := b.mpr h
    split <;> omega

/-- Includes repeated padding for tiny data sets and missing IDs when dropping. -/
theorem multiplicity (t : ℕ) (i : Fin n) :
    (visits t i).card = t / n + if i.val < t % n then 1 else 0 := by
  symm
  conv => lhs; rw [← card_range (t / n + _)]
  apply card_bij (fun u _ => i.val + u * n)
  · intro u hu
    exact mem_filter.mpr ⟨mem_range.mpr ((copy_bound i u t).mpr (mem_range.mp hu)),
      by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]⟩
  · intro u _ v _ e
    exact Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt i.isLt) (Nat.add_left_cancel e)
  · intro x hx
    obtain ⟨lt, r⟩ := mem_filter.mp hx
    have eq : i.val + x / n * n = x := by rw [← r, Nat.mul_comm]; exact Nat.mod_add_div _ _
    refine ⟨x / n, mem_range.mpr ((copy_bound i _ _).mp ?_), eq⟩
    rw [eq]
    exact mem_range.mp lt

/-! ## Which rows are retained or receive an extra copy? -/

noncomputable section
open scoped ENNReal

/-- The possible sets of k original IDs. -/
abbrev Choices (n k : ℕ) := ↥((univ : Finset (Fin n)).powersetCard k)

-- Once the chosen set is fixed, the remaining permutation only reorders
-- the positions inside s and inside its complement.
private abbrev Residual (s : Finset (Fin n)) :=
  {p : Perm (Fin n) // s.map p.toEmbedding = s}

private def chosen (s : Finset (Fin n)) (p : Perm (Fin n)) : Choices n s.card :=
  ⟨s.map p.toEmbedding, mem_powersetCard.mpr ⟨subset_univ _, card_map _⟩⟩

private theorem transport (s : Finset (Fin n)) (v : Choices n s.card) :
    ∃ p : Perm (Fin n), s.map p.toEmbedding = v.val :=
  Perm.exists_map_finset_eq s v.val (mem_powersetCard.mp v.property).2.symm

private def move (s : Finset (Fin n)) (v : Choices n s.card) : Perm (Fin n) :=
  Classical.choose (transport s v)

private theorem move_spec (s : Finset (Fin n)) (v : Choices n s.card) :
    s.map (move s v).toEmbedding = v.val := Classical.choose_spec (transport s v)

private def remaining (s : Finset (Fin n)) (p : Perm (Fin n)) : Residual s :=
  ⟨p.trans (move s (chosen s p)).symm, by
    rw [trans_toEmbedding, ← map_map]
    change (chosen s p).val.map _ = _
    rw [← move_spec s (chosen s p), map_map, ← trans_toEmbedding, self_trans_symm,
      refl_toEmbedding, map_refl]⟩

private theorem restore (s : Finset (Fin n)) (v : Choices n s.card) (q : Residual s) :
    chosen s (q.val.trans (move s v)) = v := by
  apply Subtype.ext
  change s.map _ = _
  rw [trans_toEmbedding, ← map_map, q.property, move_spec]

private def split (s : Finset (Fin n)) : Perm (Fin n) ≃ Choices n s.card × Residual s where
  toFun p := (chosen s p, remaining s p)
  invFun t := t.2.val.trans (move s t.1)
  left_inv p := by
    change (p.trans (move s (chosen s p)).symm).trans _ = p
    ext
    simp
  right_inv := by
    rintro ⟨v, q⟩
    apply Prod.ext (restore s v q)
    apply Subtype.ext
    change (q.val.trans (move s v)).trans (move s (chosen s (q.val.trans (move s v)))).symm = _
    rw [restore]
    ext
    simp

/-- Any fixed set of slots in a uniform shuffle gives a uniform subset of IDs. -/
theorem subsetTickets (s : Finset (Fin n)) :
    Draws (fun p : Perm (Fin n) => s.map p.toEmbedding)
      (fun v : Choices n s.card => v.val) := by
  let : Nonempty (Residual s) := ⟨⟨Equiv.refl _, by simp⟩⟩
  exact Draws.of_equiv (split s) fun _ => rfl

private theorem subset_point (s b : Finset (Fin n)) :
    pushforward (fun p : Perm (Fin n) => s.map p.toEmbedding) (flat _) b =
      if b.card = s.card then (n.choose s.card : ℝ≥0∞)⁻¹ else 0 := by
  rw [(subsetTickets s).sound, pushforward, Weight.bind_apply]
  split
  · rename_i h
    let v : Choices n s.card := ⟨b, mem_powersetCard.mpr ⟨subset_univ _, h⟩⟩
    rw [tsum_eq_single v]
    · simp [v, flat, Choices]
    · intro t ne
      have diff : b ≠ t.val := fun eq => ne (Subtype.ext eq.symm)
      simp [diff]
  · rename_i h
    have diff (t : Choices n s.card) : b ≠ t.val := by
      rintro rfl
      exact h (mem_powersetCard.mp t.property).2
    simp [diff]

private def front (n k : ℕ) := univ.filter fun i : Fin n => i.val < k

private theorem front_size {k : ℕ} (h : k ≤ n) : (front n k).card = k := by
  rcases lt_or_eq_of_le h with lt|eq
  · have sub : front n k = Iio (⟨k, lt⟩ : Fin n) := by
      ext i
      simp [front, Fin.lt_def]
    rw [sub, Fin.card_Iio]
  · subst k
    simp [front]

def retained (t : ℕ) (p : Perm (Fin n)) :=
  univ.filter fun i => 0 < (visits t (p.symm i)).card

def extra (t : ℕ) (p : Perm (Fin n)) :=
  univ.filter fun i => t / n < (visits t (p.symm i)).card

private theorem retained_eq (t : ℕ) (p : Perm (Fin n)) :
    retained t p = (front n t).map p.toEmbedding := by
  ext i
  simp only [retained, front, mem_map_equiv, mem_filter, mem_univ, true_and, card_pos]
  constructor
  · rintro ⟨x, h⟩
    obtain ⟨lt, eq⟩ := mem_filter.mp h
    exact eq ▸ (Nat.mod_le x n).trans_lt (mem_range.mp lt)
  · intro h
    exact ⟨_, mem_filter.mpr ⟨mem_range.mpr h, Nat.mod_eq_of_lt (p.symm i).isLt⟩⟩

private theorem extra_eq (t : ℕ) (p : Perm (Fin n)) :
    extra t p = (front n (t % n)).map p.toEmbedding := by
  ext i
  simp only [extra, front, mem_map_equiv, mem_filter, mem_univ, true_and, multiplicity]
  split <;> simp_all

/-- Padding always includes every original position. -/
theorem pad_coverage (hw : 0 < w) (p : Perm (Fin n)) :
    retained (total n w false) p = univ := by
  ext i
  rw [retained_eq, mem_map_equiv]
  exact iff_of_true (mem_filter.mpr ⟨mem_univ _, (p.symm i).isLt.trans_le (pad_size n hw).1⟩)
    (mem_univ _)

/-- A dropped tail leaves at most one copy of each original position. -/
theorem drop_unique (w : ℕ) (i : Fin n) : (visits (total n w true) i).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  have old (z : ℕ) (h : z ∈ visits (total n w true) i) : z = i.val := by
    obtain ⟨lt, eq⟩ := mem_filter.mp h
    have bound := mem_range.mp lt
    rw [drop_size] at bound
    rwa [Nat.mod_eq_of_lt (show z < n by omega)] at eq
  exact (old x hx).trans (old y hy).symm

/-- Drop-last retains a uniform set of exactly total n w true original IDs. -/
theorem drop_probability (w : ℕ) (b : Finset (Fin n)) :
    let t := total n w true
    pushforward (retained t) (flat (Perm (Fin n))) b =
      if b.card = t then (n.choose t : ℝ≥0∞)⁻¹ else 0 := by
  dsimp only
  rw [show retained (n := n) (total n w true) = _ from funext (retained_eq _),
    subset_point, front_size (show total n w true ≤ n by rw [drop_size]; omega)]

/-- Each ID gets t / n full copies and a uniform subset gets one more.
This includes n < w, where some positions may occur more than twice. -/
theorem pad_probability (w : ℕ) (b : Finset (Fin n)) :
    let k := total n w false % n
    pushforward (extra (total n w false)) (flat (Perm (Fin n))) b =
      if b.card = k then (n.choose k : ℝ≥0∞)⁻¹ else 0 := by
  have le : total n w false % n ≤ n := by
    cases n with
    | zero => simp [total, width]
    | succ n => exact (Nat.mod_lt _ (by omega)).le
  dsimp only
  rw [show extra (n := n) (total n w false) = _ from funext (extra_eq _),
    subset_point, front_size le]

/-- The entire family of ordered streams has the reference law. Only the
shuffle is compiled. The client observes the completed buffer under refill. -/
theorem compiled {a : Rows} {duo fast : Bool} (plan : Schedule.Artifact (kernel duo fast))
    (fit : a.size < M) (w : ℕ) (drop : Bool) :
    (∀ xs, Returns plan ⟨1, a⟩ xs) ∧
    pushforward (streams w drop)
      (⨆ k, Weight.bind (pushforward (outcome duo ⟨1, a⟩) (iid (uniform M) k)) delivered) =
      pushforward (fun p : Perm (Fin a.size) =>
        fun r : Fin w => worker (materialize w drop (arrange a p)) r) (flat _) := by
  obtain ⟨run, law⟩ := Shuffle.compiled plan fit
  refine ⟨run, ?_⟩
  rw [law, uniformRows, pushforward_pushforward]
  exact congrArg (fun f => pushforward f (flat (Perm (Fin a.size))))
    (funext fun p => (share (arrange a p) (fun _ => arrange a p) (fun _ => rfl) drop).symm)

end
end Kuno.Distributed
