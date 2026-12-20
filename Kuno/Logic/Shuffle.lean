import Kuno.Lang.Shuffle
import Kuno.Logic.Bounded
import Mathlib.GroupTheory.Perm.Fin

/-!
# Fisher–Yates by two ticket bijections

A rank represents two independent choices. A uniform permutation on the
current prefix and one new choice represent a uniform permutation on the
extended prefix. Both bijections act before the common continuation.
-/

namespace Kuno.Shuffle
open RelOL RelOL.Prob Logic Equiv
open scoped ENNReal
noncomputable section

/-- A direct pRelOL derivation of the paired index draw. -/
theorem tickets (a b : ℕ) :
    Draws (finProdFinEquiv.symm : Fin (a * b) ≃ Fin a × Fin b) id :=
  Draws.of_equiv (finProdFinEquiv.symm.trans (Equiv.prodPUnit _).symm) (fun _ => rfl)

private theorem relabel {A B X : Type} [Fintype A] [Fintype B] {e : A → B} (law : Draws e id)
    (f : B → Weight X) :
    Weight.bind (flat A) (fun x => f (e x)) = Weight.bind (flat B) f := by
  have eq := congrArg (fun μ => Weight.bind μ f) law.sound
  simpa only [bind_pushforward, id_eq] using eq

private theorem product {A B X : Type} [Fintype A] [Fintype B] (f : A × B → Weight X) :
    Weight.bind (flat (A × B)) f =
    Weight.bind (flat A) (fun a => Weight.bind (flat B) (fun b => f (a,b))) := by
  funext x
  simp only [Weight.bind_apply, tsum_fintype, Fintype.sum_prod_type, flat, Fintype.card_prod,
    Nat.cast_mul, ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _))
      (Or.inl (ENNReal.natCast_ne_top _)), Finset.mul_sum, mul_assoc]

/-- Joint law, valid through any continuation, including overlapping swaps. -/
theorem splitRank {a b : ℕ} {X : Type} (f : ℕ → ℕ → Weight X) :
    Weight.bind (flat (Fin (a*b))) (fun r => f (r.val / b) (r.val % b)) =
    Weight.bind (flat (Fin a)) (fun j => Weight.bind (flat (Fin b)) (fun k => f j k)) := by
  let g : Fin a × Fin b → Weight X := fun z => f z.1 z.2
  exact (relabel (tickets a b) g).trans (product g)

variable {n : ℕ}

private def keep (p : Perm (Fin n)) : Perm (Fin (n + 1)) :=
  finSuccEquivLast.symm.permCongr (optionCongr p)

@[simp] private theorem keep_last (p : Perm (Fin n)) : keep p (Fin.last n) = Fin.last n := by
  simp [keep, permCongr_def]

@[simp] private theorem keep_old (p : Perm (Fin n)) (x : Fin n) :
    keep p x.castSucc = (p x).castSucc := by simp [keep, permCongr_def]

private def extend (z : Perm (Fin n) × Fin (n + 1)) : Perm (Fin (n + 1)) :=
  (Equiv.swap (Fin.last n) z.2).trans (keep z.1)

private def insert : Perm (Fin n) × Fin (n + 1) ≃ Perm (Fin (n + 1)) :=
  Equiv.ofBijective extend (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp [Fintype.card_perm, Nat.factorial_succ, Nat.mul_comm]⟩
    rintro ⟨p,j⟩ ⟨q,k⟩ h
    have jk : j = k := by
      apply (extend (q,k)).injective
      rw [← show extend (p,j) = extend (q,k) from h]
      have eq := congrArg (fun e : Perm (Fin (n + 1)) => e k) h
      change extend (p,j) k = extend (q,k) k at eq
      rw [eq]
      simp [extend]
    subst k
    suffices p = q by simp [this]
    ext x
    have eq := DFunLike.congr_fun h (Equiv.swap (Fin.last n) j x.castSucc)
    simpa [extend] using congrArg Fin.val eq)

/-- The permutation maps output positions back to input positions. The suffix
is untouched. This definition also permits equal payloads at distinct positions. -/
def arrange (a : Rows) (p : Perm (Fin n)) : Rows :=
  Array.ofFn fun k : Fin a.size =>
    if h : k.val < n then a[(p ⟨k.val,h⟩).val]?.getD 0 else a[k.val]

@[simp] theorem arrange_size (a : Rows) (p : Perm (Fin n)) : (arrange a p).size = a.size := by
  simp [arrange]

private theorem at_old (a : Rows) (p : Perm (Fin n)) (k : Fin n) (le : n ≤ a.size) :
    (arrange a p)[k.val]? = a[(p k).val]? := by
  rw [Array.getElem?_eq_getElem (by simp; omega), Array.getElem?_eq_getElem (i := (p k).val)
    (by omega)]
  simp [arrange, Array.getElem_ofFn, k.isLt, Array.getElem?_eq_getElem
    (show (p k).val < a.size by omega)]

private theorem at_new (a : Rows) (p : Perm (Fin n)) (k : ℕ) (hk : n ≤ k) :
    (arrange a p)[k]? = a[k]? := by
  by_cases lt : k < a.size
  · rw [Array.getElem?_eq_getElem (by simpa), Array.getElem?_eq_getElem lt]
    simp [arrange, Array.getElem_ofFn, Nat.not_lt.mpr hk]
  · simp [Nat.le_of_not_gt lt]

private theorem swap_at (a : Rows) (j k : Fin (n + 1)) (h : n < a.size) :
    (swap a n j)[k.val]? = a[(Equiv.swap (Fin.last n) j k).val]? := by
  have hj : j.val < a.size := by omega
  have hk : k.val < a.size := by omega
  simp only [swap, BitVec.ofNat_eq_ofNat, Array.size_setIfInBounds, hk, getElem?_pos,
    Equiv.swap_apply_def, Fin.ext_iff, Fin.val_last]
  split_ifs <;> simp_all only [getElem?_pos, Option.getD_some, Option.some.injEq,
    Array.getElem_setIfInBounds_self, Fin.val_last]
  · rw [Array.getElem_setIfInBounds (by simpa), Array.getElem_setIfInBounds h]
    split_ifs <;> simp_all
  · rw [Array.getElem_setIfInBounds (by simpa), Array.getElem_setIfInBounds hk]
    split_ifs <;> first | rfl | omega

theorem swap_arrange (a : Rows) (p : Perm (Fin n)) (j : Fin (n + 1)) (h : n < a.size) :
    swap (arrange a p) n j = arrange a (insert (p,j)) := by
  apply Array.ext_getElem?
  intro i
  by_cases hi : i < n+1
  · let x : Fin (n + 1) := ⟨i,hi⟩
    rw [swap_at (arrange a p) j x (by simpa), at_old a _ x h]
    change (arrange a p)[(Equiv.swap (Fin.last n) j x).val]? =
      a[(keep p (Equiv.swap (Fin.last n) j x)).val]?
    generalize Equiv.swap (Fin.last n) j x = y
    cases y using Fin.lastCases with
    | last => simpa using at_new a p n le_rfl
    | cast y => simpa using at_old a p y h.le
  · rw [at_new a _ i (by omega)]
    have ne : j.val ≠ i := by omega
    simp [swap, ne, show n ≠ i by omega, at_new a p i (by omega)]

/-- Keep exactly the completed arrays. Refill requests carry no mass here. -/
def completed (s : Stage) : Weight Rows :=
  if s.i < s.a.size then 0 else Weight.pure s.a

def segment (d : Bool) (s : Stage) (k : ℕ) : Weight Rows :=
  Weight.bind (iid (uniform M) k) fun xs => completed (feed d s xs).1

def finish (d : Bool) (s : Stage) : Weight Rows := ⨆ k, segment d s k

variable {s : Stage} {d : Bool}

private theorem closed (done : s.a.size ≤ s.i) (k : ℕ) :
    segment d s k = Weight.pure s.a := by
  simp only [segment, stopped d s _ done, completed, ite_eq_right (not_lt.mpr done)]
  exact Weight.bind_const_of_isProbability _ (iid_probability (uniform_prob (by decide)) _) _

private theorem next (lt : s.i < s.a.size) (k : ℕ) :
    segment d s (k+1) = Weight.bind (uniform M) fun x => segment d (s.step d x) k := by
  rw [segment, iid, Weight.bind_assoc]
  simp only [bind_pushforward, feed, ite_eq_left lt, segment]

theorem segment_mono (d : Bool) (s : Stage) : Monotone (segment d s) := by
  apply monotone_nat_of_le_succ
  intro k
  induction k generalizing s with
  | zero =>
    by_cases h : s.i < s.a.size
    · simp [segment, iid, feed, completed, h]
    · rw [closed (not_lt.mp h), closed (not_lt.mp h)]
  | succ k ih =>
    by_cases h : s.i < s.a.size
    · rw [next h, next h]
      exact Weight.bind_mono le_rfl (fun x => ih _)
    · rw [closed (not_lt.mp h), closed (not_lt.mp h)]

private theorem finite (d : Bool) (s : Stage) (a : Rows) : finish d s a ≠ ∞ := by
  have sub : Weight.IsSubprob (finish d s) := by
    refine Weight.IsSubprob.iSup (segment_mono d s) fun k => ?_
    apply (iid_probability (uniform_prob (by decide : 0 < M)) k).isSubprob.bind
    intro xs
    unfold completed
    split
    · exact Weight.isSubprob_zero
    · exact (Weight.isProbability_pure _).isSubprob
  apply ne_top_of_le_ne_top ENNReal.one_ne_top
  apply le_trans _ (show Weight.mass (finish d s) ≤ 1 from sub)
  rw [Weight.mass_eq_tsum]
  exact le_tsum (finish d s) a

private theorem unfold_finish (d : Bool) (lt : s.i < s.a.size) :
    finish d s = Weight.bind (uniform M) (fun x => finish d (s.step d x)) := by
  let f := fun k x => segment d (s.step d x) k
  have mono : Monotone f := fun _ _ h x => segment_mono _ _ h
  have eq : (fun x => finish d (s.step d x)) = ⨆ k, f k := by
    funext x
    rw [iSup_apply]
    rfl
  rw [eq, Weight.bind_iSup_right _ _ mono]
  simp only [f, ← next lt]
  exact le_antisymm (iSup_le fun k =>
    le_iSup_of_le k (segment_mono d s (Nat.le_succ k))) (iSup_le fun k => le_iSup _ (k+1))

private theorem cancel_retry {p x y : ℝ≥0∞} (pos : 0 < p) (le : p ≤ 1) (fin : x ≠ ∞)
    (eq : x = (1 - p) * x + p * y) : x = y := by
  have fp := ne_top_of_le_ne_top ENNReal.one_ne_top le
  apply (ENNReal.mul_right_inj pos.ne' fp).mp
  apply (ENNReal.add_right_inj (ENNReal.mul_ne_top
    (ne_top_of_le_ne_top ENNReal.one_ne_top (tsub_le_self : 1 - p ≤ 1)) fin)).mp
  rw [← add_mul, tsub_add_cancel_of_le le, one_mul]
  exact eq

/-- Retries do not bias the ticket, even with a state-dependent continuation. -/
theorem finish_draw (d : Bool) (lt : s.i < s.a.size) (fit : s.a.size < M) :
    let p := d && paired s.i s.a.size
    finish d s = Weight.bind (flat (Fin (bound p s.i))) fun r => finish d (s.draw p r) := by
  let p := d && paired s.i s.a.size
  let b := bound p s.i
  have pos : 0 < b := bound_pos p s.i
  have le : b ≤ M := (fits lt fit (p := p) (fun h => (Bool.and_eq_true _ _ |>.mp h).2)).le
  let k : Option ℕ → Weight Rows
    | none => finish d s
    | some r => finish d (s.draw p r)
  have eq : finish d s = Weight.bind (first M b) k := by
    rw [unfold_finish d lt, first, bind_pushforward]
    congr 1
    funext x
    simp only [Stage.step, k, b, p]
    split <;> rename_i h <;> rw [h]
  have factor : hits M b = Weight.mass (hits M b) • flat (Fin b) := by
    have norm : normalize (hits M b) = flat (Fin b) := by
      funext j
      rw [normalized pos le, flat, Fintype.card_fin]
    rw [← norm, mass_smul_normalize (ne_top_of_le_ne_top ENNReal.one_ne_top (hitBounds pos le).2)]
  rw [first_split (by decide) pos, Weight.add_bind, Weight.smul_bind, Weight.pure_bind,
    bind_pushforward] at eq
  conv at eq => rhs; arg 2; arg 1; rw [factor]
  rw [Weight.smul_bind] at eq
  funext a
  exact cancel_retry (hitBounds pos le).1 (hitBounds pos le).2 (finite d s a) (congrFun eq a)

private theorem single (d : Bool) (a : Rows) (i : ℕ) (lt : i < a.size) (fit : a.size < M)
    (no : (d && paired i a.size) = false) :
    finish d ⟨i,a⟩ = Weight.bind (flat (Fin (i+1))) fun j => finish d ⟨i+1, swap a i j⟩ := by
  have eq := finish_draw (s := ⟨i,a⟩) d lt fit
  dsimp only at eq
  rw [no] at eq
  exact eq

/-- Two swaps are executed in sequence. The first swap's writes are visible
to the second, even when the new indices are equal. -/
theorem one_swap (d : Bool) (a : Rows) (i : ℕ) (lt : i < a.size) (fit : a.size < M) :
    finish d ⟨i,a⟩ = Weight.bind (flat (Fin (i+1))) fun j => finish d ⟨i+1, swap a i j⟩ := by
  cases h : d && paired i a.size with
  | false => exact single d a i lt fit h
  | true =>
    have eq := finish_draw (s := ⟨i,a⟩) d lt fit
    dsimp only at eq
    rw [h] at eq
    let f := fun j k => finish d ⟨i+2, swap (swap a i j) (i+1) k⟩
    refine eq.trans ((splitRank (a := i+1) (b := i+2) f).trans ?_)
    apply congrArg (Weight.bind _)
    funext j
    have yes := (Bool.and_eq_true _ _ |>.mp h).2
    have room := (pair_room lt yes).1
    symm
    apply single d _ _ (by simpa) (by simpa)
    simp only [paired, decide_eq_true_eq] at yes
    have odd : (a.size-(i+1)) % 2 ≠ 0 := by omega
    simp [paired, odd]

/-- Every permutation of positions has weight 1/n!, before projecting to
the payloads at those positions. -/
def uniformRows (a : Rows) : Weight Rows :=
  pushforward (arrange a) (flat (Perm (Fin a.size)))

private def average (d : Bool) (a : Rows) (i : ℕ) : Weight Rows :=
  Weight.bind (flat (Perm (Fin i))) fun p => finish d ⟨i,arrange a p⟩

private theorem grow (d : Bool) (a : Rows) (i : ℕ) (lt : i < a.size) (fit : a.size < M) :
    average d a i = average d a (i+1) := by
  unfold average
  have law : Draws (insert (n := i)) id :=
    Draws.of_equiv (insert.trans (Equiv.prodPUnit _).symm) (fun _ => rfl)
  rw [← relabel law (fun p => finish d ⟨i+1,arrange a p⟩), product]
  apply congrArg (Weight.bind _)
  funext p
  rw [one_swap _ _ _ (by simpa) (by simpa)]
  simp only [swap_arrange a p _ lt]

private theorem initial (d : Bool) (a : Rows) (n : ℕ) (small : n ≤ 1) :
    average d a n = finish d ⟨n,a⟩ := by
  have same (p : Perm (Fin n)) : arrange a p = a := by
    apply Array.ext (by simp)
    intro k hk hk'
    have one (j : Fin n) : p j = j := Fin.ext (by omega)
    simp [arrange, one]
  simp only [average, same]
  exact Weight.bind_const_of_isProbability _ flat_prob _

private theorem terminal (d : Bool) (done : s.a.size ≤ s.i) :
    finish d s = Weight.pure s.a := by simp [finish, closed done]

/-- Permutations act on positions, so repeated values can merge outcomes.
The completed law still has total mass one. -/
theorem uniformRows_probability (a : Rows) : Weight.IsProbability (uniformRows a) := by
  rw [Weight.IsProbability, uniformRows, mass_pushforward]
  exact flat_prob

theorem uniform_finish (d : Bool) (a : Rows) (fit : a.size < M) :
    finish d ⟨1,a⟩ = uniformRows a := by
  have last : average d a a.size = uniformRows a := by
    unfold average uniformRows pushforward
    apply congrArg (Weight.bind _)
    funext p
    exact terminal d (by simp)
  by_cases pos : 1 ≤ a.size
  · have growTo (i : ℕ) (hi : 1 ≤ i) (le : i ≤ a.size) :
        average d a 1 = average d a i := by
      induction i, hi using Nat.le_induction with
      | base => rfl
      | succ i _ ih => exact (ih (by omega)).trans (grow d a i le fit)
    exact (initial d a 1 le_rfl).symm.trans ((growTo a.size pos le_rfl).trans last)
  rw [← last, initial _ _ _ (by omega), terminal _ (s := ⟨1,a⟩) (by dsimp; omega),
    terminal _ (s := ⟨a.size,a⟩) le_rfl]

theorem pairing (a : Rows) (fit : a.size < M) :
    finish false ⟨1,a⟩ = finish true ⟨1,a⟩ :=
  (uniform_finish false a fit).trans (uniform_finish true a fit).symm

/-- The order delivered to one worker, with no row padding. -/
def worker (a : Rows) {w : ℕ} (rank : Fin w) (j : ℕ) : Option (Lang.Word 64) :=
  a[rank.val + j * w]?

/-- A common permutation partitions all positions, including the uneven
last batch. A worker can have an empty subsequence. -/
theorem partition {w : ℕ} (hw : 0 < w) (i : ℕ) :
    ∃! q : Fin w × ℕ, q.1.val + q.2 * w = i := by
  refine ⟨(⟨i % w, Nat.mod_lt i hw⟩, i / w), ?_, ?_⟩
  · simpa [Nat.mul_comm] using Nat.mod_add_div i w
  rintro ⟨r,j⟩ rfl
  simp [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt, Nat.add_mul_div_right _ _ hw,
    Nat.div_eq_of_lt r.isLt]

/-- Each original position has one worker and ordinal in the common
permutation. Distinct positions can carry equal payloads. -/
theorem exactly_once {w : ℕ} (hw : 0 < w) (a : Rows) (p : Perm (Fin a.size))
    (i : Fin a.size) :
    ∃! q : Fin w × ℕ, q.1.val + q.2 * w = (p.symm i).val ∧
      worker (arrange a p) q.1 q.2 = some a[i.val] := by
  obtain ⟨q,hq,unique⟩ := partition hw (p.symm i).val
  refine ⟨q, ⟨hq, ?_⟩, fun r hr => unique r hr.1⟩
  rw [worker, hq, at_old a p (p.symm i) le_rfl, apply_symm_apply,
    Array.getElem?_eq_getElem i.isLt]

/-- Joint law of the ordered worker streams. One permutation supplies
all ranks in a run, including those with no assigned rows. -/
theorem shared (d : Bool) (a : Rows) (fit : a.size < M) (w : ℕ) :
    pushforward (fun b => worker b (w := w)) (finish d ⟨1,a⟩) =
      pushforward (fun p => worker (arrange a p) (w := w)) (flat (Perm (Fin a.size))) := by
  rw [uniform_finish d a fit, uniformRows, pushforward_pushforward]

/-- Two workers replaying different permutations may both return row 0. -/
theorem independent_not_partition :
    worker #[0,1] (0 : Fin 2) 0 = worker #[1,0] (1 : Fin 2) 0 := by decide

end
end Kuno.Shuffle
