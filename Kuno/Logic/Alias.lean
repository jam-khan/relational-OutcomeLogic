import Kuno.Logic.Compression
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Exact alias tables

Each row starts with n times its original weight. Closing one column removes
exactly one total from the work lists while preserving each label's budget.
All arithmetic in the construction is on natural numbers.
-/

namespace Kuno.Alias
open Logic RelOL RelOL.Prob
open scoped ENNReal

structure Column (n : ℕ) where
  cut : ℕ
  lo : Fin n
  hi : Fin n
  deriving Repr, DecidableEq

variable {n w : ℕ}
private abbrev Item (n : ℕ) := Fin n × ℕ
private def full (x : Item n) : Column n := ⟨x.2, x.1, x.1⟩
private def rest (w : ℕ) (x y : Item n) : Item n := (y.1, y.2 - (w - x.2))

private def fill (w : ℕ) : ℕ → List (Item n) → List (Item n) → List (Column n)
  | 0, _, _ => []
  | _+1, [], ys => ys.map full
  | _+1, xs, [] => xs.map full
  | fuel+1, x::xs, y::ys =>
    let z := rest w x y
    ⟨x.2, x.1, y.1⟩ :: (if z.2 < w then fill w fuel (z::xs) ys else fill w fuel xs (z::ys))

private def initial (ws : List ℕ) : List (Item ws.length) :=
  let a := ws.toArray
  let n := ws.length
  List.ofFn fun i => (i, a[i.val]'(by simp [a]) * n)

def build (ws : List ℕ) : List (Column ws.length) :=
  let xs := initial ws
  let w := ws.sum
  fill w (ws.length + 1) (xs.filter fun x => x.2 < w)
    (xs.filter fun x => !(decide (x.2 < w)))

private def mass (i : ℕ) (x : Item n) := if x.1.val = i then x.2 else 0
def portion (w i : ℕ) (c : Column n) :=
  (if c.lo.val = i then c.cut else 0) + (if c.hi.val = i then w - c.cut else 0)

private theorem tight {α : Type} {f g : α → ℕ} {xs : List α}
    (le : ∀ x ∈ xs, f x ≤ g x) (eq : (xs.map f).sum = (xs.map g).sum) :
    ∀ x ∈ xs, f x = g x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.forall_mem_cons, List.map_cons, List.sum_cons] at *
    have := List.sum_le_sum le.2
    exact ⟨by omega, ih le.2 (by omega)⟩

private structure Valid (w : ℕ) (xs ys : List (Item n)) (cs : List (Column n)) : Prop where
  size : cs.length = xs.length + ys.length
  fits : ∀ c ∈ cs, c.cut ≤ w
  counts : ∀ i, (cs.map (portion w i)).sum =
    (xs.map (mass i)).sum + (ys.map (mass i)).sum

private theorem close (xs : List (Item n)) (all : ∀ x ∈ xs, x.2 = w) :
    Valid w xs [] (xs.map full) ∧ Valid w [] xs (xs.map full) := by
  have fits : ∀ c ∈ xs.map full, c.cut ≤ w := by
    simpa [full] using fun x hx => (all x hx).le
  have counts (i : ℕ) : ((xs.map full).map (portion w i)).sum = (xs.map (mass i)).sum := by
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro x hx
    simp [portion, full, mass, all x hx]
  constructor <;> exact ⟨by simp, fits, by simpa using counts⟩

private theorem valid (fuel : ℕ) (xs ys : List (Item n))
    (room : xs.length + ys.length < fuel)
    (small : ∀ x ∈ xs, x.2 ≤ w) (big : ∀ x ∈ ys, w ≤ x.2)
    (total : (xs.map Prod.snd).sum + (ys.map Prod.snd).sum = (xs.length + ys.length) * w) :
    Valid w xs ys (fill w fuel xs ys) := by
  induction fuel generalizing xs ys with
  | zero => omega
  | succ k ih =>
    cases xs with
    | nil =>
      simp only [fill]
      exact (close ys (fun y hy => (tight (f := fun _ => w) (g := Prod.snd) big
        (by simpa using total.symm) y hy).symm)).2
    | cons x xs =>
      cases ys with
      | nil =>
        simp only [fill]
        exact (close _ (tight (g := fun _ => w) (f := Prod.snd) small
          (by simpa [Nat.add_mul, Nat.add_comm] using total))).1
      | cons y ys =>
        simp only [List.forall_mem_cons, List.length_cons, List.map_cons, List.sum_cons] at *
        let z := rest w x y
        have loss : z.2 + (w - x.2) = y.2 :=
          Nat.sub_add_cancel ((Nat.sub_le _ _).trans big.1)
        have eq : z.2 + (xs.map Prod.snd).sum + (ys.map Prod.snd).sum =
            (xs.length + ys.length + 1) * w := by
          simp only [Nat.add_mul, one_mul] at total ⊢
          omega
        have step {as bs : List (Item n)} {cs : List (Column n)} (tail : Valid w as bs cs)
            (len : as.length + bs.length = xs.length + ys.length + 1)
            (cnt : ∀ i, (as.map (mass i)).sum + (bs.map (mass i)).sum =
              mass i z + (xs.map (mass i)).sum + (ys.map (mass i)).sum) :
            Valid w (x::xs) (y::ys) (⟨x.2, x.1, y.1⟩ :: cs) := by
          refine ⟨by simp only [List.length_cons, tail.size, len]; omega,
            List.forall_mem_cons.mpr ⟨small.1, tail.fits⟩, fun i => ?_⟩
          simp only [List.map_cons, List.sum_cons, tail.counts, cnt, portion, mass]
          have same : z.1 = y.1 := rfl
          rw [same]
          split_ifs <;> omega
        rw [fill]
        change Valid _ _ _ (_ :: (if z.2 < w then _ else _))
        split
        · rename_i h
          apply step (ih (z::xs) ys (by simp; omega)
            (List.forall_mem_cons.mpr ⟨h.le, small.2⟩) big.2
            (by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using eq))
          · simp; omega
          · simp
        · rename_i h
          apply step (ih xs (z::ys) (by simp; omega) small.2
            (List.forall_mem_cons.mpr ⟨le_of_not_gt h, big.2⟩)
            (by simp only [List.map_cons, List.sum_cons, List.length_cons, ← Nat.add_assoc]; omega))
          · simp [Nat.add_assoc]
          · intro i; simp only [List.map_cons, List.sum_cons]; omega

private theorem built (ws : List ℕ) :
    (build ws).length = ws.length ∧ (∀ c ∈ build ws, c.cut ≤ ws.sum) ∧
    ∀ i, ((build ws).map (portion ws.sum i)).sum = (ws[i]?.getD 0) * ws.length := by
  let small (x : Item ws.length) := decide (x.2 < ws.sum)
  let xs := (initial ws).filter small
  let ys := (initial ws).filter fun x => !(small x)
  have perm : (xs ++ ys).Perm (initial ws) := List.filter_append_perm small _
  have len : xs.length + ys.length = ws.length := by
    simpa only [List.length_append, initial, List.length_ofFn] using perm.length_eq
  have total : (xs.map Prod.snd).sum + (ys.map Prod.snd).sum =
      (xs.length + ys.length) * ws.sum := by
    rw [← List.sum_append, ← List.map_append, (perm.map Prod.snd).sum_eq, len]
    simp only [initial, List.getElem_toArray, List.map_ofFn, Function.comp_def,
      List.sum_ofFn, ← Finset.sum_mul]
    rw [← List.sum_ofFn, List.ofFn_getElem, Nat.mul_comm]
  have ok : Valid ws.sum xs ys (build ws) := valid _ _ _ (by omega)
    (fun x hx => (of_decide_eq_true (List.mem_filter.mp hx).2).le)
    (fun x hx => by simpa [small] using (List.mem_filter.mp hx).2) total
  refine ⟨ok.size.trans len, ok.fits, fun i => ?_⟩
  rw [ok.counts, ← List.sum_append, ← List.map_append, (perm.map (mass i)).sum_eq]
  simp only [initial, List.getElem_toArray, List.map_ofFn, List.sum_ofFn, Function.comp_apply, mass]
  by_cases h : i < ws.length
  · have eq (j : Fin ws.length) : j.val = i ↔ j = ⟨i,h⟩ := by simp [Fin.ext_iff]
    simp [eq, h]
  · have ne (j : Fin ws.length) : j.val ≠ i := fun e => h (e ▸ j.isLt)
    simp [ne, List.getElem?_eq_none (le_of_not_gt h)]

theorem length (ws : List ℕ) : (build ws).length = ws.length := (built ws).1
theorem fits (ws : List ℕ) : ∀ c ∈ build ws, c.cut ≤ ws.sum := (built ws).2.1

def Column.choose (c : Column n) (r : ℕ) := if r < c.cut then c.lo.val else c.hi.val

def pick (cs : List (Column n)) (ticket : ℕ) : ℕ :=
  (cs[ticket % cs.length]?.map fun c => c.choose (ticket / cs.length)).getD 0

private theorem count (c : Column n) (i : ℕ) (h : c.cut ≤ w) :
    (∑ r : Fin w, if c.choose r.val = i then 1 else 0 : ℕ) = portion w i c := by
  rw [Fin.sum_univ_eq_sum_range (fun r => if c.choose r = i then 1 else 0)]
  conv_lhs => arg 1; arg 1; rw [← Nat.add_sub_of_le h]
  rw [Finset.sum_range_add]
  have first : (∑ r ∈ Finset.range c.cut, if c.choose r = i then 1 else 0 : ℕ) =
      ∑ _ ∈ Finset.range c.cut, (if c.lo.val = i then 1 else 0 : ℕ) :=
    Finset.sum_congr rfl fun r hr => by simp [Column.choose, Finset.mem_range.mp hr]
  rw [first]
  simp [Column.choose, portion]

theorem point {A : Type} [Fintype A] (f : A → ℕ) (i : ℕ) :
    pushforward f (flat A) i =
      (↑(∑ a, if f a = i then 1 else 0 : ℕ) : ℝ≥0∞) / Fintype.card A := by
  rw [pushforward, Weight.bind_apply, tsum_fintype, div_eq_mul_inv, Nat.cast_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : f a = i <;> simp [flat, Weight.pure_apply, h, Ne.symm]

theorem law (ws : List ℕ) (pos : 0 < ws.length) (i : ℕ) :
    pushforward (fun r : Fin (ws.sum * ws.length) => pick (build ws) r) (flat _) i =
      (↑(ws[i]?.getD 0) : ℝ≥0∞) / ws.sum := by
  let f (z : Fin ws.sum × Fin ws.length) :=
    ((build ws).get ⟨z.2, by rw [length]; exact z.2.isLt⟩).choose z.1
  have split : Draws (fun r : Fin (ws.sum * ws.length) => pick (build ws) r) f := by
    refine Draws.of_equiv (finProdFinEquiv.symm.trans (Equiv.prodPUnit _).symm) (fun r => ?_)
    have lt := Nat.mod_lt r.val pos
    simp [pick, length, lt]
    rfl
  rw [split.sound, point, Fintype.sum_prod_type, Finset.sum_comm]
  have counts (cs : List (Column ws.length)) (len : cs.length = ws.length)
      (ok : ∀ c ∈ cs, c.cut ≤ ws.sum) :
      (∑ j : Fin ws.length, ∑ r : Fin ws.sum,
        if (cs.get ⟨j, by omega⟩).choose r = i then 1 else 0 : ℕ) =
        (cs.map (portion ws.sum i)).sum := by
    conv_rhs => rw [← List.ofFn_get cs, List.map_ofFn, List.sum_ofFn]
    refine Fintype.sum_equiv (finCongr len.symm) _ _ fun j => ?_
    exact count _ i (ok _ (List.get_mem ..))
  rw [counts (build ws) (length ws) (fits ws), (built ws).2.2 i, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Nat.cast_mul, Nat.cast_mul]
  exact ENNReal.mul_div_mul_right _ _ (by exact_mod_cast pos.ne') (by simp)

end Kuno.Alias
