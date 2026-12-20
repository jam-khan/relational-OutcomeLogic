import Kuno.Logic.Compression
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Fintype

/-! A Floyd step adds a position and forgets which ticket produced it.
The inverse remembers a member of the answer. Algorithm R is the same
construction on the positions omitted by the reservoir. -/

namespace Kuno.Subset
open RelOL RelOL.Prob Logic Finset
open scoped ENNReal
noncomputable section

abbrev Space (n k : ℕ) := ↥((range n).powersetCard k)

/-- Each size-k subset of the first n positions gets one equally weighted ticket. -/
def uniformSet (n k : ℕ) := pushforward (fun s : Space n k => s.val) (flat (Space n k))

variable {i n k : ℕ}

theorem probability (le : k ≤ n) : Weight.IsProbability (uniformSet n k) := by
  let : Nonempty (Space n k) :=
    ⟨⟨range k, mem_powersetCard.mpr ⟨range_mono le, card_range _⟩⟩⟩
  rw [Weight.IsProbability, uniformSet, mass_pushforward]
  exact flat_prob

/-- Every in-range k-set has mass one over n choose k. -/
theorem point (n k : ℕ) (s : Finset ℕ) :
    uniformSet n k s = if s ⊆ range n ∧ s.card = k then (n.choose k : ℝ≥0∞)⁻¹ else 0 := by
  classical
  rw [uniformSet, pushforward, Weight.bind_apply]
  split
  · rename_i h
    let a : Space n k := ⟨s, mem_powersetCard.mpr h⟩
    rw [tsum_eq_single a]
    · simp [a, flat, Space, Fintype.card_coe]
    · intro t ne
      have diff : s ≠ t.val := fun eq => ne (Subtype.ext eq.symm)
      simp [diff]
  · rename_i h
    have diff (t : Space n k) : s ≠ t.val := by
      rintro rfl
      exact h (mem_powersetCard.mp t.property)
    simp [diff]

def addOne (i : ℕ) (s : Finset ℕ) (x : ℕ) :=
  insert (if x ∈ s then i else x) s

def replaceOne (i : ℕ) (s : Finset ℕ) (x : ℕ) :=
  if x ∈ s then insert i (s.erase x) else s

private theorem valid (s : Space i k) : s.val ⊆ range i ∧ s.val.card = k :=
  mem_powersetCard.mp s.property

private theorem outside (s : Space i k) : i ∉ s.val :=
  fun h => (Nat.lt_irrefl _) (mem_range.mp ((valid s).1 h))

private abbrev Marked (i k : ℕ) := Σ t : Space (i+1) (k+1), ↥t.val

private def mark (z : Space i k × Fin (i + 1)) : Marked i k := by
  obtain ⟨s,x⟩ := z
  have fresh : (if x.val ∈ s.val then i else x.val) ∉ s.val := by
    split
    · exact outside s
    · assumption
  refine ⟨⟨addOne i s x, mem_powersetCard.mpr ⟨?_, ?_⟩⟩, ⟨x.val, ?_⟩⟩
  · apply insert_subset
    · split <;> simp [x.isLt]
    · exact (valid s).1.trans (range_mono (Nat.le_succ i))
  · rw [addOne, card_insert_of_notMem fresh, (valid s).2]
  · simp only [addOne, mem_insert]
    split <;> simp_all

private def unmark (z : Marked i k) : Space i k × Fin (i + 1) := by
  obtain ⟨t,x⟩ := z
  let j := if i ∈ t.val then i else x.val
  have hj : j ∈ t.val := by unfold j; split <;> first | assumption | exact x.property
  refine ⟨⟨t.val.erase j, mem_powersetCard.mpr ⟨?_, ?_⟩⟩,
    ⟨x.val, mem_range.mp ((valid t).1 x.property)⟩⟩
  · intro a ha
    obtain ⟨ne,mem⟩ := mem_erase.mp ha
    have := mem_range.mp ((valid t).1 mem)
    apply mem_range.mpr
    unfold j at ne
    split at ne
    · omega
    · have : a ≠ i := by rintro rfl; contradiction
      omega
  · rw [card_erase_of_mem hj, (valid t).2, Nat.add_sub_cancel]

private theorem marked_ext (u v : Marked i k) (h : u.1.val = v.1.val)
    (e : u.2.val = v.2.val) : u = v := by
  obtain ⟨t,x⟩ := u
  obtain ⟨s,y⟩ := v
  obtain rfl : t = s := Subtype.ext h
  obtain rfl : x = y := Subtype.ext e
  rfl

private def markEquiv (i k : ℕ) : Space i k × Fin (i + 1) ≃ Marked i k where
  toFun := mark
  invFun := unmark
  left_inv := by
    rintro ⟨s,x⟩
    refine Prod.ext (Subtype.ext ?_) rfl
    change (addOne i s x).erase (if i ∈ addOne i s x then i else x.val) = s.val
    by_cases h : x.val ∈ s.val
    · simp [addOne, h, outside s]
    · by_cases eq : i = x.val <;> simp [addOne, h, outside s, eq]
  right_inv := by
    rintro ⟨t,x⟩
    refine marked_ext _ _ ?_ rfl
    change addOne i (t.val.erase (if i ∈ t.val then i else x.val)) x.val = t.val
    by_cases h : i ∈ t.val
    · by_cases eq : x.val = i <;> simp [addOne, h, eq, x.property]
    · simp [addOne, h, x.property]

/-- Keep the marked member as a finite coordinate of fixed size. -/
def floydEquiv (i k : ℕ) : Space i k × Fin (i + 1) ≃ Space (i+1) (k+1) × Fin (k+1) :=
  (markEquiv i k).trans
    ((Equiv.sigmaCongrRight (β₁ := fun t : Space (i+1) (k+1) => ↥t.val)
      (fun t => (t.val.orderIsoOfFin (valid t).2).toEquiv.symm)).trans
        (Equiv.sigmaEquivProd _ _))

/-- Floyd's joint input is a uniform subset and an independent ticket.
The discarded coordinate picks a member of the new subset. -/
theorem floydTickets (i k : ℕ) :
    Draws (fun z : Space i k × Fin (i + 1) => addOne i z.1 z.2)
      (fun t : Space (i+1) (k+1) => t.val) := by
  exact Draws.of_equiv (floydEquiv i k) (fun _ => rfl)

def excluded (i : ℕ) (s : Finset ℕ) := range i \ s

theorem excluded_twice {s : Finset ℕ} (h : s ⊆ range i) : excluded i (excluded i s) = s := by
  ext x
  simp only [excluded, mem_sdiff]
  have : x ∈ s → x ∈ range i := fun hx => h hx
  tauto

private def flip {m : ℕ} (h : i - k = m) (s : Space i k) : Space i m :=
  ⟨excluded i s, mem_powersetCard.mpr ⟨sdiff_subset,
    by rw [excluded, card_sdiff_of_subset (valid s).1, card_range, (valid s).2, h]⟩⟩

/-- Complementing is a bijection even at either endpoint. -/
def complementEquiv (le : k ≤ i) : Space i k ≃ Space i (i-k) :=
  ⟨flip rfl, flip (by omega), fun s => Subtype.ext (excluded_twice (valid s).1),
    fun t => Subtype.ext (excluded_twice (valid t).1)⟩

/-- Complementing the uniform ticket preserves the distribution on the dual space. -/
theorem complementTickets (le : k ≤ i) :
    Draws (fun s : Space i k => excluded i s.val)
      (fun t : Space i (i-k) => t.val) := by
  exact Draws.of_equiv ((complementEquiv le).trans (Equiv.prodPUnit _).symm) (fun _ => rfl)

theorem complementLaw (le : k ≤ i) :
    pushforward (excluded i) (uniformSet i k) = uniformSet i (i-k) := by
  rw [uniformSet, pushforward_pushforward]
  exact (complementTickets le).sound

private theorem complementary (s : Space i k) (x : Fin (i + 1)) :
    replaceOne i (excluded i s.val) x = excluded (i+1) (addOne i s.val x) := by
  have hn := outside s
  have lt := x.isLt
  ext y
  simp only [replaceOne, addOne, excluded, mem_sdiff, mem_range, mem_insert]
  split_ifs <;> simp only [mem_insert, mem_erase, mem_sdiff, mem_range] <;> grind

variable {X : Type}

/-- One step, including collisions, through any continuation on sets. -/
theorem grow (i k : ℕ) (f : Finset ℕ → Weight X) :
    Weight.bind (uniformSet i k) (fun s =>
      Weight.bind (flat (Fin (i + 1))) fun x => f (addOne i s x)) =
    Weight.bind (uniformSet (i+1) (k+1)) f := by
  have h := congrArg (fun μ => Weight.bind μ f) (floydTickets i k).sound
  simpa only [uniformSet, bind_pushforward, flat_product] using h

/-- Distribution identities used by both recurrences. -/
structure SetLaws (X : Type) : Prop where
  grow : ∀ (i k : ℕ) (f : Finset ℕ → Weight X),
    Weight.bind (uniformSet i k) (fun s =>
      Weight.bind (flat (Fin (i + 1))) fun x => f (addOne i s x)) =
    Weight.bind (uniformSet (i+1) (k+1)) f
  complement : ∀ {i k : ℕ}, k ≤ i →
    pushforward (excluded i) (uniformSet i k) = uniformSet i (i-k)

theorem setLaws : SetLaws X := ⟨grow, complementLaw⟩

/-- A reservoir replaces a chosen member precisely when the dual Floyd
step adds that member to the omitted set. -/
theorem SetLaws.retain (laws : SetLaws X) (le : k ≤ i) (f : Finset ℕ → Weight X) :
    Weight.bind (uniformSet i k) (fun s =>
      Weight.bind (flat (Fin (i + 1))) fun x => f (replaceOne i s x)) =
    Weight.bind (uniformSet (i+1) k) f := by
  have before := laws.complement (show i-k ≤ i by omega)
  have after := laws.complement (show i-k+1 ≤ i+1 by omega)
  rw [show i - (i-k) = k by omega] at before
  rw [show i+1 - (i-k+1) = k by omega] at after
  rw [← before, ← after, bind_pushforward, bind_pushforward,
    ← laws.grow i (i-k) (fun t => f (excluded (i+1) t)), uniformSet, bind_pushforward,
    bind_pushforward]
  apply congrArg (Weight.bind _)
  funext s
  simp only [complementary]

/-- One reservoir step preserves uniformity under a continuation on sets. -/
theorem retain (le : k ≤ i) (f : Finset ℕ → Weight X) :
    Weight.bind (uniformSet i k) (fun s =>
      Weight.bind (flat (Fin (i + 1))) fun x => f (replaceOne i s x)) =
    Weight.bind (uniformSet (i+1) k) f :=
  setLaws.retain le f

end
end Kuno.Subset
