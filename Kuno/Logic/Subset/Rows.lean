import Kuno.Lang.Subset
import Kuno.Logic.Subset

/-! Relabel the reservoir's physical slots by the positions they contain.
The continuation observes only the selected set. -/

namespace Kuno.Subset
open RelOL RelOL.Prob Logic Finset
noncomputable section

structure Valid (s : Stage) : Prop where
  unique : s.a.Nodup
  small : ∀ x ∈ s.a, x < s.i

variable {s : Stage} {f : Bool} {j : ℕ}

theorem init_valid (f : Bool) (n k : ℕ) : Valid (initial f n k) := by
  cases f <;> constructor <;> simp [initial, List.nodup_range]

private theorem overwritten (ok : Valid s) (h : j < s.a.length) :
    (s.a.set j s.i).toFinset = insert s.i (s.a.toFinset.erase s.a[j]) := by
  ext x
  simp only [mem_insert, mem_erase, List.mem_toFinset, List.mem_iff_getElem]
  constructor
  · rintro ⟨i,hi,rfl⟩
    by_cases e : j = i
    · subst i; exact .inl (List.getElem_set_self hi)
    · rw [List.getElem_set_ne e hi]
      refine .inr ⟨?_,i,by simpa using hi,rfl⟩
      intro eq
      exact e (congrArg Fin.val (ok.unique.get_inj_iff.mp
        (show s.a.get ⟨j,h⟩ = s.a.get ⟨i,by simpa using hi⟩ from eq.symm)))
  · rintro (rfl | ⟨ne,i,hi,rfl⟩)
    · exact ⟨j,by simpa,List.getElem_set_self _⟩
    have e : j ≠ i := by rintro rfl; exact ne rfl
    exact ⟨i,by simpa,List.getElem_set_ne e _⟩

theorem Valid.next (ok : Valid s) (f : Bool) {x : ℕ} (h : x < s.i + 1) :
    Valid (update f s x) := by
  have fresh : s.i ∉ s.a := fun e => (Nat.lt_irrefl _) (ok.small _ e)
  cases f with
  | false =>
    constructor
    · change (s.a.set x s.i).Nodup
      by_cases lt : x < s.a.length
      · have card : (s.a.set x s.i).toFinset.card = (s.a.set x s.i).length := by
          rw [overwritten ok lt, card_insert_of_notMem (by simp [fresh]),
            card_erase_of_mem (by simp),
            List.toFinset_card_of_nodup ok.unique, List.length_set]
          omega
        exact (Multiset.toFinset_card_eq_card_iff_nodup
          (m := Multiset.ofList (s.a.set x s.i))).mp card
      · rw [List.set_eq_of_length_le (not_lt.mp lt)]
        exact ok.unique
    · intro y hy
      rcases List.mem_or_eq_of_mem_set hy with e | e
      · exact Nat.lt_succ_of_lt (ok.small y e)
      · exact e ▸ Nat.lt_succ_self _
  | true =>
    constructor
    · rw [update, ite_eq_left rfl, List.nodup_append]
      refine ⟨ok.unique, by simp, ?_⟩
      rintro y hy z mem rfl
      rw [List.mem_singleton] at mem
      split at mem <;> subst y <;> contradiction
    · intro y hy
      simp only [update, ite_eq_left, List.mem_append, List.mem_singleton] at hy
      change y < s.i + 1
      rcases hy with e | e
      · exact Nat.lt_succ_of_lt (ok.small _ e)
      · split at e <;> omega

/-- Slot j can be coupled to its current label. An out-of-range slot
corresponds to an unselected label and leaves the reservoir alone. -/
theorem slotTickets (ok : Valid s) :
    Draws (fun x : Fin (s.i + 1) => (update false s x).a.toFinset)
      (fun x : Fin (s.i + 1) => replaceOne s.i s.a.toFinset x) := by
  have sub : s.a.toFinset ⊆ range s.i := by
    intro x h
    exact mem_range.mpr (ok.small x (List.mem_toFinset.mp h))
  have le : s.a.length ≤ s.i := by
    simpa [List.toFinset_card_of_nodup ok.unique] using card_le_card sub
  let slot : Fin s.a.length → Fin (s.i + 1) := fun j => ⟨j,by omega⟩
  let label : Fin s.a.length → Fin (s.i + 1) := fun j =>
    ⟨s.a.get j, Nat.lt_succ_of_lt (ok.small _ (List.get_mem ..))⟩
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair slot label
    (fun _ _ h => Fin.ext (congrArg (@Fin.val (s.i+1)) h))
    (fun _ _ h => ok.unique.get_inj_iff.mp (congrArg Fin.val h))
  apply Draws.of_equiv (p.trans (Equiv.prodPUnit _).symm)
  intro x
  change (s.a.set x s.i).toFinset = replaceOne s.i s.a.toFinset (p x)
  by_cases lt : x.val < s.a.length
  · have hx : (p x).val = s.a[x.val] := congrArg Fin.val (hp ⟨x,lt⟩)
    rw [overwritten ok lt, hx, replaceOne,
      ite_eq_left (List.mem_toFinset.mpr (List.getElem_mem lt))]
  · have miss : (p x).val ∉ s.a := by
      intro mem
      obtain ⟨j,hj⟩ := List.mem_iff_get.mp mem
      have eq := p.injective ((hp j).trans (Fin.ext hj))
      exact lt (eq ▸ j.isLt : x.val < s.a.length)
    rw [List.set_eq_of_length_le (not_lt.mp lt), replaceOne, ite_eq_right (by simpa)]
def choose (f : Bool) := if f then addOne else replaceOne

theorem updateTickets (ok : Valid s) (f : Bool) :
    Draws (fun x : Fin (s.i + 1) => (update f s x).a.toFinset)
      (fun x : Fin (s.i + 1) => choose f s.i s.a.toFinset x) := by
  cases f
  · exact slotTickets ok
  · apply Draws.of_equiv (Equiv.prodPUnit (Fin (s.i + 1))).symm
    intro x
    change (s.a ++ [_]).toFinset = addOne s.i s.a.toFinset x
    ext y
    simp [addOne, or_comm]

/-- Remaining steps on the set observation. The argument i is the number
of positions eligible before the next draw. -/
def ideal (f : Bool) : ℕ → ℕ → Finset ℕ → Weight (Finset ℕ)
  | _, 0, t => Weight.pure t
  | i, r+1, t => Weight.bind (flat (Fin (i+1))) fun x => ideal f (i+1) r (choose f i t x)

theorem propagate (f : Bool) (i k r : ℕ) (le : k ≤ i) :
    Weight.bind (uniformSet i k) (ideal f i r) =
      uniformSet (i+r) (if f then k+r else k) := by
  induction r generalizing i k with
  | zero =>
    simp only [show ideal f i 0 = Weight.pure from rfl, Weight.bind_pure, Nat.add_zero, ite_self]
  | succ r ih =>
    cases f
    · simp only [ideal, choose, Bool.false_eq_true, ite_false, retain le, ih (i+1) k (by omega)]
      rw [show i+1+r = i+(r+1) by omega]
    · simp only [ideal, choose, ite_true, grow, ih (i+1) (k+1) (by omega)]
      rw [show i+1+r = i+(r+1) by omega, show k+1+r = k+(r+1) by omega]

theorem empty (n : ℕ) : uniformSet n 0 = Weight.pure ∅ := by
  let : Nonempty (Space n 0) := ⟨⟨∅, by simp⟩⟩
  have eq (s : Space n 0) : s.val = ∅ := card_eq_zero.mp (mem_powersetCard.mp s.property).2
  simp only [uniformSet, pushforward, eq]
  exact Weight.bind_const_of_isProbability _ flat_prob _

theorem full (n : ℕ) : uniformSet n n = Weight.pure (range n) := by
  have h := complementLaw (Nat.zero_le n)
  rw [empty, pushforward_pure, Nat.sub_zero, excluded, sdiff_empty] at h
  exact h.symm

/-- Different numbers of draws and different initial arrays yield the
same law for every valid sample size. -/
theorem ideal_uniform (f : Bool) {n k : ℕ} (le : k ≤ n) :
    let s := initial f n k
    ideal f s.i (n-s.i) s.a.toFinset = uniformSet n k := by
  cases f
  · have h := propagate false k k (n-k) le_rfl
    rw [full, Weight.pure_bind, Nat.add_sub_of_le le] at h
    have hr : (List.range k).toFinset = range k := by ext; simp
    simpa [initial, hr] using h
  · have h := propagate true (n-k) 0 k (Nat.zero_le _)
    rw [empty, Weight.pure_bind, Nat.sub_add_cancel le] at h
    simpa [initial, Nat.sub_sub_self le] using h

/-- Order is observable. A reservoir can output [2,1] with probability
one third. Neither of the two Floyd tickets can put 2 in the first slot. -/
theorem order_distinguishes :
    (update false (initial false 3 2) 0).a = [2,1] ∧
    ∀ (x : Fin 2) (y : Fin 3),
      (update true (update true (initial true 3 2) x) y).a ≠ [2,1] := by decide

end
end Kuno.Subset
