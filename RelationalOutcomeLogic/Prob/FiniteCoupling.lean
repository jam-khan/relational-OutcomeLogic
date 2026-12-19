import RelationalOutcomeLogic.Prob.Assertions

/-!
# Finite coupling and complete mass-deficit certificates

Hall's inequalities in both directions characterize couplings on a finite graph.
Delete one edge and reserve just enough mass on it to repair every newly exposed
deficit. Union, intersection and difference of cuts show that this amount fits
every cut facing the other way. Edges between two infinite weights are handled
together, so cancellation is only used for finite amounts.

Restricting the graph to the two supports also covers finite-support weights
on infinite state spaces, even when a state has infinitely many neighbors.
-/

open scoped ENNReal
noncomputable section

universe u

namespace RelOL.Prob
open Weight (eventMass)

variable {α β : Type u} {R S : α → β → Prop} {μ : Weight α} {ν : Weight β}
  {a : α} {b : β}

/-- Hall's inequalities for finite events. The right event may contain any
superset of the neighbors of the left event. -/
def Hall (R : α → β → Prop) (μ : Weight α) (ν : Weight β) : Prop :=
  ∀ A B, (∀ i ∈ A, ∀ j, R i j → j ∈ B) → eventMass μ A ≤ eventMass ν B

/-- A failed Hall inequality is exactly the data of a mass-deficit certificate. -/
theorem not_hall_iff : ¬ Hall R μ ν ↔ Nonempty (MassDeficitCert R μ ν) := by
  unfold Hall
  push Not
  exact ⟨fun ⟨A, B, h, lt⟩ => ⟨⟨A, B, h, lt⟩⟩, fun ⟨c⟩ => ⟨_, _, c.cover, c.deficit⟩⟩

namespace Hall

private def Covers (S : α → β → Prop) (A : Finset α) (B : Finset β) :=
  ∀ i ∈ A, ∀ j, S i j → j ∈ B

private def gap (S : α → β → Prop) (μ : Weight α) (ν : Weight β) : ℝ≥0∞ :=
  ⨆ (A : Finset α) (B : Finset β) (_ : Covers S A B), eventMass μ A - eventMass ν B

private theorem le_gap {A : Finset α} {B : Finset β} (c : Covers S A B) :
    eventMass μ A ≤ eventMass ν B + gap S μ ν := by
  rw [add_comm, ← tsub_le_iff_right]
  exact le_iSup_of_le A (le_iSup_of_le B (le_iSup_of_le c le_rfl))

private theorem add_gap_le {x y : ℝ≥0∞} (h : x ≤ y)
    (cross : ∀ A B, Covers S A B → eventMass μ A + x ≤ eventMass ν B + y) :
    x + gap S μ ν ≤ y := by
  by_cases hy : y = ⊤
  · simp [hy]
  have hx := ne_top_of_le_ne_top hy h
  have bound : gap S μ ν ≤ y - x := by
    refine iSup_le fun A => iSup_le fun B => iSup_le fun c => ?_
    rw [tsub_le_iff_right, ← ENNReal.add_le_add_iff_right hx]
    rw [add_right_comm (y - x), tsub_add_cancel_of_le h, add_comm y]
    exact cross A B c
  exact (add_le_add le_rfl bound).trans (add_tsub_cancel_of_le h).le

private def Deletes (R S : α → β → Prop) (a : α) (b : β) :=
  ∀ i j, R i j → S i j ∨ i = a ∧ j = b

private theorem Deletes.swap (del : Deletes R S a b) : Deletes (flip R) (flip S) b a :=
  fun j i h => (del i j h).imp_right And.symm

private theorem Deletes.restore (del : Deletes R S a b) {A : Finset α} {B : Finset β}
    (c : Covers S A B) (h : a ∈ A → b ∈ B) : Covers R A B := by
  intro i hi j hij
  rcases del i j hij with hs | ⟨rfl, rfl⟩
  · exact c i hi j hs
  · exact h hi

private theorem mass_partition [DecidableEq α] (μ : Weight α) (A B : Finset α) :
    eventMass μ (A ∩ B) + eventMass μ (A \ B) = eventMass μ A :=
  Finset.sum_inter_add_sum_sdiff A B μ

-- For an opposite cut, the two differences are still cuts in the original graph.
private theorem diff_cover [DecidableEq α] [DecidableEq β]
    (del : Deletes R S a b) {U W : Finset α} {V T : Finset β}
    (c : Covers S U V) (d : Covers (flip S) T W) (h : a ∉ U ∨ a ∈ W) :
    Covers R (U \ W) (V \ T) := by
  intro i hi j hij
  obtain ⟨iu, iw⟩ := Finset.mem_sdiff.mp hi
  have ij := (del i j hij).resolve_right (by
    rintro ⟨rfl, rfl⟩
    exact h.elim (· iu) iw)
  exact Finset.mem_sdiff.mpr ⟨c i iu j ij, fun jt => iw (d j jt i ij)⟩

private def reserve (S : α → β → Prop) (μ : Weight α) (ν : Weight β) :=
  max (gap S μ ν) (gap (flip S) ν μ)

private theorem reserve_swap : reserve (flip S) ν μ = reserve S μ ν :=
  max_comm _ _

-- A cut with a outside and b inside can afford the entire reserve.
private theorem budget (f : Hall R μ ν) (r : Hall (flip R) ν μ)
    (del : Deletes R S a b) {U : Finset α} {V : Finset β}
    (c : Covers S U V) (hu : a ∉ U) (hv : b ∈ V) :
    eventMass μ U + reserve S μ ν ≤ eventMass ν V := by
  classical
  have h := f U V (del.restore c (fun _ => hv))
  unfold reserve
  rw [add_max]
  refine max_le (add_gap_le h ?_) (add_gap_le h ?_)
  · intro A B d
    have cup : Covers S (A ∪ U) (B ∪ V) := by
      intro i hi j hij
      exact Finset.mem_union.mpr ((Finset.mem_union.mp hi).imp
        (fun ha => d i ha j hij) (fun u => c i u j hij))
    have cap : Covers S (A ∩ U) (B ∩ V) := by
      intro i hi j hij
      obtain ⟨ha, u⟩ := Finset.mem_inter.mp hi
      exact Finset.mem_inter.mpr ⟨d i ha j hij, c i u j hij⟩
    have h₁ := f _ _ (del.restore cup (fun _ => Finset.mem_union_right _ hv))
    have h₂ := f _ _ (del.restore cap (fun ha => (hu (Finset.mem_inter.mp ha).2).elim))
    have both := add_le_add h₁ h₂
    unfold eventMass at both
    rw [Finset.sum_union_inter, Finset.sum_union_inter] at both
    exact both
  · intro T W d
    have h₁ := r _ _ (diff_cover del.swap d c (.inr hv))
    have h₂ := f _ _ (diff_cover del c d (.inl hu))
    calc
      _ = (eventMass ν (T ∩ V) + eventMass μ (U ∩ W)) +
          (eventMass ν (T \ V) + eventMass μ (U \ W)) := by
            rw [add_add_add_comm, mass_partition, mass_partition]
      _ ≤ _ := add_le_add le_rfl (add_le_add h₁ h₂)
      _ = _ := by
        rw [Finset.inter_comm T V, Finset.inter_comm U W, add_comm (eventMass ν (V ∩ T)),
          add_add_add_comm, mass_partition, mass_partition]

private theorem reserve_le (f : Hall R μ ν) (r : Hall (flip R) ν μ)
    (del : Deletes R S a b) : reserve S μ ν ≤ ν b := by
  have h := budget f r del (U := ∅) (V := {b}) (by simp [Covers]) (by simp) (by simp)
  simpa [eventMass] using h

private theorem restore {t : ℝ≥0∞} (h : t ≤ μ a) :
    (μ - t • Weight.pure a) + t • Weight.pure a = μ := by
  classical
  funext i
  apply tsub_add_cancel_of_le
  by_cases hi : i = a <;> simp [Weight.pure_apply, hi, h]

private theorem split_mass {t : ℝ≥0∞} (h : t ≤ μ a) (A : Finset α) [Decidable (a ∈ A)] :
    eventMass μ A = eventMass (μ - t • Weight.pure a) A + if a ∈ A then t else 0 := by
  classical
  calc
    _ = eventMass ((μ - t • Weight.pure a) + t • Weight.pure a) A := by rw [restore h]
    _ = _ := by
      rw [Weight.eventMass_add]
      congr 1
      simp [eventMass, Weight.pure_apply, mul_ite, Finset.sum_ite_eq']

private theorem residual (f : Hall R μ ν) (r : Hall (flip R) ν μ)
    (del : Deletes R S a b) (fin : reserve S μ ν ≠ ⊤) :
    Hall S (μ - reserve S μ ν • Weight.pure a) (ν - reserve S μ ν • Weight.pure b) := by
  classical
  have ha := reserve_le r f del.swap
  rw [reserve_swap] at ha
  have hb := reserve_le f r del
  intro A B c
  by_cases ia : a ∈ A
  · apply (ENNReal.add_le_add_iff_right fin).mp
    by_cases ib : b ∈ B
    · have h := f A B (del.restore c (fun _ => ib))
      rw [split_mass ha A, split_mass hb B, ite_eq_left ia, ite_eq_left ib] at h
      exact h
    · have h := (le_gap (μ := μ) (ν := ν) c).trans
        (add_le_add le_rfl (le_max_left _ (gap (flip S) ν μ)))
      rw [split_mass ha A, split_mass hb B, ite_eq_left ia, ite_eq_right ib, add_zero] at h
      exact h
  · by_cases ib : b ∈ B
    · have h := budget f r del c ia ib
      rw [split_mass ha A, split_mass hb B, ite_eq_right ia, ite_eq_left ib, add_zero] at h
      exact (ENNReal.add_le_add_iff_right fin).mp h
    · have h := f A B (del.restore c (fun i => (ia i).elim))
      rw [split_mass ha A, split_mass hb B, ite_eq_right ia, ite_eq_right ib,
        add_zero, add_zero] at h
      exact h

open Classical in
private theorem incident (f : Hall R μ ν) (inf : ∀ i j, R i j → μ i = ⊤) (i : α) :
    (∑' j, if R i j then (⊤ : ℝ≥0∞) else 0) = μ i := by
  by_cases h : ∃ j, R i j
  · obtain ⟨j, ij⟩ := h
    rw [inf i j ij]
    exact tsum_eq_top_of_eq_top ⟨j, ite_eq_left ij⟩
  · have zero := f {i} ∅ (by simpa using h)
    simp [eventMass] at zero
    simp [zero, show ∀ j, ¬ R i j from not_exists.mp h]

private theorem of_infinite (f : Hall R μ ν) (r : Hall (flip R) ν μ)
    (inf : ∀ i j, R i j → μ i = ⊤ ∧ ν j = ⊤) : Coupled R μ ν := by
  classical
  refine ⟨fun p => if R p.1 p.2 then ⊤ else 0, ?_, ?_, ?_⟩
  · funext i
    rw [margL, Algebra.ennreal_sum_eq_tsum]
    exact incident f (fun a b h => (inf a b h).1) i
  · funext j
    rw [margR, Algebra.ennreal_sum_eq_tsum]
    exact incident r (fun b a h => (inf a b h).2) j
  · intro i j h
    exact of_not_not fun n => h (ite_eq_right n)

private theorem of_edges (E : Finset (α × β))
    (f : Hall (fun i j => (i, j) ∈ E) μ ν)
    (r : Hall (flip (fun i j => (i, j) ∈ E)) ν μ) :
    Coupled (fun i j => (i, j) ∈ E) μ ν := by
  classical
  induction E using Finset.strongInductionOn generalizing μ ν with
  | _ E ih =>
    by_cases h : ∃ i j, (i, j) ∈ E ∧ (μ i ≠ ⊤ ∨ ν j ≠ ⊤)
    · obtain ⟨i, j, ij, finite⟩ := h
      let S := fun a b => (a, b) ∈ E.erase (i, j)
      have del : Deletes (fun a b => (a, b) ∈ E) S i j := by
        intro a b hab
        by_cases eq : (a, b) = (i, j)
        · exact .inr (Prod.mk.inj eq)
        · exact .inl (Finset.mem_erase.mpr ⟨eq, hab⟩)
      have hi := reserve_le r f del.swap
      rw [reserve_swap] at hi
      have hj := reserve_le f r del
      have fin : reserve S μ ν ≠ ⊤ := finite.elim
        (fun l => ne_top_of_le_ne_top l hi) (fun u => ne_top_of_le_ne_top u hj)
      have back := residual r f del.swap (by rw [reserve_swap]; exact fin)
      rw [reserve_swap] at back
      have rest := ih _ (Finset.erase_ssubset ij) (residual f r del fin) back
      have sub := rest.mono (S := fun a b => (a, b) ∈ E)
        (fun _ _ h => Finset.mem_of_mem_erase h)
      have joint := sub.add ((Coupled.pure (a := i) (b := j) ij).smul (reserve S μ ν))
      rw [restore hi, restore hj] at joint
      exact joint
    · apply of_infinite f r
      intro i j ij
      exact ⟨Classical.byContradiction fun n => h ⟨i, j, ij, .inl n⟩,
        Classical.byContradiction fun n => h ⟨i, j, ij, .inr n⟩⟩

-- With equal finite total mass, complements turn a reverse cut into a forward one.
private theorem reverse (f : Hall R μ ν)
    (hR : {p : α × β | R p.1 p.2}.Finite)
    (eq : Weight.mass μ = Weight.mass ν) (fin : Weight.mass μ ≠ ⊤) :
    Hall (flip R) ν μ := by
  classical
  intro A B c
  let L := B ∪ (hR.image Prod.fst).toFinset
  let D := A ∪ (hR.image Prod.snd).toFinset
  have full : Weight.mass μ = eventMass μ L := by
    rw [Weight.mass_eq_tsum]
    apply tsum_eq_sum
    intro i hi
    have zero := f {i} ∅ (by
      intro k hk j kj
      have hki := Finset.mem_singleton.mp hk
      subst k
      exact (hi (Finset.mem_union_right _
        ((hR.image Prod.fst).mem_toFinset.mpr ⟨(i, j), kj, rfl⟩))).elim)
    simpa [eventMass] using zero
  have cut : eventMass μ (L \ B) ≤ eventMass ν (D \ A) := by
    apply f
    intro i hi j ij
    have mem : j ∈ (hR.image Prod.snd).toFinset :=
      (hR.image Prod.snd).mem_toFinset.mpr ⟨(i, j), ij, rfl⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ mem,
      fun ja => (Finset.mem_sdiff.mp hi).2 (c j ja i ij)⟩
  apply (ENNReal.add_le_add_iff_left
    (ne_top_of_le_ne_top fin (Weight.eventMass_le_mass μ (L \ B)))).mp
  calc
    _ ≤ eventMass ν (D \ A) + eventMass ν A := add_le_add cut le_rfl
    _ = eventMass ν D := Finset.sum_sdiff Finset.subset_union_left
    _ ≤ Weight.mass ν := Weight.eventMass_le_mass _ _
    _ = eventMass μ L := eq.symm.trans full
    _ = _ := (Finset.sum_sdiff Finset.subset_union_left).symm

end Hall

/-- Two-sided weighted Hall theorem for a finite set of allowed edges.
No normalization or finiteness of the individual weights is required. -/
theorem coupled_iff_hall (hR : {p : α × β | R p.1 p.2}.Finite) :
    Coupled R μ ν ↔ Hall R μ ν ∧ Hall (flip R) ν μ := by
  refine ⟨fun h => ⟨h.eventMass_le, h.swap.eventMass_le⟩, fun ⟨f, r⟩ => ?_⟩
  have edges : (fun i j => (i, j) ∈ hR.toFinset) = R :=
    funext fun _ => funext fun _ => propext hR.mem_toFinset
  have th := Hall.of_edges (μ := μ) (ν := ν) hR.toFinset
  rw [edges] at th
  exact th f r

/-- Only supported endpoints can carry mass in a coupling. This restriction
keeps certificates finite even for relations with infinite neighborhoods. -/
def supportRel (R : α → β → Prop) (μ : Weight α) (ν : Weight β) (i : α) (j : β) :=
  R i j ∧ i ∈ Weight.support μ ∧ j ∈ Weight.support ν

/-- Removing edges incident to a zero weight preserves feasibility. -/
theorem coupled_supportRel_iff : Coupled (supportRel R μ ν) μ ν ↔ Coupled R μ ν := by
  refine ⟨fun h => h.mono (fun _ _ h => h.1), ?_⟩
  rintro ⟨J, h⟩
  refine ⟨J, h.margL_eq, h.margR_eq, fun i j nz => ⟨h.supported i j nz, ?_, ?_⟩⟩
  · rw [← h.margL_eq, Algebra.Weighted.mem_support_margL_iff]
    exact ⟨j, nz⟩
  · rw [← h.margR_eq, Algebra.Weighted.mem_support_margR_iff]
    exact ⟨i, nz⟩

private theorem finite_supportRel (R : α → β → Prop) (hμ : (Weight.support μ).Finite)
    (hν : (Weight.support ν).Finite) :
    {p : α × β | supportRel R μ ν p.1 p.2}.Finite :=
  (hμ.prod hν).subset (fun _ h => h.2)

/-- A finite-support coupling fails exactly when a supported cut has a strict
deficit in at least one direction. This also handles unequal or infinite masses. -/
theorem not_coupled_iff_deficit (hμ : (Weight.support μ).Finite)
    (hν : (Weight.support ν).Finite) :
    ¬ Coupled R μ ν ↔ Nonempty (MassDeficitCert (supportRel R μ ν) μ ν) ∨
      Nonempty (MassDeficitCert (flip (supportRel R μ ν)) ν μ) := by
  rw [← coupled_supportRel_iff, coupled_iff_hall (finite_supportRel R hμ hν),
    Classical.not_and_iff_not_or_not, not_hall_iff, not_hall_iff]

/-- With equal finite total mass, one forward deficit suffices on a finite graph. -/
theorem not_coupled_iff_forward (hR : {p : α × β | R p.1 p.2}.Finite)
    (eq : Weight.mass μ = Weight.mass ν) (fin : Weight.mass μ ≠ ⊤) :
    ¬ Coupled R μ ν ↔ Nonempty (MassDeficitCert R μ ν) := by
  rw [coupled_iff_hall hR, ← not_hall_iff, and_iff_left_of_imp (fun f => f.reverse hR eq fin)]

/-- For finite-support probabilities a forward certificate on the support
graph suffices, including on infinite state spaces. -/
theorem not_coupled_iff_probability_deficit (hμ : (Weight.support μ).Finite)
    (hν : (Weight.support ν).Finite) (p : Weight.IsProbability μ) (q : Weight.IsProbability ν) :
    ¬ Coupled R μ ν ↔ Nonempty (MassDeficitCert (supportRel R μ ν) μ ν) := by
  rw [← coupled_supportRel_iff]
  exact not_coupled_iff_forward (finite_supportRel R hμ hν) (p.trans q.symm)
    (ne_top_of_le_ne_top ENNReal.one_ne_top p.le)

/-- On finite state spaces a failed probability coupling has a certificate
for the original relation, with no restriction to the supports. -/
theorem not_coupled_iff_massDeficitCert [Finite α] [Finite β]
    (p : Weight.IsProbability μ) (q : Weight.IsProbability ν) :
    ¬ Coupled R μ ν ↔ Nonempty (MassDeficitCert R μ ν) :=
  not_coupled_iff_forward (Set.toFinite _) (p.trans q.symm)
    (ne_top_of_le_ne_top ENNReal.one_ne_top p.le)

end RelOL.Prob
