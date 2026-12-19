import RelationalOutcomeLogic.Algebra.Coupling
import RelationalOutcomeLogic.Set.Model

/-!
# Set assertions

Relational assertions over pairs of state sets: atoms, couplings, and their
agreement with Boolean weighted couplings.
-/

universe u

/-!
## Relational assertions over pairs of outcome sets

The structural assertions (`oplus`, `emp`, `exactly`, `rtop`, entailment) are the
generic ones over `Set`. This part adds the atoms, which read individual states,
and infinitary `⊕`.

Notation (scoped): `⌈r⌉` atom, `⌈r⌉ʷ` weak atom, `P ⊕ₒ Q`, `⊤ₒ`, `P ⟹ₒ Q`, `Rᵀ`.
-/

namespace RelOL

variable {α β : Type u}

/-- Predicates over a pair of outcome sets. -/
abbrev RAssn (α β : Type u) := Generic.RAssn Set α β

export Generic (entail rtop rbot emp exactly disj oplus entail_refl entail_trans entail_rtop
  rbot_entail exactly_self emp_empty oplus_intro oplus_mono oplus_comm oplus_assoc oplus_emp
  emp_oplus oplus_exactly oplus_rbot rbot_oplus oplus_disj_left oplus_disj_right oplus_left_top
  oplus_top_mono)

/-- Product atom: both sides reachable, and every pair of outcomes is related. -/
def atom (r : α → β → Prop) : RAssn α β :=
  fun m m' => m.Nonempty ∧ m'.Nonempty ∧ ∀ x ∈ m, ∀ y ∈ m', r x y

/-- Weak atom: every pair of outcomes is related (divergence-tolerant, the RHL shape). -/
def atomW (r : α → β → Prop) : RAssn α β :=
  fun m m' => ∀ x ∈ m, ∀ y ∈ m', r x y

/-- Infinitary outcome conjunction. -/
def oplusFam {ι : Type*} (φ : ι → RAssn α β) : RAssn α β :=
  Generic.oplusFam (fun f => ⋃ i, f i) (fun g => ⋃ i, g i) φ

@[inherit_doc] scoped infixr:60 " ⊕ₒ " => Generic.oplus
scoped notation "⌈" r "⌉" => atom r
scoped notation "⌈" r "⌉ʷ" => atomW r
scoped notation "⊤ₒ" => Generic.rtop
scoped infixr:25 " ⟹ₒ " => Generic.entail
scoped postfix:max "ᵀ" => Generic.RAssn.swap

/-! ### Atoms -/

/-- On singletons the atom is the relation. -/
@[simp] theorem atom_singleton_iff {r : α → β → Prop} {a : α} {b : β} :
    atom r {a} {b} ↔ r a b := by
  simp [atom]

theorem atom_pair_elim {r : α → β → Prop} {m m'} (h : atom r m m') {x y}
    (hx : x ∈ m) (hy : y ∈ m') : r x y :=
  h.2.2 x hx y hy

theorem atom_mono {r r' : α → β → Prop} (h : ∀ x y, r x y → r' x y) :
    atom r ⟹ₒ atom r' :=
  fun _ _ ⟨hne, hne', hall⟩ => ⟨hne, hne', fun x hx y hy => h x y (hall x hx y hy)⟩

theorem atom_iff_atomW {r : α → β → Prop} {m : Set α} {m' : Set β} :
    atom r m m' ↔ m.Nonempty ∧ m'.Nonempty ∧ atomW r m m' := Iff.rfl

theorem atomW_of_atom {r : α → β → Prop} : atom r ⟹ₒ atomW r :=
  fun _ _ h => h.2.2

/-- On singletons the weak atom is the relation. -/
@[simp] theorem atomW_singleton_iff {r : α → β → Prop} {a : α} {b : β} :
    atomW r {a} {b} ↔ r a b := by
  simp [atomW]

theorem atomW_mono {r r' : α → β → Prop} (h : ∀ x y, r x y → r' x y) :
    atomW r ⟹ₒ atomW r' :=
  fun _ _ h1 x hx y hy => h x y (h1 x hx y hy)

@[simp] theorem atomW_empty_left (r : α → β → Prop) (m' : Set β) : atomW r ∅ m' := by
  simp [atomW]

@[simp] theorem atomW_empty_right (r : α → β → Prop) (m : Set α) : atomW r m ∅ := by
  simp [atomW]

/-! ### Outcome conjunction -/

/-- An under-approximate atom is exactly a jointly reachable related pair. -/
theorem atom_oplus_top_iff {r : α → β → Prop} {m : Set α} {m' : Set β} :
    (atom r ⊕ₒ ⊤ₒ) m m' ↔ ∃ x ∈ m, ∃ y ∈ m', r x y := by
  constructor
  · rintro ⟨m₁, m₂, m₁', m₂', rfl, rfl, ⟨⟨x, hx⟩, ⟨y, hy⟩, hall⟩, -⟩
    exact ⟨x, Set.mem_union_left _ hx, y, Set.mem_union_left _ hy, hall x hx y hy⟩
  · rintro ⟨x, hx, y, hy, hr⟩
    exact oplus_top_mono (oplus_left_top (atom_singleton_iff.mpr hr))
      (set_suboutcome_iff.mpr (Set.singleton_subset_iff.mpr hx))
      (set_suboutcome_iff.mpr (Set.singleton_subset_iff.mpr hy))

/-- True positives: an `atom r ⊕ ⊤` certificate yields a reachable `r`-pair. -/
theorem rel_true_positives {r : α → β → Prop} {m m'} (h : (atom r ⊕ₒ ⊤ₒ) m m') :
    ∃ x ∈ m, ∃ y ∈ m', r x y :=
  atom_oplus_top_iff.mp h

end RelOL

/-!
## Couplings

`couple r` pairs every outcome with an `r`-partner on the other side (bitotal);
`coupleL` / `coupleR` are its two halves (the ∀∃ shape of refinement and GNI);
`coupleNE` adds reachability and is the refutation-grade form.
-/

namespace RelOL

variable {α β γ δ : Type u}

/-- Every left outcome has a related right outcome. -/
def coupleL (r : α → β → Prop) : RAssn α β := fun m m' => ∀ x ∈ m, ∃ y ∈ m', r x y

/-- Every right outcome has a related left outcome. -/
def coupleR (r : α → β → Prop) : RAssn α β := fun m m' => ∀ y ∈ m', ∃ x ∈ m, r x y

/-- Both `coupleL` and `coupleR`. -/
def couple (r : α → β → Prop) : RAssn α β := fun m m' =>
  (∀ x ∈ m, ∃ y ∈ m', r x y) ∧ (∀ y ∈ m', ∃ x ∈ m, r x y)

/-- A coupling with a nonempty left side. -/
def coupleNE (r : α → β → Prop) : RAssn α β := fun m m' => m.Nonempty ∧ couple r m m'

theorem couple_iff_LR {r : α → β → Prop} {m : Set α} {m' : Set β} :
    couple r m m' ↔ coupleL r m m' ∧ coupleR r m m' := Iff.rfl

/-- A coupling is a witness set of `r`-pairs whose projections are the two outcome sets. -/
theorem couple_iff_witness {r : α → β → Prop} {m : Set α} {m' : Set β} :
    couple r m m' ↔
      ∃ W : Set (α × β), (∀ p ∈ W, r p.1 p.2) ∧ Prod.fst '' W = m ∧ Prod.snd '' W = m' := by
  constructor
  · rintro ⟨hLR, hRL⟩
    refine ⟨{p | p.1 ∈ m ∧ p.2 ∈ m' ∧ r p.1 p.2}, fun p hp => hp.2.2, ?_, ?_⟩
    · ext x
      constructor
      · rintro ⟨p, hp, rfl⟩; exact hp.1
      · intro hx
        obtain ⟨y, hy, hr⟩ := hLR x hx
        exact ⟨(x, y), ⟨hx, hy, hr⟩, rfl⟩
    · ext y
      constructor
      · rintro ⟨p, hp, rfl⟩; exact hp.2.1
      · intro hy
        obtain ⟨x, hx, hr⟩ := hRL y hy
        exact ⟨(x, y), ⟨hx, hy, hr⟩, rfl⟩
  · rintro ⟨W, hr, rfl, rfl⟩
    exact ⟨by rintro x ⟨p, hp, rfl⟩; exact ⟨p.2, ⟨p, hp, rfl⟩, hr p hp⟩,
      by rintro y ⟨p, hp, rfl⟩; exact ⟨p.1, ⟨p, hp, rfl⟩, hr p hp⟩⟩

/-! ### Basic kit -/

/-- On singletons the coupling is the relation. -/
@[simp] theorem couple_singleton_iff {r : α → β → Prop} {a : α} {b : β} :
    couple r {a} {b} ↔ r a b := by
  simp only [couple, Set.mem_singleton_iff, forall_eq, exists_eq_left, and_self]

/-- On singletons the left coupling is the relation. -/
@[simp] theorem coupleL_singleton_iff {r : α → β → Prop} {a : α} {b : β} :
    coupleL r {a} {b} ↔ r a b := by
  simp only [coupleL, Set.mem_singleton_iff, forall_eq, exists_eq_left]

/-- On singletons the nonempty coupling is the relation. -/
@[simp] theorem coupleNE_singleton_iff {r : α → β → Prop} {a : α} {b : β} :
    coupleNE r {a} {b} ↔ r a b := by
  simp [coupleNE]

@[simp] theorem couple_empty (r : α → β → Prop) : couple r ∅ ∅ := by
  simp [couple]

/-- The two sides of a coupling are jointly inhabited or jointly empty. -/
theorem couple_nonempty_iff {r : α → β → Prop} {m : Set α} {m' : Set β}
    (h : couple r m m') : m.Nonempty ↔ m'.Nonempty :=
  ⟨fun ⟨x, hx⟩ => let ⟨y, hy, _⟩ := h.1 x hx; ⟨y, hy⟩,
   fun ⟨y, hy⟩ => let ⟨x, hx, _⟩ := h.2 y hy; ⟨x, hx⟩⟩

theorem couple_mono {r r' : α → β → Prop} (h : ∀ x y, r x y → r' x y) :
    couple r ⟹ₒ couple r' := fun _ _ hc =>
  ⟨fun x hx => let ⟨y, hy, hr⟩ := hc.1 x hx; ⟨y, hy, h x y hr⟩,
   fun y hy => let ⟨x, hx, hr⟩ := hc.2 y hy; ⟨x, hx, h x y hr⟩⟩

theorem coupleL_mono {r r' : α → β → Prop} (h : ∀ x y, r x y → r' x y) :
    coupleL r ⟹ₒ coupleL r' := fun _ _ hc x hx =>
  let ⟨y, hy, hr⟩ := hc x hx; ⟨y, hy, h x y hr⟩

theorem coupleL_of_couple {r : α → β → Prop} : couple r ⟹ₒ coupleL r :=
  fun _ _ h => h.1

theorem couple_swap (r : α → β → Prop) : (couple r).swap = couple fun y x => r x y := by
  funext m' m
  exact propext and_comm

theorem coupleL_union {r : α → β → Prop} {m₁ m₂ : Set α} {m₁' m₂' : Set β}
    (h₁ : coupleL r m₁ m₁') (h₂ : coupleL r m₂ m₂') : coupleL r (m₁ ∪ m₂) (m₁' ∪ m₂') := by
  rintro x (hx | hx)
  · obtain ⟨y, hy, hr⟩ := h₁ x hx
    exact ⟨y, Set.mem_union_left _ hy, hr⟩
  · obtain ⟨y, hy, hr⟩ := h₂ x hx
    exact ⟨y, Set.mem_union_right _ hy, hr⟩

theorem couple_union {r : α → β → Prop} {m₁ m₂ : Set α} {m₁' m₂' : Set β}
    (h₁ : couple r m₁ m₁') (h₂ : couple r m₂ m₂') : couple r (m₁ ∪ m₂) (m₁' ∪ m₂') :=
  ⟨coupleL_union h₁.1 h₂.1, coupleL_union (r := fun y x => r x y) h₁.2 h₂.2⟩

theorem couple_iUnion {ι : Sort*} {r : α → β → Prop} {f : ι → Set α} {g : ι → Set β}
    (h : ∀ i, couple r (f i) (g i)) : couple r (⋃ i, f i) (⋃ i, g i) := by
  constructor
  · intro x hx
    obtain ⟨i, hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨y, hy, hr⟩ := (h i).1 x hx
    exact ⟨y, Set.mem_iUnion.mpr ⟨i, hy⟩, hr⟩
  · intro y hy
    obtain ⟨i, hy⟩ := Set.mem_iUnion.mp hy
    obtain ⟨x, hx, hr⟩ := (h i).2 y hy
    exact ⟨x, Set.mem_iUnion.mpr ⟨i, hx⟩, hr⟩

/-! A weak atom passes to an increasing limit. Arbitrary unions can create
new cross pairs. For a coupling each witness stays available in the union. -/

instance Generic.Admissible.atomW (r : α → β → Prop) : Generic.Admissible (atomW r) where
  limit e f he hf h := by
    intro x hx y hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
    exact h (max i j) x (he (le_max_left _ _) hi) y (hf (le_max_right _ _) hj)

instance Generic.Admissible.coupleSet (r : α → β → Prop) : Generic.Admissible (couple r) :=
  ⟨fun _ _ _ _ h => couple_iUnion h⟩

instance Generic.SumClosed.coupleSet (r : α → β → Prop) : Generic.SumClosed (couple r) :=
  Generic.SumClosed.of_admissible ⟨fun _ hx => hx.elim, fun _ hy => hy.elim⟩
    (fun p q => couple_union p q)

instance Generic.SumClosed.setCoupleL (r : α → β → Prop) : Generic.SumClosed (coupleL r) where
  converges e f h := by
    rw [set_osum_eq, set_osum_eq]
    intro x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    obtain ⟨y, hy, hr⟩ := h n x hn
    exact ⟨y, Set.mem_iUnion.mpr ⟨n, hy⟩, hr⟩

instance Generic.SumClosed.setCoupleR (r : α → β → Prop) : Generic.SumClosed (coupleR r) :=
  ⟨fun e f h => Generic.SumClosed.converges (P := coupleL (flip r)) f e h⟩

instance Generic.SumClosed.exactlySet (X : Set α) (Y : Set β) :
    Generic.SumClosed (exactly X Y) where
  converges e f h := by
    have le : e = fun _ => X := funext fun n => (h n).1
    have re : f = fun _ => Y := funext fun n => (h n).2
    rw [le, re, set_osum_eq, set_osum_eq, Set.iUnion_const, Set.iUnion_const]
    exact exactly_self _ _

theorem couple_comp {r : α → β → Prop} {s : β → γ → Prop}
    {m : Set α} {m' : Set β} {m'' : Set γ} (h₁ : couple r m m') (h₂ : couple s m' m'') :
    couple (fun x z => ∃ y, r x y ∧ s y z) m m'' := by
  constructor
  · intro x hx
    obtain ⟨y, hy, hr⟩ := h₁.1 x hx
    obtain ⟨z, hz, hs⟩ := h₂.1 y hy
    exact ⟨z, hz, y, hr, hs⟩
  · intro z hz
    obtain ⟨y, hy, hs⟩ := h₂.2 z hz
    obtain ⟨x, hx, hr⟩ := h₁.2 y hy
    exact ⟨x, hx, y, hr, hs⟩

/-! ### Relation to the product atoms -/

/-- An atom implies the coupling. -/
theorem couple_of_atom {r : α → β → Prop} : atom r ⟹ₒ couple r := by
  rintro m m' ⟨⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩, hall⟩
  exact ⟨fun x hx => ⟨y₀, hy₀, hall x hx y₀ hy₀⟩, fun y hy => ⟨x₀, hx₀, hall x₀ hx₀ y hy⟩⟩

/-- A ∀∀ rectangle over jointly inhabited (or jointly empty) sides is a coupling. -/
theorem couple_of_atomW_nonempty {r : α → β → Prop} {m : Set α} {m' : Set β}
    (h : atomW r m m') (hiff : m.Nonempty ↔ m'.Nonempty) : couple r m m' := by
  constructor
  · intro x hx
    obtain ⟨y, hy⟩ := hiff.mp ⟨x, hx⟩
    exact ⟨y, hy, h x hx y hy⟩
  · intro y hy
    obtain ⟨x, hx⟩ := hiff.mpr ⟨y, hy⟩
    exact ⟨x, hx, h x hx y hy⟩

/-- Couplings are strictly weaker than rectangles beyond singletons. -/
theorem couple_strict :
    ∃ (r : Bool → Bool → Prop) (m : Set Bool) (m' : Set Bool),
      couple r m m' ∧ ¬ atom r m m' := by
  refine ⟨(· = ·), Set.univ, Set.univ,
    ⟨fun x _ => ⟨x, Set.mem_univ x, rfl⟩, fun y _ => ⟨y, Set.mem_univ y, rfl⟩⟩, ?_⟩
  rintro ⟨-, -, hall⟩
  exact absurd (hall true (Set.mem_univ _) false (Set.mem_univ _)) (by decide)

/-! ### Falsification -/

/-- Orphan-completeness: a coupling fails exactly when some outcome has no partner. -/
theorem not_couple_iff {r : α → β → Prop} {m : Set α} {m' : Set β} :
    ¬ couple r m m' ↔
      (∃ x ∈ m, ∀ y ∈ m', ¬ r x y) ∨ (∃ y ∈ m', ∀ x ∈ m, ¬ r x y) := by
  unfold couple
  rw [not_and_or]
  push Not
  rfl

/-- An under-approximate reachable coupling is exactly a jointly reachable related pair. -/
theorem coupleNE_oplus_top_iff {r : α → β → Prop} {m : Set α} {m' : Set β} :
    (coupleNE r ⊕ₒ ⊤ₒ) m m' ↔ ∃ x ∈ m, ∃ y ∈ m', r x y := by
  constructor
  · rintro ⟨m₁, m₂, m₁', m₂', rfl, rfl, ⟨⟨x, hx⟩, hc⟩, -⟩
    obtain ⟨y, hy, hr⟩ := hc.1 x hx
    exact ⟨x, Set.mem_union_left _ hx, y, Set.mem_union_left _ hy, hr⟩
  · rintro ⟨x, hx, y, hy, hr⟩
    exact oplus_top_mono (oplus_left_top (coupleNE_singleton_iff.mpr hr))
      (set_suboutcome_iff.mpr (Set.singleton_subset_iff.mpr hx))
      (set_suboutcome_iff.mpr (Set.singleton_subset_iff.mpr hy))

theorem coupleNE_true_positives {r : α → β → Prop} {m : Set α} {m' : Set β}
    (h : (coupleNE r ⊕ₒ ⊤ₒ) m m') : ∃ x ∈ m, ∃ y ∈ m', r x y :=
  coupleNE_oplus_top_iff.mp h

/-- Without reachability, `⊕ ⊤` carries no information. -/
theorem couple_oplus_top (r : α → β → Prop) (m : Set α) (m' : Set β) :
    (couple r ⊕ₒ ⊤ₒ) m m' :=
  ⟨∅, m, ∅, m', (Set.empty_union m).symm, (Set.empty_union m').symm, couple_empty r, trivial⟩

/-! ### `⊕` collapses over couplings -/

theorem couple_restrict (r : α → β → Prop) (m : Set α) (m' : Set β) :
    couple r {x ∈ m | ∃ y ∈ m', r x y} {y ∈ m' | ∃ x ∈ m, r x y} :=
  ⟨fun x ⟨hx, y, hy, h⟩ => ⟨y, ⟨hy, x, hx, h⟩, h⟩, fun y ⟨hy, x, hx, h⟩ => ⟨x, ⟨hx, y, hy, h⟩, h⟩⟩

private theorem cover_of_coupleL {r₁ r₂ : α → β → Prop} {m : Set α} {m' : Set β}
    (h : coupleL (fun x y => r₁ x y ∨ r₂ x y) m m') :
    m = {x ∈ m | ∃ y ∈ m', r₁ x y} ∪ {x ∈ m | ∃ y ∈ m', r₂ x y} := by
  ext x
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · intro hx
    obtain ⟨y, hy, h | h⟩ := h x hx
    · exact Or.inl ⟨hx, y, hy, h⟩
    · exact Or.inr ⟨hx, y, hy, h⟩
  · rintro (⟨hx, -⟩ | ⟨hx, -⟩) <;> exact hx

/-- `⊕` of couplings is the coupling along the union of the relations. -/
theorem oplus_couple_eq (r₁ r₂ : α → β → Prop) :
    (couple r₁ ⊕ₒ couple r₂) = couple fun x y => r₁ x y ∨ r₂ x y := by
  funext m m'
  refine propext ⟨?_, fun h => ⟨_, _, _, _, cover_of_coupleL h.1,
    cover_of_coupleL (r₁ := fun y x => r₁ x y) (r₂ := fun y x => r₂ x y) h.2,
    couple_restrict r₁ m m', couple_restrict r₂ m m'⟩⟩
  rintro ⟨m₁, m₂, m₁', m₂', rfl, rfl, h₁, h₂⟩
  exact couple_union (couple_mono (fun _ _ h => Or.inl h) _ _ h₁)
    (couple_mono (fun _ _ h => Or.inr h) _ _ h₂)

/-- `⊕` of left couplings is the left coupling along the union of the relations. -/
theorem oplus_coupleL_eq (r₁ r₂ : α → β → Prop) :
    (coupleL r₁ ⊕ₒ coupleL r₂) = coupleL fun x y => r₁ x y ∨ r₂ x y := by
  funext m m'
  refine propext ⟨?_, fun h => ⟨_, _, m', m', cover_of_coupleL h, (Set.union_self m').symm,
    fun x ⟨_, y, hy, hr⟩ => ⟨y, hy, hr⟩, fun x ⟨_, y, hy, hr⟩ => ⟨y, hy, hr⟩⟩⟩
  rintro ⟨m₁, m₂, m₁', m₂', rfl, rfl, h₁, h₂⟩
  exact coupleL_union (coupleL_mono (fun _ _ h => Or.inl h) _ _ h₁)
    (coupleL_mono (fun _ _ h => Or.inr h) _ _ h₂)

/-- First-order falsification for `⊕`-lists of reachable couplings. -/
theorem oplus_coupleNE_iff {r₁ r₂ : α → β → Prop} {m : Set α} {m' : Set β} :
    (coupleNE r₁ ⊕ₒ coupleNE r₂) m m' ↔
      couple (fun x y => r₁ x y ∨ r₂ x y) m m' ∧
        (∃ x ∈ m, ∃ y ∈ m', r₁ x y) ∧ (∃ x ∈ m, ∃ y ∈ m', r₂ x y) := by
  constructor
  · intro h
    refine ⟨oplus_couple_eq r₁ r₂ ▸ oplus_mono (fun _ _ h => h.2) (fun _ _ h => h.2) _ _ h,
      coupleNE_true_positives (oplus_mono (entail_refl _) (entail_rtop _) _ _ h),
      coupleNE_true_positives (oplus_mono (entail_refl _) (entail_rtop _) _ _
        (oplus_comm (coupleNE r₁) _ ▸ h))⟩
  · rintro ⟨h, ⟨x₁, hx₁, y₁, hy₁, h₁⟩, ⟨x₂, hx₂, y₂, hy₂, h₂⟩⟩
    exact ⟨_, _, _, _, cover_of_coupleL h.1,
      cover_of_coupleL (r₁ := fun y x => r₁ x y) (r₂ := fun y x => r₂ x y) h.2,
      ⟨⟨x₁, hx₁, y₁, hy₁, h₁⟩, couple_restrict r₁ m m'⟩,
      ⟨⟨x₂, hx₂, y₂, hy₂, h₂⟩, couple_restrict r₂ m m'⟩⟩

/-- The 2×2 instance defeating the product-model enumeration is coupling-satisfiable. -/
theorem coupling_dissolves_incompleteness :
    (couple (· = ·) ⊕ₒ couple (· ≠ ·)) (Set.univ : Set Bool) Set.univ := by
  rw [oplus_couple_eq]
  exact ⟨fun x _ => ⟨x, Set.mem_univ x, Or.inl rfl⟩, fun y _ => ⟨y, Set.mem_univ y, Or.inl rfl⟩⟩

/-- Couplings are definable from infinitary `⊕` over exact singleton pairs. -/
theorem couple_iff_oplusFam {r : α → β → Prop} {m : Set α} {m' : Set β} :
    couple r m m' ↔
      ∃ W : Set (α × β), (∀ p ∈ W, r p.1 p.2) ∧
        oplusFam (fun p : W => exactly {p.val.1} {p.val.2}) m m' := by
  rw [couple_iff_witness]
  refine exists_congr fun W => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun p => {p.val.1}, fun p => {p.val.2}, ?_, ?_, fun p => ⟨rfl, rfl⟩⟩ <;>
    · ext z
      simp [eq_comm]
  · rintro ⟨f, g, rfl, rfl, hfg⟩
    constructor <;>
    · ext z
      simp only [Set.mem_image, Set.mem_iUnion, Prod.exists, Subtype.exists]
      constructor
      · rintro ⟨a, b, hab, rfl⟩
        exact ⟨a, b, hab, by simp [(hfg ⟨(a, b), hab⟩).1, (hfg ⟨(a, b), hab⟩).2]⟩
      · rintro ⟨a, b, hab, hz⟩
        simp only [(hfg ⟨(a, b), hab⟩).1, (hfg ⟨(a, b), hab⟩).2,
          Set.mem_singleton_iff] at hz
        exact ⟨a, b, hab, hz.symm⟩

/-! ### Lifting through Kleisli extension and loops -/

theorem coupleL_bind {r : α → β → Prop} {r' : γ → δ → Prop}
    {k : α → Set γ} {k' : β → Set δ} {m : Set α} {m' : Set β}
    (hm : coupleL r m m') (h : ∀ x y, r x y → coupleL r' (k x) (k' y)) :
    coupleL r' (kleisli k m) (kleisli k' m') := by
  intro u hu
  obtain ⟨x, hx, hu⟩ := mem_kleisli.mp hu
  obtain ⟨y, hy, hr⟩ := hm x hx
  obtain ⟨v, hv, hr'⟩ := h x y hr u hu
  exact ⟨v, mem_kleisli.mpr ⟨y, hy, hv⟩, hr'⟩

/-- Per-pair couplings of the continuations lift through Kleisli extension. -/
theorem couple_bind {r : α → β → Prop} {r' : γ → δ → Prop}
    {k : α → Set γ} {k' : β → Set δ} {m : Set α} {m' : Set β}
    (hm : couple r m m') (h : ∀ x y, r x y → couple r' (k x) (k' y)) :
    couple r' (kleisli k m) (kleisli k' m') :=
  ⟨coupleL_bind hm.1 fun x y hr => (h x y hr).1,
   coupleL_bind (r := fun y x => r x y) (r' := fun v u => r' u v) hm.2 fun y x hr => (h x y hr).2⟩

/-- ∀∃ simulation through guard-synchronised loops; no termination premise. -/
theorem loopSem_coupleL {r : α → β → Prop} {b : α → Prop} {b' : β → Prop}
    {step : α → Set α} {step' : β → Set β}
    (hguard : ∀ x y, r x y → (b x ↔ b' y))
    (hbody : ∀ x y, r x y → b x → b' y → coupleL r (step x) (step' y)) :
    ∀ x y, r x y →
      coupleL (fun t t' => r t t' ∧ ¬ b t ∧ ¬ b' t') (loopSem b step x) (loopSem b' step' y) := by
  have aux : ∀ n x y, r x y → ∀ t ∈ loopIter b step n x,
      ∃ t' ∈ loopSem b' step' y, r t t' ∧ ¬ b t ∧ ¬ b' t' := by
    intro n
    induction n with
    | zero => intro x y _ t ht; simp at ht
    | succ n ih =>
      intro x y hr t ht
      by_cases hb : b x
      · have hb' : b' y := (hguard x y hr).mp hb
        rw [loopIter_succ_pos hb] at ht
        obtain ⟨u, hu, ht⟩ := mem_kleisli.mp ht
        obtain ⟨v, hv, hruv⟩ := hbody x y hr hb hb' u hu
        obtain ⟨t', ht', hprop⟩ := ih u v hruv t ht
        refine ⟨t', ?_, hprop⟩
        rw [loopSem_unfold, ite_eq_left hb']
        exact mem_kleisli.mpr ⟨v, hv, ht'⟩
      · have hb' : ¬ b' y := fun h => hb ((hguard x y hr).mpr h)
        rw [loopIter_succ_neg hb, Set.mem_singleton_iff] at ht
        subst ht
        refine ⟨y, ?_, hr, hb, hb'⟩
        rw [loopSem_unfold, ite_eq_right hb']
        rfl
  intro x y hr t ht
  obtain ⟨n, ht⟩ := Set.mem_iUnion.mp ht
  exact aux n x y hr t ht

/-- Coupled loops: no fuel, no `⊕ ⊤`, no termination premise. -/
theorem loopSem_couple {r : α → β → Prop} {b : α → Prop} {b' : β → Prop}
    {step : α → Set α} {step' : β → Set β}
    (hguard : ∀ x y, r x y → (b x ↔ b' y))
    (hbody : ∀ x y, r x y → b x → b' y → couple r (step x) (step' y)) :
    ∀ x y, r x y →
      couple (fun t t' => r t t' ∧ ¬ b t ∧ ¬ b' t') (loopSem b step x) (loopSem b' step' y) := by
  intro x y hr
  refine ⟨loopSem_coupleL hguard (fun x y h hb hb' => (hbody x y h hb hb').1) x y hr, ?_⟩
  intro t' ht'
  obtain ⟨t, ht, h, hb', hb⟩ := loopSem_coupleL (r := fun y x => r x y)
    (fun y x h => (hguard x y h).symm) (fun y x h hb' hb => (hbody x y h hb hb').2) y x hr t' ht'
  exact ⟨t, ht, h, hb, hb'⟩

end RelOL

/-! ## Set couplings are Boolean couplings

Exact Boolean couplings are exactly bitotal Set couplings, so the weighted loop
rules apply to Set loops.
-/

namespace RelOL.SetEncoding

open RelOL.Algebra

variable {α β : Type u}

theorem margL_encode (J : Set (α × β)) :
    Weighted.margL (encode J) = encode (Prod.fst '' J) := by
  funext a
  apply propext
  change (∃ b, (a, b) ∈ J) ↔ ∃ p, p ∈ J ∧ p.1 = a
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨(a, b), hb, rfl⟩
  · rintro ⟨⟨a', b⟩, hb, rfl⟩
    exact ⟨b, hb⟩

theorem margR_encode (J : Set (α × β)) :
    Weighted.margR (encode J) = encode (Prod.snd '' J) := by
  funext b
  apply propext
  change (∃ a, (a, b) ∈ J) ↔ ∃ p, p ∈ J ∧ p.2 = b
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨(a, b), ha, rfl⟩
  · rintro ⟨⟨a, b'⟩, ha, rfl⟩
    exact ⟨a, ha⟩

/-- Exact Boolean marginals are precisely bitotal Set matching. -/
theorem coupled_iff (R : α → β → Prop) (m : Set α) (n : Set β) :
    Weighted.Coupled R (encode m) (encode n) ↔ couple R m n := by
  rw [couple_iff_witness]
  constructor
  · rintro ⟨J, hJ⟩
    refine ⟨decode J, ?_, ?_, ?_⟩
    · intro p hp
      apply hJ.supported
      exact (encode_ne_zero_iff (decode J) p).mpr hp
    · have h := hJ.margL_eq
      rw [← encode_decode J, margL_encode] at h
      exact congrArg decode h
    · have h := hJ.margR_eq
      rw [← encode_decode J, margR_encode] at h
      exact congrArg decode h
  · rintro ⟨J, hR, hL, hN⟩
    refine ⟨encode J, ?_, ?_, ?_⟩
    · rw [margL_encode, hL]
    · rw [margR_encode, hN]
    · intro a b hab
      exact hR (a, b) ((encode_ne_zero_iff J (a, b)).mp hab)

end RelOL.SetEncoding
