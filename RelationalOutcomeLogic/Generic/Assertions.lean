import RelationalOutcomeLogic.Algebra.Outcome

universe u v

/-! # Relational assertions shared by additive outcome models -/

namespace RelOL.Generic

variable {M : Type u → Type v} [OutcomeModel M]
variable {α β : Type u}
open OutcomeModel

/-- Relational assertions: predicates on a pair of outcomes. -/
abbrev RAssn (M : Type u → Type v) (α β : Type u) := M α → M β → Prop

/-- Pointwise entailment. -/
def entail (P Q : RAssn M α β) : Prop := ∀ x y, P x y → Q x y
/-- The true assertion. -/
def rtop : RAssn M α β := fun _ _ => True
/-- The false assertion. -/
def rbot : RAssn M α β := fun _ _ => False
/-- Both outcomes are empty. -/
def emp : RAssn M α β := fun x y => x = empty ∧ y = empty
/-- The outcomes are exactly `x₀` and `y₀`. -/
def exactly (x₀ : M α) (y₀ : M β) : RAssn M α β := fun x y => x = x₀ ∧ y = y₀
/-- Disjunction. -/
def disj (P Q : RAssn M α β) : RAssn M α β := fun x y => P x y ∨ Q x y

/-- Both predicates hold of the same pair of outcomes. -/
def both (P Q : RAssn M α β) : RAssn M α β := fun x y => P x y ∧ Q x y

/-- A single witness describes both outcomes. -/
def existsA {ι : Sort*} (P : ι → RAssn M α β) : RAssn M α β := fun x y => ∃ i, P i x y

/-- Every state on each side satisfies its respective guard, including vacuously on empty input. -/
def onSupport (g : α → Prop) (h : β → Prop) : RAssn M α β :=
  fun x y => SupportedIn g x ∧ SupportedIn h y

/-- Additive splitting; the pieces need not be disjoint or idempotent. -/
def oplus (P Q : RAssn M α β) : RAssn M α β :=
  fun x y => ∃ x₁ x₂ y₁ y₂,
    x = add x₁ x₂ ∧ y = add y₁ y₂ ∧ P x₁ y₁ ∧ Q x₂ y₂

/-- Indexed splitting with a chosen way to combine the pieces on each side.
Sets use union and weighted outcomes use pointwise sums. -/
def oplusFam {ι : Type*} (left : (ι → M α) → M α) (right : (ι → M β) → M β)
    (P : ι → RAssn M α β) : RAssn M α β :=
  fun x y => ∃ f g, x = left f ∧ y = right g ∧ ∀ i, P i (f i) (g i)

/-- Exchange the two sides. -/
def RAssn.swap (P : RAssn M α β) : RAssn M β α := fun y x => P x y

omit [OutcomeModel M] in
theorem entail_refl (P : RAssn M α β) : entail P P := fun _ _ h => h
omit [OutcomeModel M] in
theorem entail_trans {P Q S : RAssn M α β} (h : entail P Q) (h' : entail Q S) :
    entail P S := fun x y hx => h' x y (h x y hx)

omit [OutcomeModel M] in
theorem entail_rtop (P : RAssn M α β) : entail P rtop := fun _ _ _ => trivial
omit [OutcomeModel M] in
theorem rbot_entail (P : RAssn M α β) : entail rbot P := fun _ _ h => h.elim

omit [OutcomeModel M] in
@[simp] theorem exactly_self (x : M α) (y : M β) : exactly x y x y := ⟨rfl, rfl⟩
@[simp] theorem emp_empty : emp (empty : M α) (empty : M β) := ⟨rfl, rfl⟩

section Entailment

variable {P Q S : RAssn M α β}

omit [OutcomeModel M] in
/-- An exact premise reduces entailment to a single pair. -/
theorem exactly_entail_iff {x : M α} {y : M β} : entail (exactly x y) Q ↔ Q x y := by
  refine ⟨fun h => h x y (exactly_self x y), ?_⟩
  rintro h _ _ ⟨rfl, rfl⟩
  exact h

omit [OutcomeModel M] in
/-- Prove both facts on the same inputs. -/
theorem entail_both (h : entail P Q) (k : entail P S) : entail P (both Q S) :=
  fun x y p => ⟨h x y p, k x y p⟩

omit [OutcomeModel M] in
/-- Use the left conjunct. -/
theorem both_left (h : entail P S) : entail (both P Q) S := fun x y p => h x y p.1

omit [OutcomeModel M] in
/-- Use the right conjunct. -/
theorem both_right (h : entail Q S) : entail (both P Q) S := fun x y p => h x y p.2

omit [OutcomeModel M] in
/-- It suffices to handle each alternative. -/
theorem disj_entail (h : entail P S) (k : entail Q S) : entail (disj P Q) S :=
  fun x y p => Or.elim p (h x y) (k x y)

omit [OutcomeModel M] in
/-- Introduce a chosen shared witness. -/
theorem entail_existsA {ι : Sort*} {A : ι → RAssn M α β} (i : ι)
    (h : entail P (A i)) : entail P (existsA A) := fun x y p => ⟨i, h x y p⟩

omit [OutcomeModel M] in
/-- Discharge a goal for an arbitrary witness. -/
theorem existsA_entail {ι : Sort*} {A : ι → RAssn M α β} (h : ∀ i, entail (A i) Q) :
    entail (existsA A) Q := fun x y ⟨i, p⟩ => h i x y p

/-- Weaken the two support predicates independently. -/
theorem onSupport_mono {g g' : α → Prop} {h h' : β → Prop}
    (left : ∀ a, g a → g' a) (right : ∀ b, h b → h' b) :
    entail (onSupport (M := M) g h) (onSupport g' h') :=
  fun _ _ p => ⟨p.1.mono left, p.2.mono right⟩

/-- Sum two pieces without losing their common support bounds. -/
theorem oplus_onSupport {g : α → Prop} {h : β → Prop}
    (left : entail P (onSupport g h)) (right : entail Q (onSupport g h)) :
    entail (oplus P Q) (onSupport g h) := by
  rintro _ _ ⟨x, x', y, y', rfl, rfl, hx, hy⟩
  exact ⟨(left x y hx).1.add (right x' y' hy).1, (left x y hx).2.add (right x' y' hy).2⟩

end Entailment

theorem oplus_intro {P Q : RAssn M α β} {x₁ x₂ : M α} {y₁ y₂ : M β}
    (hP : P x₁ y₁) (hQ : Q x₂ y₂) : oplus P Q (add x₁ x₂) (add y₁ y₂) :=
  ⟨x₁, x₂, y₁, y₂, rfl, rfl, hP, hQ⟩

theorem oplus_mono {P P' Q Q' : RAssn M α β} (hP : entail P P') (hQ : entail Q Q') :
    entail (oplus P Q) (oplus P' Q') := by
  rintro _ _ ⟨x₁, x₂, y₁, y₂, rfl, rfl, h₁, h₂⟩
  exact oplus_intro (hP _ _ h₁) (hQ _ _ h₂)

theorem oplus_comm (P Q : RAssn M α β) : oplus P Q = oplus Q P := by
  funext x y
  apply propext
  constructor <;> rintro ⟨x₁, x₂, y₁, y₂, rfl, rfl, h₁, h₂⟩ <;>
    exact ⟨x₂, x₁, y₂, y₁, add_comm _ _, add_comm _ _, h₂, h₁⟩

theorem oplus_assoc (P Q S : RAssn M α β) :
    oplus (oplus P Q) S = oplus P (oplus Q S) := by
  funext x y
  apply propext
  constructor
  · rintro ⟨x₁₂, x₃, y₁₂, y₃, rfl, rfl,
      ⟨x₁, x₂, y₁, y₂, rfl, rfl, h₁, h₂⟩, h₃⟩
    exact ⟨x₁, add x₂ x₃, y₁, add y₂ y₃, OutcomeModel.add_assoc _ _ _,
      OutcomeModel.add_assoc _ _ _, h₁, oplus_intro h₂ h₃⟩
  · rintro ⟨x₁, x₂₃, y₁, y₂₃, rfl, rfl, h₁,
      ⟨x₂, x₃, y₂, y₃, rfl, rfl, h₂, h₃⟩⟩
    exact ⟨add x₁ x₂, x₃, add y₁ y₂, y₃, (OutcomeModel.add_assoc _ _ _).symm,
      (OutcomeModel.add_assoc _ _ _).symm, oplus_intro h₁ h₂, h₃⟩

@[simp] theorem oplus_emp (P : RAssn M α β) : oplus P emp = P := by
  funext x y
  apply propext
  constructor
  · rintro ⟨x₁, x₂, y₁, y₂, rfl, rfl, hP, rfl, rfl⟩
    simpa using hP
  · intro hP
    exact ⟨x, empty, y, empty, (add_empty _).symm, (add_empty _).symm, hP, rfl, rfl⟩

@[simp] theorem emp_oplus (P : RAssn M α β) : oplus emp P = P := by
  rw [oplus_comm, oplus_emp]

theorem oplus_exactly (x₁ x₂ : M α) (y₁ y₂ : M β) :
    oplus (exactly x₁ y₁) (exactly x₂ y₂) = exactly (add x₁ x₂) (add y₁ y₂) := by
  funext x y
  apply propext
  constructor
  · rintro ⟨_, _, _, _, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact oplus_intro (exactly_self _ _) (exactly_self _ _)

@[simp] theorem oplus_rbot (P : RAssn M α β) : oplus P rbot = rbot := by
  funext x y
  apply propext
  simp [oplus, rbot]

@[simp] theorem rbot_oplus (P : RAssn M α β) : oplus rbot P = rbot := by
  rw [oplus_comm, oplus_rbot]

theorem oplus_disj_left (P Q S : RAssn M α β) :
    oplus (disj P Q) S = disj (oplus P S) (oplus Q S) := by
  funext x y
  apply propext
  constructor
  · rintro ⟨x₁, x₂, y₁, y₂, rfl, rfl, h₁ | h₁, h₂⟩
    · exact Or.inl (oplus_intro h₁ h₂)
    · exact Or.inr (oplus_intro h₁ h₂)
  · rintro (⟨x₁, x₂, y₁, y₂, rfl, rfl, h₁, h₂⟩ | ⟨x₁, x₂, y₁, y₂, rfl, rfl, h₁, h₂⟩)
    · exact oplus_intro (Or.inl h₁) h₂
    · exact oplus_intro (Or.inr h₁) h₂

theorem oplus_disj_right (P Q S : RAssn M α β) :
    oplus P (disj Q S) = disj (oplus P Q) (oplus P S) := by
  rw [oplus_comm P, oplus_disj_left, oplus_comm Q, oplus_comm S]

theorem oplus_left_top {P : RAssn M α β} {x : M α} {y : M β} (hP : P x y) :
    oplus P rtop x y :=
  ⟨x, empty, y, empty, (add_empty _).symm, (add_empty _).symm, hP, trivial⟩

/-- An under-approximate certificate survives adding further outcomes. -/
theorem oplus_top_mono {P : RAssn M α β} {x x' : M α} {y y' : M β}
    (h : oplus P rtop x y) (hx : Suboutcome x x') (hy : Suboutcome y y') :
    oplus P rtop x' y' := by
  obtain ⟨x₁, x₂, y₁, y₂, rfl, rfl, hP, _⟩ := h
  obtain ⟨x₃, rfl⟩ := hx
  obtain ⟨y₃, rfl⟩ := hy
  exact ⟨x₁, add x₂ x₃, y₁, add y₂ y₃, add_assoc _ _ _, add_assoc _ _ _, hP, trivial⟩

omit [OutcomeModel M] in
@[simp] theorem RAssn.swap_swap (P : RAssn M α β) : P.swap.swap = P := rfl

theorem RAssn.swap_oplus (P Q : RAssn M α β) :
    (oplus P Q).swap = oplus P.swap Q.swap := by
  funext y x
  apply propext
  constructor <;> rintro ⟨x₁, x₂, y₁, y₂, hx, hy, hP, hQ⟩ <;>
    exact ⟨y₁, y₂, x₁, x₂, hy, hx, hP, hQ⟩

end RelOL.Generic
