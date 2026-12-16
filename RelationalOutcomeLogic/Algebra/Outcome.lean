import Mathlib.Logic.Function.Basic
import Mathlib.Order.FixedPoints

/-!
# Outcome models

An outcome model says what a run produces: `bind` sequences runs and `add`
combines alternative outcomes. An iteration model adds the order, suprema and
countable sums that loops need.
-/

universe u v

/-!
## Shared additive outcome semantics

The model consists of a commutative additive outcome monoid and Kleisli sequencing.
The operations are explicit: sets use union and weights use addition, without
installing competing `Add` instances. Idempotence, scalar multiplication, order,
normalization, and infinite iteration are deliberately not assumed here.
-/

namespace RelOL

/-- The algebra needed by the common structural relational outcome rules. -/
class OutcomeModel (M : Type u → Type v) where
  empty : {α : Type u} → M α
  add : {α : Type u} → M α → M α → M α
  pure : {α : Type u} → α → M α
  bind : {α β : Type u} → M α → (α → M β) → M β
  add_assoc : ∀ {α} (x y z : M α), add (add x y) z = add x (add y z)
  add_comm : ∀ {α} (x y : M α), add x y = add y x
  empty_add : ∀ {α} (x : M α), add empty x = x
  add_empty : ∀ {α} (x : M α), add x empty = x
  pure_bind : ∀ {α β} (a : α) (k : α → M β), bind (pure a) k = k a
  bind_pure : ∀ {α} (x : M α), bind x pure = x
  bind_assoc : ∀ {α β γ} (x : M α) (k : α → M β) (l : β → M γ),
    bind (bind x k) l = bind x (fun a => bind (k a) l)
  empty_bind : ∀ {α β} (k : α → M β), bind empty k = empty
  bind_empty : ∀ {α β} (x : M α), bind x (fun _ => (empty : M β)) = empty
  add_bind : ∀ {α β} (x y : M α) (k : α → M β),
    bind (add x y) k = add (bind x k) (bind y k)
  bind_add : ∀ {α β} (x : M α) (k l : α → M β),
    bind x (fun a => add (k a) (l a)) = add (bind x k) (bind x l)

namespace OutcomeModel

variable {M : Type u → Type v} [OutcomeModel M]
variable {α β γ : Type u}

attribute [simp] empty_add add_empty pure_bind bind_pure empty_bind bind_empty

/-- The additive order is available without choosing an ambient order on outcomes. -/
def Suboutcome (x y : M α) : Prop := ∃ z, y = add x z

theorem Suboutcome.refl (x : M α) : Suboutcome x x :=
  ⟨empty, (add_empty x).symm⟩

theorem Suboutcome.trans {x y z : M α} (hxy : Suboutcome x y)
    (hyz : Suboutcome y z) : Suboutcome x z := by
  obtain ⟨a, rfl⟩ := hxy
  obtain ⟨b, rfl⟩ := hyz
  exact ⟨add a b, add_assoc _ _ _⟩

theorem Suboutcome.bind {x y : M α} (h : Suboutcome x y) (k : α → M β) :
    Suboutcome (bind x k) (bind y k) := by
  obtain ⟨z, rfl⟩ := h
  exact ⟨OutcomeModel.bind z k, add_bind _ _ _⟩

/-- Sequencing preserves an additive remainder in each continuation. -/
theorem Suboutcome.bind_right (x : M α) {k l : α → M β}
    (h : ∀ a, Suboutcome (k a) (l a)) :
    Suboutcome (OutcomeModel.bind x k) (OutcomeModel.bind x l) := by
  unfold Suboutcome at h
  obtain ⟨rest, hrest⟩ := Classical.axiomOfChoice h
  exact ⟨OutcomeModel.bind x rest, by rw [← bind_add, ← funext hrest]⟩

/-- Mapping observations is just sequencing with pure outcomes. -/
def map (f : α → β) (x : M α) : M β := bind x (fun a => pure (f a))

@[simp] theorem map_pure (f : α → β) (a : α) : map f (pure a : M α) = pure (f a) :=
  pure_bind _ _

@[simp] theorem map_id (x : M α) : map id x = x := bind_pure _

theorem map_comp (f : α → β) (g : β → γ) (x : M α) :
    map g (map f x) = map (g ∘ f) x := by
  simp [map, bind_assoc]

theorem map_add (f : α → β) (x y : M α) :
    map f (add x y) = add (map f x) (map f y) := add_bind _ _ _

open Classical in
/-- The part of an outcome whose values satisfy `g`. -/
noncomputable def filter (g : α → Prop) (x : M α) : M α :=
  bind x (fun a => if g a then pure a else empty)

/-- Every value of the outcome satisfies `g`. -/
def SupportedIn (g : α → Prop) (x : M α) : Prop := filter g x = x

/-- Every outcome splits into exactly the parts passing and failing a guard. -/
theorem filter_partition (g : α → Prop) (x : M α) :
    add (filter g x) (filter (fun a => ¬ g a) x) = x := by
  classical
  unfold filter
  rw [← bind_add]
  refine Eq.trans (congrArg (bind x) ?_) (bind_pure x)
  funext a
  by_cases ha : g a <;> simp [ha]

/-- The retained part of an outcome satisfies the guard. -/
theorem supportedIn_filter (g : α → Prop) (x : M α) : SupportedIn g (filter g x) := by
  classical
  unfold SupportedIn filter
  rw [bind_assoc]
  congr 1
  funext a
  by_cases ha : g a <;> simp [ha]

/-- A weaker guard still holds throughout the outcome. -/
theorem SupportedIn.mono {g h : α → Prop} {x : M α} (hx : SupportedIn g x)
    (imp : ∀ a, g a → h a) : SupportedIn h x := by
  classical
  rw [← hx]
  unfold SupportedIn filter
  rw [bind_assoc]
  congr 1
  funext a
  by_cases ha : g a
  · simp [ha, imp a ha]
  · simp [ha]

/-- A guard shared by both pieces holds on their sum. -/
theorem SupportedIn.add {g : α → Prop} {x y : M α} (hx : SupportedIn g x)
    (hy : SupportedIn g y) : SupportedIn g (OutcomeModel.add x y) :=
  (add_bind x y _).trans (congrArg₂ OutcomeModel.add hx hy)

end OutcomeModel
end RelOL

/-!
## Ordered outcome models for iteration

The shared loop construction needs a bottom outcome, monotone sequencing and
addition, and preservation of increasing limits by addition and by the
continuation. It does not assume idempotent outcome addition or preservation of
arbitrary suprema.

`osum` is the countable outcome sum: the limit of the finite partial sums.
-/

namespace RelOL

/-- Outcome models with complete lattices of outcomes in which `add` and `bind` are monotone and
preserve increasing suprema. Loops are least fixed points here. -/
class IterationModel (M : Type u → Type v) [OutcomeModel M]
    [∀ α, CompleteLattice (M α)] : Prop where
  empty_eq_bot {α : Type u} : (OutcomeModel.empty : M α) = ⊥
  add_mono {α : Type u} {x x' y y' : M α} :
    x ≤ x' → y ≤ y' → OutcomeModel.add x y ≤ OutcomeModel.add x' y'
  add_iSup {α : Type u} (f g : ℕ → M α) (hf : Monotone f) (hg : Monotone g) :
    OutcomeModel.add (⨆ n, f n) (⨆ n, g n) = ⨆ n, OutcomeModel.add (f n) (g n)
  bind_mono {α β : Type u} {x y : M α} {k l : α → M β} :
    x ≤ y → k ≤ l → OutcomeModel.bind x k ≤ OutcomeModel.bind y l
  bind_iSup_right {α β : Type u} (x : M α) (k : ℕ → α → M β)
      (hk : Monotone k) :
    OutcomeModel.bind x (⨆ n, k n) = ⨆ n, OutcomeModel.bind x (k n)

namespace OutcomeModel

variable {M : Type u → Type v} [OutcomeModel M] {α : Type u}

/-- The sum of the first `n` outcomes of a sequence. -/
def psum (f : ℕ → M α) : ℕ → M α
  | 0 => empty
  | n + 1 => add (psum f n) (f n)

@[simp] theorem psum_zero (f : ℕ → M α) : psum f 0 = empty := rfl

theorem psum_succ (f : ℕ → M α) (n : ℕ) : psum f (n + 1) = add (psum f n) (f n) := rfl

variable [∀ α, CompleteLattice (M α)]

/-- Countable outcome sum, as the limit of its partial sums. -/
def osum (f : ℕ → M α) : M α := ⨆ n, psum f n

theorem psum_monotone [IterationModel M] (f : ℕ → M α) : Monotone (psum f) := by
  refine monotone_nat_of_le_succ fun n => ?_
  calc
    psum f n = add (psum f n) empty := (add_empty _).symm
    _ ≤ add (psum f n) (f n) := by
      refine IterationModel.add_mono le_rfl ?_
      rw [IterationModel.empty_eq_bot]
      exact bot_le

end OutcomeModel

end RelOL
