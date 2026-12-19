import RelationalOutcomeLogic.Algebra.Instances
import RelationalOutcomeLogic.Generic.Loops
import Mathlib.Data.Int.Basic
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Set.Lattice.Image

/-!
# Sets as outcomes

Program states, the powerset outcome model with Kleisli extension, loops in set
form, sets as Boolean weights, and error-propagating sequencing.
-/

universe u

/-! ## Program states -/

namespace RelOL

/-- A program state. -/
abbrev State := String → Int

end RelOL

/-!
## Sets as the reachability outcome model

`kleisli` is the model's sequencing, `∪` its addition, and `∅` divergence. Loops
are the generic ones; the lemmas below restate them in Set normal form.
-/

namespace RelOL

variable {α β γ : Type*}

/-- `k† m`: run `k` from every state of `m` and collect the outcomes. -/
def kleisli (k : α → Set β) (m : Set α) : Set β :=
  ⋃ x ∈ m, k x

@[simp] theorem mem_kleisli {k : α → Set β} {m : Set α} {y : β} :
    y ∈ kleisli k m ↔ ∃ x ∈ m, y ∈ k x := by
  simp [kleisli]

@[simp] theorem kleisli_empty (k : α → Set β) : kleisli k ∅ = ∅ := by
  simp [kleisli]

@[simp] theorem kleisli_singleton (k : α → Set β) (x : α) : kleisli k {x} = k x := by
  simp [kleisli]

@[simp] theorem kleisli_union (k : α → Set β) (m₁ m₂ : Set α) :
    kleisli k (m₁ ∪ m₂) = kleisli k m₁ ∪ kleisli k m₂ :=
  Set.biUnion_union m₁ m₂ k

@[simp] theorem kleisli_insert (k : α → Set β) (a : α) (m : Set α) :
    kleisli k (insert a m) = k a ∪ kleisli k m := by
  ext y; simp

@[simp] theorem kleisli_pointwise_union (k₁ k₂ : α → Set β) (m : Set α) :
    kleisli (fun x => k₁ x ∪ k₂ x) m = kleisli k₁ m ∪ kleisli k₂ m := by
  ext y; simp; grind

theorem kleisli_comp (k₁ : α → Set β) (k₂ : β → Set γ) (m : Set α) :
    kleisli k₂ (kleisli k₁ m) = kleisli (fun x => kleisli k₂ (k₁ x)) m := by
  ext z; simp [kleisli]

theorem kleisli_nonempty {k : α → Set β} {m : Set α} (hm : m.Nonempty)
    (h : ∀ x ∈ m, (k x).Nonempty) : (kleisli k m).Nonempty := by
  obtain ⟨x, hx⟩ := hm
  obtain ⟨y, hy⟩ := h x hx
  exact ⟨y, mem_kleisli.mpr ⟨x, hx, hy⟩⟩

/-- Sequencing preserves uniqueness even when one stage has no result. -/
theorem kleisli_subsingleton {m : Set α} {k : α → Set β} (hm : m.Subsingleton)
    (hk : ∀ a, (k a).Subsingleton) : (kleisli k m).Subsingleton := by
  intro x hx y hy
  obtain ⟨a, ha, hx⟩ := mem_kleisli.mp hx
  obtain ⟨b, hb, hy⟩ := mem_kleisli.mp hy
  obtain rfl := hm ha hb
  exact hk a hx hy

theorem kleisli_mono {k : α → Set β} {m₁ m₂ : Set α} (h : m₁ ⊆ m₂) :
    kleisli k m₁ ⊆ kleisli k m₂ :=
  Set.biUnion_mono h fun _ _ => subset_rfl

theorem kleisli_mono_fun {k₁ k₂ : α → Set β} (h : ∀ x, k₁ x ⊆ k₂ x) (m : Set α) :
    kleisli k₁ m ⊆ kleisli k₂ m :=
  Set.iUnion₂_mono fun i _ => h i

theorem kleisli_congr {k₁ k₂ : α → Set β} {m : Set α} (h : ∀ x ∈ m, k₁ x = k₂ x) :
    kleisli k₁ m = kleisli k₂ m := by
  ext y; simp; grind

theorem kleisli_iUnion {ι : Sort*} (k : α → Set β) (m : ι → Set α) :
    kleisli k (⋃ i, m i) = ⋃ i, kleisli k (m i) := by
  ext y; simp; grind

theorem kleisli_iUnion_fun {ι : Sort*} (k : ι → α → Set β) (m : Set α) :
    kleisli (fun x => ⋃ i, k i x) m = ⋃ i, kleisli (k i) m := by
  ext y; simp; grind

/-! ### The outcome model -/

instance setOutcomeModel : OutcomeModel (Set : Type u → Type u) where
  empty := ∅
  add := (· ∪ ·)
  pure a := {a}
  bind x k := kleisli k x
  add_assoc := Set.union_assoc
  add_comm := Set.union_comm
  empty_add := Set.empty_union
  add_empty := Set.union_empty
  pure_bind a k := kleisli_singleton k a
  bind_pure x := by ext a; simp
  bind_assoc x k l := kleisli_comp k l x
  empty_bind := kleisli_empty
  bind_empty x := by ext a; simp
  add_bind x y k := kleisli_union k x y
  bind_add x k l := kleisli_pointwise_union k l x

instance setIterationModel : IterationModel (Set : Type u → Type u) where
  empty_eq_bot := rfl
  add_mono := Set.union_subset_union
  add_iSup _ _ _ _ := iSup_sup_eq.symm
  bind_mono hxy hkl := (kleisli_mono hxy).trans (kleisli_mono_fun hkl _)
  bind_iSup_right x k _ := by
    change kleisli (⨆ n, k n) x = ⨆ n, kleisli (k n) x
    have : (⨆ n, k n) = fun a => ⋃ n, k n a := funext fun a => iSup_apply
    rw [this, kleisli_iUnion_fun]
    rfl

section Model

variable {α β : Type u}
open OutcomeModel

@[simp] theorem set_empty_eq : (empty : Set α) = ∅ := rfl
@[simp] theorem set_add_eq (x y : Set α) : add x y = x ∪ y := rfl
@[simp] theorem set_pure_eq (a : α) : (OutcomeModel.pure a : Set α) = {a} := rfl
/-- Set `bind` is `kleisli`. -/
@[simp] theorem set_bind_eq (x : Set α) (k : α → Set β) : bind x k = kleisli k x := rfl

/-- A set outcome is supported in `g` exactly when all its states satisfy `g`. -/
theorem set_supportedIn_iff {g : α → Prop} {x : Set α} :
    SupportedIn g x ↔ ∀ s ∈ x, g s := by
  classical
  have hf : filter g x = {s | s ∈ x ∧ g s} := by
    ext s
    simp only [filter, set_bind_eq, mem_kleisli, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, ha, hs⟩
      by_cases hg : g a <;> simp_all
    · rintro ⟨hs, hg⟩
      exact ⟨s, hs, by simp [hg]⟩
  rw [SupportedIn, hf]
  constructor
  · intro h s hs
    rw [← h] at hs
    exact hs.2
  · exact fun h => Set.ext fun s => ⟨fun hs => hs.1, fun hs => ⟨hs, h s hs⟩⟩

/-- Over sets, a suboutcome is a subset. -/
theorem set_suboutcome_iff {x y : Set α} : Suboutcome x y ↔ x ⊆ y :=
  ⟨by rintro ⟨z, rfl⟩; exact Set.subset_union_left,
    fun h => ⟨y, (Set.union_eq_self_of_subset_left h).symm⟩⟩

/-- Over sets, the countable outcome sum is the union. -/
theorem set_osum_eq (e : ℕ → Set α) : osum e = ⋃ n, e n := by
  apply Set.Subset.antisymm
  · refine Set.iUnion_subset fun n => ?_
    induction n with
    | zero => exact Set.empty_subset _
    | succ n ih => exact Set.union_subset ih (Set.subset_iUnion e n)
  · exact Set.iUnion_subset fun n =>
      (Set.subset_union_right : e n ⊆ psum e n ∪ e n).trans (Set.subset_iUnion (psum e) (n + 1))

end Model

/-! ### Loops -/

export Generic (loopIter loopSem loopIter_monotone loopSem_eq_iSup loopHom loopHom_apply
  loopSem_le loopSem_eq_lfp)

section Loops

variable {α : Type u}
attribute [local instance] Classical.propDecidable

@[simp] theorem loopIter_zero (b : α → Prop) (step : α → Set α) (s : α) :
    loopIter b step 0 s = ∅ := rfl

@[simp] theorem loopIter_succ_pos {b : α → Prop} {s : α} (h : b s) (step : α → Set α) (n : ℕ) :
    loopIter b step (n + 1) s = kleisli (loopIter b step n) (step s) :=
  Generic.loopIter_succ_pos h step n

@[simp] theorem loopIter_succ_neg {b : α → Prop} {s : α} (h : ¬ b s) (step : α → Set α)
    (n : ℕ) : loopIter b step (n + 1) s = {s} :=
  Generic.loopIter_succ_neg h step n

theorem loopIter_subset_loopSem (b : α → Prop) (step : α → Set α) (n : ℕ) (s : α) :
    loopIter b step n s ⊆ loopSem b step s :=
  Generic.loopIter_le_loopSem b step n s

theorem mem_loopSem {b : α → Prop} {step : α → Set α} {s t : α} :
    t ∈ loopSem b step s ↔ ∃ n, t ∈ loopIter b step n s :=
  Set.mem_iUnion

/-- One unfolding of the loop semantics. -/
theorem loopSem_unfold (b : α → Prop) (step : α → Set α) (s : α) :
    loopSem b step s = if b s then kleisli (loopSem b step) (step s) else {s} :=
  Generic.loopSem_unfold b step s

/-- A deterministic loop body gives at most one final state. A finite
witness on one side suffices for comparison to the full loop on the other. -/
theorem loopSem_subsingleton {b : α → Prop} {step : α → Set α}
    (det : ∀ s, (step s).Subsingleton) (s : α) : (loopSem b step s).Subsingleton := by
  intro t ht u hu
  rw [mem_loopSem] at ht
  obtain ⟨n, ht⟩ := ht
  induction n generalizing s with
  | zero => exact absurd ht (Set.notMem_empty _)
  | succ n ih =>
    rw [loopSem_unfold] at hu
    by_cases h : b s
    · rw [loopIter_succ_pos h] at ht
      rw [ite_eq_left h] at hu
      obtain ⟨x, hx, ht⟩ := mem_kleisli.mp ht
      obtain ⟨y, hy, hu⟩ := mem_kleisli.mp hu
      obtain rfl := det s hx hy
      exact ih x hu ht
    · rw [loopIter_succ_neg h] at ht
      rw [ite_eq_right h] at hu
      exact Set.subsingleton_singleton ht hu

end Loops

end RelOL

/-!
## Sets are reachability weights

`encode` reads a set as a Boolean weight. It is an order isomorphism and preserves
union, sequencing and full loops.
-/

namespace RelOL.SetEncoding

open RelOL.Algebra

variable {α β : Type u}

/-- A set as a Boolean weight. -/
def encode (m : Set α) : Weighted.Weight Reachability α := fun a => a ∈ m

/-- A Boolean weight as a set. -/
def decode (μ : Weighted.Weight Reachability α) : Set α :=
  {a | Reachability.holds (μ a)}

@[simp] theorem decode_encode (m : Set α) : decode (encode m) = m := rfl
@[simp] theorem encode_decode (μ : Weighted.Weight Reachability α) : encode (decode μ) = μ := rfl

/-- Boolean weights and sets have the same information order. -/
def orderIso : Set α ≃o Weighted.Weight Reachability α where
  toFun := encode
  invFun := decode
  left_inv := decode_encode
  right_inv := encode_decode
  map_rel_iff' := Iff.rfl

theorem encode_iSup {ι : Sort*} (m : ι → Set α) : encode (⨆ i, m i) = ⨆ i, encode (m i) :=
  orderIso.map_iSup m

@[simp] theorem encode_empty : encode (∅ : Set α) = 0 := rfl
@[simp] theorem encode_union (m n : Set α) : encode (m ∪ n) = encode m + encode n := rfl

/-- `encode m` is nonzero exactly on `m`. -/
@[simp] theorem encode_ne_zero_iff (m : Set α) (a : α) : encode m a ≠ 0 ↔ a ∈ m := by
  change ¬ ((a ∈ m) = False) ↔ a ∈ m
  simp

theorem encode_singleton (a : α) : encode {a} = Weighted.pure a := by
  classical
  funext b
  apply propext
  change (b = a) ↔ Reachability.holds (if b = a then 1 else 0)
  by_cases h : b = a <;> simp [h]

theorem encode_kleisli (m : Set α) (k : α → Set β) :
    encode (kleisli k m) = Weighted.bind (encode m) (fun a => encode (k a)) := by
  funext b
  apply propext
  change b ∈ kleisli k m ↔ ∃ a ∈ m, b ∈ k a
  exact mem_kleisli

theorem encode_loopIter (g : α → Prop) (k : α → Set α) (n : ℕ) (s : α) :
    encode (loopIter g k n s) = Generic.loopIter g (fun a => encode (k a)) n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    by_cases hs : g s
    · rw [loopIter_succ_pos hs, Generic.loopIter_succ_pos hs, encode_kleisli]
      exact congrArg (Weighted.bind (encode (k s))) (funext ih)
    · rw [loopIter_succ_neg hs, Generic.loopIter_succ_neg hs]
      exact encode_singleton s

/-- The Boolean scalar's full loop denotes exactly the original set of terminating outcomes. -/
theorem encode_loopSem (g : α → Prop) (k : α → Set α) (s : α) :
    encode (loopSem g k s) = Generic.loopSem g (fun a => encode (k a)) s := by
  change encode (⨆ n, loopIter g k n s) =
    ⨆ n, Generic.loopIter g (fun a => encode (k a)) n s
  rw [encode_iSup]
  simp only [encode_loopIter]

end RelOL.SetEncoding

/-! ## Set-valued sequencing and loops with propagated exceptions -/

namespace RelOL

attribute [local instance] Classical.propDecidable

/-! ### The error-propagating Kleisli step -/

/-- Error-propagating continuation: errors propagate verbatim, `ok` states continue. -/
def errK {ε σ τ : Type*} (k : σ → Set (Except ε τ)) : Except ε σ → Set (Except ε τ)
  | .error e => {.error e}
  | .ok s => k s

@[simp] theorem errK_ok {ε σ τ : Type*} {k : σ → Set (Except ε τ)} {s : σ} :
    errK k (.ok s) = k s := rfl

@[simp] theorem errK_error {ε σ τ : Type*} {k : σ → Set (Except ε τ)} {e : ε} :
    errK k (.error e) = {Except.error e} := rfl

theorem errK_nonempty {ε σ τ : Type*} {k : σ → Set (Except ε τ)}
    (hk : ∀ s, (k s).Nonempty) (a : Except ε σ) : (errK k a).Nonempty := by
  cases a with
  | error e => exact ⟨.error e, rfl⟩
  | ok s => exact hk s

/-- The error-propagating bind is associative (fails if the two cases are swapped). -/
theorem errK_assoc {ε σ τ υ : Type*} (k₁ : σ → Set (Except ε τ))
    (k₂ : τ → Set (Except ε υ)) (m : Set (Except ε σ)) :
    kleisli (errK k₂) (kleisli (errK k₁) m)
      = kleisli (errK fun s => kleisli (errK k₂) (k₁ s)) m := by
  rw [kleisli_comp]
  congr 1
  funext x
  cases x with
  | error e => simp
  | ok s => rfl

theorem errK_mono {ε σ τ : Type*} {k₁ k₂ : σ → Set (Except ε τ)}
    (h : ∀ s, k₁ s ⊆ k₂ s) (a : Except ε σ) : errK k₁ a ⊆ errK k₂ a := by
  cases a with
  | error e => exact fun x hx => hx
  | ok s => exact h s

/-- `errK` commutes with inhabited indexed unions of continuations. -/
theorem errK_iUnion {ε σ τ : Type*} {ι : Sort*} [Nonempty ι]
    (k : ι → σ → Set (Except ε τ)) (a : Except ε σ) :
    errK (fun s => ⋃ i, k i s) a = ⋃ i, errK (k i) a := by
  cases a with
  | error e => simp [errK_error, Set.iUnion_const]
  | ok s => simp only [errK_ok]

/-! ### Error-propagating while-loops -/

/-- Fuel-indexed truncation of an error-propagating while-loop. -/
noncomputable def errLoopIter {ε σ : Type*} (b : σ → Prop)
    (step : σ → Set (Except ε σ)) : ℕ → σ → Set (Except ε σ)
  | 0, _ => ∅
  | n + 1, s =>
      if b s then kleisli (errK (errLoopIter b step n)) (step s) else {.ok s}

@[simp] theorem errLoopIter_zero {ε σ : Type*} (b : σ → Prop)
    (step : σ → Set (Except ε σ)) (s : σ) : errLoopIter b step 0 s = ∅ := rfl

theorem errLoopIter_succ_pos {ε σ : Type*} {b : σ → Prop} {s : σ} (h : b s)
    (step : σ → Set (Except ε σ)) (n : ℕ) :
    errLoopIter b step (n + 1) s
      = kleisli (errK (errLoopIter b step n)) (step s) := by
  simp only [errLoopIter, ite_eq_left h]

theorem errLoopIter_succ_neg {ε σ : Type*} {b : σ → Prop} {s : σ} (h : ¬ b s)
    (step : σ → Set (Except ε σ)) (n : ℕ) :
    errLoopIter b step (n + 1) s = {.ok s} := by
  simp only [errLoopIter, ite_eq_right h]

/-- Semantics of an error-propagating `while`. -/
noncomputable def errLoopSem {ε σ : Type*} (b : σ → Prop)
    (step : σ → Set (Except ε σ)) (s : σ) : Set (Except ε σ) :=
  ⋃ n, errLoopIter b step n s

theorem errLoopIter_subset_errLoopSem {ε σ : Type*} (b : σ → Prop)
    (step : σ → Set (Except ε σ)) (n : ℕ) (s : σ) :
    errLoopIter b step n s ⊆ errLoopSem b step s :=
  Set.subset_iUnion (fun n => errLoopIter b step n s) n

/-- The fixpoint unrolling equation for error-propagating loops. -/
theorem errLoopSem_unfold {ε σ : Type*} (b : σ → Prop)
    (step : σ → Set (Except ε σ)) (s : σ) :
    errLoopSem b step s
      = if b s then kleisli (errK (errLoopSem b step)) (step s) else {.ok s} := by
  by_cases h : b s
  · rw [ite_eq_left h]
    unfold errLoopSem
    have : (errK fun t => ⋃ n, errLoopIter b step n t)
        = fun a => ⋃ n, errK (errLoopIter b step n) a := by
      funext a; exact errK_iUnion _ a
    rw [this, kleisli_iUnion_fun]
    ext t
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨n, ht⟩
      cases n with
      | zero => simp at ht
      | succ n => rw [errLoopIter_succ_pos h] at ht; exact ⟨n, ht⟩
    · rintro ⟨n, ht⟩
      exact ⟨n + 1, by rw [errLoopIter_succ_pos h]; exact ht⟩
  · rw [ite_eq_right h]
    unfold errLoopSem
    ext t
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨n, ht⟩
      cases n with
      | zero => simp at ht
      | succ n => rwa [errLoopIter_succ_neg h] at ht
    · exact fun ht => ⟨1, by rwa [errLoopIter_succ_neg h]⟩

theorem errLoopSem_pos {ε σ : Type*} {b : σ → Prop} {s : σ} (h : b s)
    (step : σ → Set (Except ε σ)) :
    errLoopSem b step s = kleisli (errK (errLoopSem b step)) (step s) := by
  rw [errLoopSem_unfold, ite_eq_left h]

theorem errLoopSem_neg {ε σ : Type*} {b : σ → Prop} {s : σ} (h : ¬ b s)
    (step : σ → Set (Except ε σ)) :
    errLoopSem b step s = {.ok s} := by
  rw [errLoopSem_unfold, ite_eq_right h]

/-- An exception exits a loop immediately. Ordinary states test the original guard. -/
def errGuard {ε σ : Type*} (b : σ → Prop) : Except ε σ → Prop
  | .error _ => False
  | .ok s => b s

/-- Error-propagating loops are ordinary loops over an extended state space.
The two fuel counters may differ when the last step raises an exception. -/
theorem errLoopSem_eq_loopSem {ε σ : Type*} (b : σ → Prop)
    (step : σ → Set (Except ε σ)) (s : σ) :
    errLoopSem b step s = loopSem (errGuard b) (errK step) (.ok s) := by
  apply Set.Subset.antisymm
  · refine Set.iUnion_subset fun n => ?_
    induction n generalizing s with
    | zero => exact Set.empty_subset _
    | succ n ih =>
      rw [loopSem_unfold]
      by_cases h : b s
      · rw [errLoopIter_succ_pos h, ite_eq_left (show errGuard b (.ok s : Except ε σ) from h)]
        apply kleisli_mono_fun
        intro a
        cases a with
        | ok t => exact ih t
        | error e => rw [loopSem_unfold]; simp [errGuard]
      · simp [errLoopIter_succ_neg h, errGuard, h]
  · suffices loopSem (errGuard b) (errK step) ≤ errK (errLoopSem b step) from this (.ok s)
    apply loopSem_le
    intro a
    cases a with
    | error e => simp [loopHom_apply, errGuard]
    | ok t =>
      rw [loopHom_apply, errK_ok, errK_ok, errLoopSem_unfold b step t]
      exact le_rfl

end RelOL
