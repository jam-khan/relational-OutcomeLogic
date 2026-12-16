import RelationalOutcomeLogic.Subsumption

/-!
# Small Set examples

Splitting a choice, witnessing an early exit, an asynchronous countdown,
and the allocation example of Outcome Logic.
-/

/-! ## Choice creates an `⊕`, only Split can open it -/

namespace RelOL

example :
    ⦃⌈True⌉⦄
      (x ::= 1) + (x ::= 2) ;; y ::= x ~ (x ::= 1) + (x ::= 2) ;; y ::= x
    ⦃⌈y = 1 ∧ y' = 1⌉ ⊕ₒ ⌈y = 2 ∧ y' = 2⌉⦄ := by
  have d₁ : ⦃⌈True⌉⦄ x ::= 1 ~ x ::= 1 ⦃⌈x = 1 ∧ x' = 1⌉⦄ :=
    quad_consequence (fun _ _ h => ⟨h.1, h.2.1, by simp⟩) (quad_assign "x" "x" _ _) fun _ _ h => h
  have d₂ : ⦃⌈True⌉⦄ x ::= 2 ~ x ::= 2 ⦃⌈x = 2 ∧ x' = 2⌉⦄ :=
    quad_consequence (fun _ _ h => ⟨h.1, h.2.1, by simp⟩) (quad_assign "x" "x" _ _) fun _ _ h => h
  have e₁ : ⦃⌈x = 1 ∧ x' = 1⌉⦄ y ::= x ~ y ::= x ⦃⌈y = 1 ∧ y' = 1⌉⦄ :=
    quad_consequence
      (fun _ _ h => ⟨h.1, h.2.1, fun s hs s' hs' => by simpa using h.2.2 s hs s' hs'⟩)
      (quad_assign "y" "y" _ _) fun _ _ h => h
  have e₂ : ⦃⌈x = 2 ∧ x' = 2⌉⦄ y ::= x ~ y ::= x ⦃⌈y = 2 ∧ y' = 2⌉⦄ :=
    quad_consequence
      (fun _ _ h => ⟨h.1, h.2.1, fun s hs s' hs' => by simpa using h.2.2 s hs s' hs'⟩)
      (quad_assign "y" "y" _ _) fun _ _ h => h
  exact quad_seq (quad_choice d₁ d₂) (quad_split e₁ e₂)

/-- Two guard tests witness an exit even though the body may keep retrying.
The split keeps the exiting branch and allows any outcome from the other branch. -/
theorem retry_exit_derivation :
    Generic.Derives (exactly ({true} : Set Bool) {true})
      (.while (· = true) (.act fun _ => {false, true}))
      (.while (· = true) (.act fun _ => {false, true}))
      (oplus (exactly {false} {false}) rtop) := by
  apply Generic.Derives.fuel 2 2
  simp only [Generic.Cmd.truncate]
  apply Generic.Derives.ite_pos
  · rintro _ _ ⟨rfl, rfl⟩
    simp [set_supportedIn_iff]
  refine .seq (Q := oplus (exactly {false} {false}) (exactly {true} {true})) ?_ ?_
  · apply Generic.Derives.act
    rintro _ _ ⟨rfl, rfl⟩
    simp only [set_bind_eq, kleisli_singleton]
    exact oplus_intro (exactly_self _ _) (exactly_self _ _)
  · refine .split (.ite_neg ?_ (.skip _)) (.top _ _ _)
    rintro _ _ ⟨rfl, rfl⟩
    simp [set_supportedIn_iff]

end RelOL

/-!
## A Set client with different iteration counts

The first loop counts down by one, the second by two. Joint steps create at most
one unit of lag, which a left-only step removes. Each schedule field is a coupling
of two singletons.
-/

namespace RelOL.SetAsyncExamples

def aligned (a b : ℕ) : Prop := b ≤ a ∧ a ≤ b + 1

def mode (p : ℕ × ℕ) : AsyncMode :=
  if p.1 = 0 then .done else if p.1 = p.2 then .both else .left

/-- A local mixed schedule; its fields mention only one-step outcomes. -/
def schedule : SetAsyncSchedule aligned (fun n => 0 < n) (fun n => 0 < n)
    (fun n => {n - 1}) (fun n => {n - 2}) where
  mode := mode
  rank := fun p => p.1 - p.2
  guards := by
    intro a b hab
    simp only [aligned] at hab
    unfold mode
    dsimp only
    split_ifs <;> omega
  left := by
    intro a b hab hm
    unfold mode at hm
    dsimp only at hm
    split_ifs at hm
    simp only [couple_singleton_iff, aligned] at hab ⊢
    omega
  right := by
    intro a b _ hm
    unfold mode at hm
    dsimp only at hm
    split_ifs at hm
  both := by
    intro a b hab hm
    unfold mode at hm
    dsimp only at hm
    split_ifs at hm
    simp only [couple_singleton_iff, aligned] at hab ⊢
    omega

/-- All natural starting counts, including odd bounds, are related by the mixed rule. -/
theorem countdown_different_strides (n : ℕ) :
    couple (fun a b => a = 0 ∧ b = 0)
      (loopSem (fun a => 0 < a) (fun a => {a - 1}) n)
      (loopSem (fun b => 0 < b) (fun b => {b - 2}) n) := by
  have hc := schedule.couples (a := n) (b := n) (show aligned n n by constructor <;> omega)
  apply couple_mono (fun a b hp => ?_) _ _ hc
  exact ⟨by omega, by omega⟩

/-- The selector really uses joint, one-sided, and exit modes on reachable pairs. -/
theorem three_modes : mode (2, 2) = .both ∧ mode (1, 0) = .left ∧ mode (0, 0) = .done := by
  decide

end RelOL.SetAsyncExamples

/-! ## Unary sanity check: the malloc example of Outcome Logic -/

namespace OL

open RelOL

/-- Allocation succeeds (`p := 1`) or fails (`p := 0`). -/
def mallocProg : Cmd := (p ::= 1) + (p ::= 0)

theorem assign_const_spec (x : String) (v : Int) :
    ⦅⌜True⌝⦆ ↑x ::= ↑(fun _ => v) ⦅⌜fun s => s x = v⌝⦆ := by
  rintro m ⟨hne, -⟩
  rw [semLift_assign]
  exact ⟨hne.image _, by rintro _ ⟨s, -, rfl⟩; simp⟩

theorem malloc_spec : ⦅⌜True⌝⦆ mallocProg ⦅⌜p = 1⌝ ⊕ᵤ ⌜p = 0⌝⦆ :=
  triple_choice (assign_const_spec "p" 1) (assign_const_spec "p" 0)

/-- Success is genuinely reachable: under-approximation extracted from the OL spec. -/
theorem malloc_reaches_one (m : Set State) (hm : m.Nonempty) :
    ∃ t ∈ semLift mallocProg m, t "p" = 1 :=
  true_positivesU (oplusU_drop (malloc_spec m ⟨hm, fun _ _ => trivial⟩))

end OL
