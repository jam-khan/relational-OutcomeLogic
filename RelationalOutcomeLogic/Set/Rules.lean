import RelationalOutcomeLogic.Generic.Refutation
import RelationalOutcomeLogic.Generic.Asynchronous
import RelationalOutcomeLogic.Generic.Execution
import RelationalOutcomeLogic.Set.Language

/-!
# Set rules

The generic rules specialized to sets, assignment, one-sided choice,
couplings and asynchronous loops.
-/

universe u

/-!
## Proof rules for the Set instance

The structural and command rules are the generic ones, exported below; their guard
premises use `SupportedIn`, which `set_supportedIn_iff` reads as `∀ s ∈ m, b s`.
Indexed splitting uses union. One-sided choice uses idempotence of union.
-/

namespace RelOL

export Generic (quadSem_consequence quadSem_swap quadSem_seq quadSem_split quadSem_rtop
  quadSem_rbot quadSem_conj quadSem_disj quadSem_exists quad_consequence quad_swap quad_split
  quad_rtop quad_empty quad_empty_left quad_abort quad_disj refute_quad falsification denial
  SumConverges)

export Generic.Cmd (quad_skip quad_seq quad_choice quad_ite_pos quad_ite_neg quad_ite
  quad_ite_left_pos quad_ite_left_neg quad_while_unroll_left quad_while_unroll_right
  quad_diverge_left quad_while_left quad_while_fam quad_while_inv)

variable {α β γ δ : Type u}

/-- Split∞: infinitary `⊕` over lifts that preserve unions. -/
theorem quadSem_splitFam {ι : Type*} {F : Set α → Set γ} {G : Set β → Set δ}
    {φ : ι → RAssn α β} {ψ : ι → RAssn γ δ}
    (hF : ∀ f : ι → Set α, F (⋃ i, f i) = ⋃ i, F (f i))
    (hG : ∀ g : ι → Set β, G (⋃ i, g i) = ⋃ i, G (g i))
    (h : ∀ i, ⟪φ i⟫ F , G ⟪ψ i⟫) : ⟪oplusFam φ⟫ F , G ⟪oplusFam ψ⟫ :=
  Generic.quadSem_splitFam hF hG h

/-- Indexed splitting for Set commands follows from preservation of unions. -/
theorem Generic.Derives.split_set {ι : Type u} {P Q : ι → RelOL.RAssn α β}
    {c : Generic.Cmd Set α} {d : Generic.Cmd Set β}
    (proofs : ∀ i, Generic.Derives (P i) c d (Q i)) :
    Generic.Derives (RelOL.oplusFam P) c d (RelOL.oplusFam Q) :=
  Generic.Derives.splitFam kleisli_iUnion kleisli_iUnion proofs

section Commands

variable {R R' S S' T R₁ R₂ S₁ S₂ : RAssn State State} {c c' d c₁ c₂ c₁' c₂' : Cmd}
  {b b' : State → Prop}

/-- Indexed split rule. -/
theorem quad_splitFam {ι : Type*} {φ ψ : ι → RAssn State State}
    (h : ∀ i, ⦃φ i⦄ c ~ c' ⦃ψ i⦄) : ⦃oplusFam φ⦄ c ~ c' ⦃oplusFam ψ⦄ :=
  quadSem_splitFam (fun f => kleisli_iUnion _ f) (fun g => kleisli_iUnion _ g) h

/-! ### Assignment -/

/-- Assignment, backward form, for an arbitrary postcondition. -/
theorem quad_assign_any (S : RAssn State State) (x x' : String) (e e' : State → Int) :
    ⦃fun m m' => S ((fun s => Function.update s x (e s)) '' m)
        ((fun s => Function.update s x' (e' s)) '' m')⦄
      ↑x ::= ↑e ~ ↑x' ::= ↑e'
    ⦃S⦄ :=
  quad_of fun m m' h => by rwa [semLift_assign, semLift_assign]

/-- Two-sided assignment rule. -/
theorem quad_assign {r : State → State → Prop} (x x' : String) (e e' : State → Int) :
    ⦃⌈fun s s' => r (Function.update s x (e s)) (Function.update s' x' (e' s'))⌉⦄
      ↑x ::= ↑e ~ ↑x' ::= ↑e'
    ⦃⌈r⌉⦄ := by
  refine quad_consequence ?_ (quad_assign_any _ x x' e e') fun _ _ h => h
  rintro m m' ⟨hne, hne', hall⟩
  refine ⟨hne.image _, hne'.image _, ?_⟩
  rintro _ ⟨s, hs, rfl⟩ _ ⟨s', hs', rfl⟩
  exact hall s hs s' hs'

/-- Left assignment rule. -/
theorem quad_assign_left {r : State → State → Prop} (x : String) (e : State → Int) :
    ⦃⌈fun s s' => r (Function.update s x (e s)) s'⌉⦄ ↑x ::= ↑e ~ SKIP ⦃⌈r⌉⦄ := by
  refine quad_of ?_
  rintro m m' ⟨hne, hne', hall⟩
  rw [semLift_assign, semLift_skip]
  refine ⟨hne.image _, hne', ?_⟩
  rintro _ ⟨s, hs, rfl⟩ t' ht'
  exact hall s hs t' ht'

/-! ### One-sided choice -/

/-- Semantic extension rule for one-sided choice using idempotence `X = X ∪ X`. -/
theorem quad_choice_left (h₁ : ⦃R⦄ c₁ ~ c' ⦃S₁⦄) (h₂ : ⦃R⦄ c₂ ~ c' ⦃S₂⦄) :
    ⦃R⦄ c₁ + c₂ ~ c' ⦃S₁ ⊕ₒ S₂⦄ := by
  refine quad_of fun m m' hm => ?_
  rw [Cmd.add_def, semLift_choice, ← Set.union_self (semLift c' m')]
  exact oplus_intro (quad_apply h₁ hm) (quad_apply h₂ hm)

/-- Right choice rule. -/
theorem quad_choice_right (h₁ : ⦃R⦄ c ~ c₁' ⦃S₁⦄) (h₂ : ⦃R⦄ c ~ c₂' ⦃S₂⦄) :
    ⦃R⦄ c ~ c₁' + c₂' ⦃S₁ ⊕ₒ S₂⦄ := by
  have h := quad_swap (quad_choice_left (quad_swap h₁) (quad_swap h₂))
  rwa [Generic.RAssn.swap_swap, Generic.RAssn.swap_oplus, Generic.RAssn.swap_swap,
    Generic.RAssn.swap_swap] at h

/-- A quadruple survives adding branches once `⊕ ⊤` drops the new outcomes. -/
theorem quad_underapprox (h : ⦃R⦄ c ~ c' ⦃S⦄) : ⦃R⦄ c + d ~ c' ⦃S ⊕ₒ ⊤ₒ⦄ :=
  quad_choice_left h (quad_rtop R _ _)

/-! ### Fuel -/

/-- Fuel: an `⊕ ⊤` certificate on truncated loops transfers to the full loops. -/
theorem quad_while_fuel (n n' : ℕ)
    (h : ⟪R⟫ kleisli (loopIter b (sem c) n) , kleisli (loopIter b' (sem c') n') ⟪S ⊕ₒ ⊤ₒ⟫) :
    ⦃R⦄ WHILE ↑b DO c END ~ WHILE ↑b' DO c' END ⦃S ⊕ₒ ⊤ₒ⦄ :=
  Generic.Cmd.quad_while_fuel n n' h

end Commands

/-! ### Coupling tier -/

/-- Statewise bitotal couplings suffice for a derivation between Set actions. -/
theorem Generic.Derives.couple_set_act {R S : α → β → Prop}
    {k : α → Set α} {l : β → Set β}
    (step : ∀ a b, R a b → RelOL.couple S (k a) (l b)) :
    Generic.Derives (RelOL.couple R) (.act k) (.act l) (RelOL.couple S) :=
  .act (fun _ _ hp => couple_bind hp step)

/-- Bitotal coupling of deterministic updates follows by substitution. -/
theorem Generic.Derives.couple_set_assign {R S : α → β → Prop} {f : α → α} {g : β → β}
    (step : ∀ a b, R a b → S (f a) (g b)) :
    Generic.Derives (RelOL.couple R) (.assign f) (.assign g) (RelOL.couple S) :=
  couple_set_act fun a b h => couple_singleton_iff.mpr (step a b h)

/-- C-Lift: over Kleisli lifts a coupling quadruple is exactly its singleton instances. -/
theorem quadSem_couple_lift_iff {r : α → β → Prop} {r' : γ → δ → Prop}
    {k : α → Set γ} {k' : β → Set δ} :
    ⟪couple r⟫ kleisli k , kleisli k' ⟪couple r'⟫ ↔ ∀ x y, r x y → couple r' (k x) (k' y) := by
  refine ⟨fun h x y hr => ?_, fun h _ _ hm => couple_bind hm h⟩
  have := h {x} {y} (couple_singleton_iff.mpr hr)
  rwa [kleisli_singleton, kleisli_singleton] at this

/-- A lifted left-coupling quadruple holds iff it holds pointwise. -/
theorem quadSem_coupleL_lift_iff {r : α → β → Prop} {r' : γ → δ → Prop}
    {k : α → Set γ} {k' : β → Set δ} :
    ⟪coupleL r⟫ kleisli k , kleisli k' ⟪coupleL r'⟫ ↔
      ∀ x y, r x y → coupleL r' (k x) (k' y) := by
  refine ⟨fun h x y hr => ?_, fun h _ _ hm => coupleL_bind hm h⟩
  have := h {x} {y} (coupleL_singleton_iff.mpr hr)
  rwa [kleisli_singleton, kleisli_singleton] at this

/-- A lifted atom quadruple holds iff it holds pointwise. -/
theorem quadSem_atom_iff {r : α → β → Prop} {r' : γ → δ → Prop}
    {k : α → Set γ} {k' : β → Set δ} :
    ⟪atom r⟫ kleisli k , kleisli k' ⟪atom r'⟫ ↔ ∀ x y, r x y → atom r' (k x) (k' y) := by
  constructor
  · intro h x y hr
    have := h {x} {y} (atom_singleton_iff.mpr hr)
    rwa [kleisli_singleton, kleisli_singleton] at this
  · rintro h m m' ⟨⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩, hall⟩
    obtain ⟨⟨t, ht⟩, ⟨t', ht'⟩, -⟩ := h x₀ y₀ (hall x₀ hx₀ y₀ hy₀)
    refine ⟨⟨t, mem_kleisli.mpr ⟨x₀, hx₀, ht⟩⟩, ⟨t', mem_kleisli.mpr ⟨y₀, hy₀, ht'⟩⟩, ?_⟩
    intro u hu v hv
    obtain ⟨x, hx, hu⟩ := mem_kleisli.mp hu
    obtain ⟨y, hy, hv⟩ := mem_kleisli.mp hv
    exact (h x y (hall x hx y hy)).2.2 u hu v hv

/-- A strong product judgment on singleton inputs provides a matching
partner for every outcome. Lift the result to all bitotally coupled inputs. -/
theorem quadSem_couple_of_atom {r : α → β → Prop} {s : γ → δ → Prop}
    {k : α → Set γ} {l : β → Set δ}
    (h : quadSem (kleisli k) (kleisli l) (atom r) (atom s)) :
    quadSem (kleisli k) (kleisli l) (couple r) (couple s) :=
  quadSem_couple_lift_iff.mpr fun x y hr => couple_of_atom _ _ (quadSem_atom_iff.mp h x y hr)

/-- Check a product atom on each pair of states after certified execution. -/
theorem Generic.Executes.atom {R S : α → β → Prop}
    {c : Generic.Cmd Set α} {d : Generic.Cmd Set β} {k : α → Set α} {l : β → Set β}
    (left : Generic.Executes c k) (right : Generic.Executes d l)
    (check : ∀ a b, R a b → RelOL.atom S (k a) (l b)) :
    Generic.Derives (RelOL.atom R) c d (RelOL.atom S) :=
  left.derive right (quadSem_atom_iff.mpr check)

/-- Two deterministic updates reduce a product atom to a statewise implication. -/
theorem Generic.Derives.assign_atom {R S : α → β → Prop} {f : α → α} {g : β → β}
    (step : ∀ a b, R a b → S (f a) (g b)) :
    Generic.Derives (atom R : RelOL.RAssn α β) (.assign f) (.assign g) (atom S) :=
  .act (quadSem_atom_iff.mpr fun a b r => atom_singleton_iff.mpr (step a b r))

/-- Substitute the updates in the target relation to infer a sequencing premise. -/
theorem Generic.Derives.seq_assign_atom {P : RelOL.RAssn α β} {S : α → β → Prop}
    {c : Generic.Cmd Set α} {d : Generic.Cmd Set β} {f : α → α} {g : β → β}
    (first : Generic.Derives P c d (atom fun a b => S (f a) (g b))) :
    Generic.Derives P (.seq c (.assign f)) (.seq d (.assign g)) (atom S) :=
  .seq first (.assign_atom fun _ _ h => h)

section Coupling

variable {r r' : State → State → Prop} {c c' c₁ c₂ c₁' c₂' : RelOL.Cmd} {b b' : State → Prop}

/-- A coupling quadruple holds iff it holds from every related pair of states. -/
theorem quad_couple_lift_iff :
    ⦃couple r⦄ c ~ c' ⦃couple r'⦄ ↔ ∀ s s', r s s' → couple r' (sem c s) (sem c' s') :=
  quadSem_couple_lift_iff

/-- A left-coupling quadruple holds iff it holds from every related pair of states. -/
theorem quad_coupleL_lift_iff :
    ⦃coupleL r⦄ c ~ c' ⦃coupleL r'⦄ ↔ ∀ s s', r s s' → coupleL r' (sem c s) (sem c' s') :=
  quadSem_coupleL_lift_iff

/-- An atom quadruple holds iff it holds from every related pair of states. -/
theorem quad_atom_iff :
    ⦃atom r⦄ c ~ c' ⦃atom r'⦄ ↔ ∀ s s', r s s' → atom r' (sem c s) (sem c' s') :=
  quadSem_atom_iff

/-- Bitotal = left-total ∧ right-total; the two directions may use different mid-relations. -/
theorem quad_couple_of_LR (hL : ⦃coupleL r⦄ c ~ c' ⦃coupleL r'⦄)
    (hR : ⦃coupleR r⦄ c ~ c' ⦃coupleR r'⦄) : ⦃couple r⦄ c ~ c' ⦃couple r'⦄ :=
  fun m m' hm => ⟨hL m m' hm.1, hR m m' hm.2⟩

/-- An unsatisfiable coupling holds only of `(∅, ∅)`, from which every coupling follows. -/
theorem quad_couple_false {p : State → State → Prop} (hp : ∀ s s', ¬ p s s') :
    ⦃couple p⦄ c ~ c' ⦃couple r'⦄ :=
  quad_couple_lift_iff.mpr fun s s' h => (hp s s' h).elim

/-- Assignment rule for couplings. -/
theorem quad_assign_couple (x x' : String) (e e' : State → Int) :
    ⦃couple fun s s' => r (Function.update s x (e s)) (Function.update s' x' (e' s'))⦄
      ↑x ::= ↑e ~ ↑x' ::= ↑e'
    ⦃couple r⦄ :=
  quad_couple_lift_iff.mpr fun s s' hr => by
    rw [sem_assign, sem_assign]
    exact couple_singleton_iff.mpr hr

private theorem oplus_couple_self (r : α → β → Prop) : couple r ⊕ₒ couple r ⟹ₒ couple r := by
  rw [oplus_couple_eq]
  exact couple_mono fun _ _ h => h.elim id id

/-- Pair the branches of a set choice and merge the two bitotal couplings. -/
theorem Generic.Derives.couple_set_choice {R S : α → β → Prop}
    {a b : Generic.Cmd Set α} {a' b' : Generic.Cmd Set β}
    (left : Generic.Derives (RelOL.couple R) a a' (RelOL.couple S))
    (right : Generic.Derives (RelOL.couple R) b b' (RelOL.couple S)) :
    Generic.Derives (RelOL.couple R) (.choice a b) (.choice a' b') (RelOL.couple S) :=
  (choice left right).post (oplus_couple_self S)

/-- C-Choice: Choice followed by the `⊕`-collapse; the post needs no `⊕`. -/
theorem quad_choice_couple (h₁ : ⦃couple r⦄ c₁ ~ c₁' ⦃couple r'⦄)
    (h₂ : ⦃couple r⦄ c₂ ~ c₂' ⦃couple r'⦄) : ⦃couple r⦄ c₁ + c₂ ~ c₁' + c₂' ⦃couple r'⦄ :=
  quad_consequence (fun _ _ h => h) (quad_choice h₁ h₂) (oplus_couple_self r')

/-- Left choice rule for couplings. -/
theorem quad_choice_left_couple (h₁ : ⦃couple r⦄ c₁ ~ c' ⦃couple r'⦄)
    (h₂ : ⦃couple r⦄ c₂ ~ c' ⦃couple r'⦄) : ⦃couple r⦄ c₁ + c₂ ~ c' ⦃couple r'⦄ :=
  quad_consequence (fun _ _ h => h) (quad_choice_left h₁ h₂) (oplus_couple_self r')

/-- C-If, four-way: no guard synchronisation. -/
theorem quad_ite_couple_async
    (h₁₁ : ⦃couple fun s s' => r s s' ∧ b s ∧ b' s'⦄ c₁ ~ c₁' ⦃couple r'⦄)
    (h₁₂ : ⦃couple fun s s' => r s s' ∧ b s ∧ ¬ b' s'⦄ c₁ ~ c₂' ⦃couple r'⦄)
    (h₂₁ : ⦃couple fun s s' => r s s' ∧ ¬ b s ∧ b' s'⦄ c₂ ~ c₁' ⦃couple r'⦄)
    (h₂₂ : ⦃couple fun s s' => r s s' ∧ ¬ b s ∧ ¬ b' s'⦄ c₂ ~ c₂' ⦃couple r'⦄) :
    ⦃couple r⦄ IF ↑b THEN c₁ ELSE c₂ END ~ IF ↑b' THEN c₁' ELSE c₂' END ⦃couple r'⦄ := by
  rw [quad_couple_lift_iff] at h₁₁ h₁₂ h₂₁ h₂₂ ⊢
  intro s s' hr
  by_cases hb : b s <;> by_cases hb' : b' s'
  · rw [sem_ite_pos hb, sem_ite_pos hb']; exact h₁₁ s s' ⟨hr, hb, hb'⟩
  · rw [sem_ite_pos hb, sem_ite_neg hb']; exact h₁₂ s s' ⟨hr, hb, hb'⟩
  · rw [sem_ite_neg hb, sem_ite_pos hb']; exact h₂₁ s s' ⟨hr, hb, hb'⟩
  · rw [sem_ite_neg hb, sem_ite_neg hb']; exact h₂₂ s s' ⟨hr, hb, hb'⟩

/-- C-If, synchronised: the mixed premises are discharged by `quad_couple_false`. -/
theorem quad_ite_couple (hguard : ∀ s s', r s s' → (b s ↔ b' s'))
    (h₁ : ⦃couple fun s s' => r s s' ∧ b s ∧ b' s'⦄ c₁ ~ c₁' ⦃couple r'⦄)
    (h₂ : ⦃couple fun s s' => r s s' ∧ ¬ b s ∧ ¬ b' s'⦄ c₂ ~ c₂' ⦃couple r'⦄) :
    ⦃couple r⦄ IF ↑b THEN c₁ ELSE c₂ END ~ IF ↑b' THEN c₁' ELSE c₂' END ⦃couple r'⦄ :=
  quad_ite_couple_async h₁
    (quad_couple_false fun s s' ⟨hr, hb, hb'⟩ => hb' ((hguard s s' hr).mp hb))
    (quad_couple_false fun s s' ⟨hr, hb, hb'⟩ => hb ((hguard s s' hr).mpr hb')) h₂

/-- C-While: no fuel, no `⊕ ⊤`, no termination premise. -/
theorem quad_while_couple (hguard : ∀ s s', r s s' → (b s ↔ b' s'))
    (hbody : ⦃couple fun s s' => r s s' ∧ b s ∧ b' s'⦄ c ~ c' ⦃couple r⦄) :
    ⦃couple r⦄ WHILE ↑b DO c END ~ WHILE ↑b' DO c' END
      ⦃couple fun t t' => r t t' ∧ ¬ b t ∧ ¬ b' t'⦄ :=
  quad_couple_lift_iff.mpr fun s s' hr => loopSem_couple hguard
    (fun x y h hb hb' => quad_couple_lift_iff.mp hbody x y ⟨h, hb, hb'⟩) s s' hr

/-- Lockstep loop rule for left couplings. -/
theorem quad_while_coupleL (hguard : ∀ s s', r s s' → (b s ↔ b' s'))
    (hbody : ⦃coupleL fun s s' => r s s' ∧ b s ∧ b' s'⦄ c ~ c' ⦃coupleL r⦄) :
    ⦃coupleL r⦄ WHILE ↑b DO c END ~ WHILE ↑b' DO c' END
      ⦃coupleL fun t t' => r t t' ∧ ¬ b t ∧ ¬ b' t'⦄ :=
  quad_coupleL_lift_iff.mpr fun s s' hr => loopSem_coupleL hguard
    (fun x y h hb hb' => quad_coupleL_lift_iff.mp hbody x y ⟨h, hb, hb'⟩) s s' hr

/-! #### One-sided loops -/

private theorem loopIter_left_inv {s' : State}
    (hpres : ∀ s, r s s' → b s → ∀ t ∈ sem c s, r t s') :
    ∀ n s, r s s' → ∀ t ∈ loopIter b (sem c) n s, r t s' ∧ ¬ b t := by
  intro n
  induction n with
  | zero => intro s _ t ht; simp at ht
  | succ n ih =>
    intro s hr t ht
    by_cases hb : b s
    · rw [loopIter_succ_pos hb] at ht
      obtain ⟨u, hu, ht⟩ := mem_kleisli.mp ht
      exact ih u (hpres s hr hb u hu) t ht
    · rw [loopIter_succ_neg hb, Set.mem_singleton_iff] at ht
      exact ht ▸ ⟨hr, hb⟩

/-- ∀∃, loop on the ∀-side: no termination premise. -/
theorem quad_while_left_coupleL
    (hbody : ⦃coupleL fun s s' => r s s' ∧ b s⦄ c ~ SKIP ⦃coupleL r⦄) :
    ⦃coupleL r⦄ WHILE ↑b DO c END ~ SKIP ⦃coupleL fun t t' => r t t' ∧ ¬ b t⦄ := by
  rw [quad_coupleL_lift_iff] at hbody ⊢
  intro s s' hr t ht
  obtain ⟨n, ht⟩ := mem_loopSem.mp ht
  refine ⟨s', rfl, loopIter_left_inv (fun s hr hb u hu => ?_) n s hr t ht⟩
  obtain ⟨v, hv, hru⟩ := hbody s s' ⟨hr, hb⟩ u hu
  exact (Set.mem_singleton_iff.mp hv) ▸ hru

/-- Bitotal, loop on one side: some run must terminate (variant `V`). -/
theorem quad_while_left_couple (V : State → ℕ)
    (hpres : ∀ s s', r s s' → b s → ∀ t ∈ sem c s, r t s')
    (hdec : ∀ s s', r s s' → b s → ∃ t ∈ sem c s, V t < V s) :
    ⦃couple r⦄ WHILE ↑b DO c END ~ SKIP ⦃couple fun t t' => r t t' ∧ ¬ b t⦄ := by
  rw [quad_couple_lift_iff]
  intro s s' hr
  rw [sem_skip]
  constructor
  · intro t ht
    obtain ⟨n, ht⟩ := mem_loopSem.mp ht
    exact ⟨s', rfl, loopIter_left_inv (fun s hr hb => hpres s s' hr hb) n s hr t ht⟩
  · rintro y rfl
    have aux : ∀ k s, V s = k → r s y → ∃ t ∈ sem (.while b c) s, r t y ∧ ¬ b t := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro s hk hr
        by_cases hb : b s
        · obtain ⟨u, hu, hV⟩ := hdec s y hr hb
          obtain ⟨t, ht, hprop⟩ := ih (V u) (hk ▸ hV) u rfl (hpres s y hr hb u hu)
          exact ⟨t, by rw [sem_while_pos hb]; exact mem_semLift.mpr ⟨u, hu, ht⟩, hprop⟩
        · exact ⟨s, by rw [sem_while_neg hb]; rfl, hr, hb⟩
    exact aux (V s) s rfl hr

/-- The termination premise above is necessary. -/
theorem quad_while_left_couple_needs_termination :
    ¬ ⦃couple fun _ _ => True⦄ WHILE True DO SKIP END ~ SKIP ⦃couple fun _ _ => True⦄ := by
  intro h
  obtain ⟨x, hx, -⟩ :=
    (quad_couple_lift_iff.mp h (fun _ => 0) (fun _ => 0) trivial).2 (fun _ => 0) (by simp)
  rw [sem_while_true] at hx
  exact hx

end Coupling

end RelOL

/-!
## Asynchronous loop coupling for Set outcomes

A Set schedule is the weighted `AsyncSchedule` with each local coupling read
through `coupled_iff`. The loop rule is the weighted `coupled_loop_async`.
-/

namespace RelOL

variable {α β : Type u}

/-- Local Set couplings for each scheduler mode; one-sided steps decrease `rank`. -/
structure SetAsyncSchedule (R : α → β → Prop) (g : α → Prop) (h : β → Prop)
    (k : α → Set α) (l : β → Set β) where
  mode : α × β → AsyncMode
  rank : α × β → ℕ
  guards : ∀ a b, R a b → match mode (a, b) with
    | .left => g a
    | .right => h b
    | .both => g a ∧ h b
    | .done => ¬ g a ∧ ¬ h b
  left : ∀ a b, R a b → mode (a, b) = .left →
    couple (fun x y => R x y ∧ rank (x, y) < rank (a, b)) (k a) {b}
  right : ∀ a b, R a b → mode (a, b) = .right →
    couple (fun x y => R x y ∧ rank (x, y) < rank (a, b)) {a} (l b)
  both : ∀ a b, R a b → mode (a, b) = .both → couple R (k a) (l b)

namespace SetAsyncSchedule

open RelOL.Algebra SetEncoding

variable {R : α → β → Prop} {g : α → Prop} {h : β → Prop} {k : α → Set α} {l : β → Set β}

/-- The same schedule over Boolean weights. -/
def toWeighted (S : SetAsyncSchedule R g h k l) :
    Weighted.AsyncSchedule R g h (fun a => encode (k a)) (fun b => encode (l b)) where
  mode := S.mode
  rank := S.rank
  guards := S.guards
  left a b hab hm := by
    rw [← encode_singleton]
    exact (coupled_iff _ _ _).mpr (S.left a b hab hm)
  right a b hab hm := by
    rw [← encode_singleton]
    exact (coupled_iff _ _ _).mpr (S.right a b hab hm)
  both a b hab hm := (coupled_iff _ _ _).mpr (S.both a b hab hm)

/-- The separate loops are coupled on their exit states. -/
theorem couples (S : SetAsyncSchedule R g h k l) {a : α} {b : β} (hab : R a b) :
    couple (fun x y => R x y ∧ ¬ g x ∧ ¬ h y) (loopSem g k a) (loopSem h l b) := by
  rw [← coupled_iff, encode_loopSem, encode_loopSem]
  exact Weighted.coupled_loop_async S.toWeighted hab

end SetAsyncSchedule

/-- Semantic extension rule for asynchronous bitotal couplings of Set commands. -/
theorem quad_while_async_couple {R : State → State → Prop} {g h : State → Prop} {c d : Cmd}
    (S : SetAsyncSchedule R g h (sem c) (sem d)) :
    ⦃couple R⦄ WHILE ↑g DO c END ~ WHILE ↑h DO d END
      ⦃couple fun a b => R a b ∧ ¬ g a ∧ ¬ h b⦄ :=
  quad_couple_lift_iff.mpr fun _ _ hab => S.couples hab

end RelOL
