import RelationalOutcomeLogic.Set.Rules
import RelationalOutcomeLogic.Prob.Language

/-!
# Subsumption

RelOL embeds unary Outcome Logic, Relational Hoare Logic, and the supports of
pRHL couplings.
-/

universe u

/-! ## Unary outcome assertions (powerset instance) -/

namespace OL

open RelOL

variable {α : Type*}

/-- Unary Outcome Logic assertions on sets of states. -/
def Assn (α : Type*) := Set α → Prop

/-- Atomic satisfaction: reachable, and every outcome satisfies `p`. -/
def atomU (p : α → Prop) : Assn α := fun m => m.Nonempty ∧ ∀ x ∈ m, p x

/-- Outcome conjunction: the set splits into parts satisfying `P` and `Q`. -/
def oplusU (P Q : Assn α) : Assn α := fun m => ∃ m₁ m₂, m = m₁ ∪ m₂ ∧ P m₁ ∧ Q m₂

/-- The true unary assertion. -/
def topU : Assn α := fun _ => True

/-- Divergence: no outcomes. -/
def emptyU : Assn α := fun m => m = ∅

/-- Unary entailment. -/
def entailsU (P Q : Assn α) : Prop := ∀ m, P m → Q m

scoped infixr:60 " ⊕ᵤ " => oplusU
scoped notation "⊤ᵤ" => topU
scoped notation "∅ᵤ" => emptyU
scoped infixr:25 " ⟹ᵤ " => entailsU

@[simp] theorem atomU_singleton {p : α → Prop} {x : α} : atomU p {x} ↔ p x := by
  simp [atomU]

theorem oplusU_intro {P Q : Assn α} {m₁ m₂ : Set α} (h₁ : P m₁) (h₂ : Q m₂) :
    (P ⊕ᵤ Q) (m₁ ∪ m₂) :=
  ⟨m₁, m₂, rfl, h₁, h₂⟩

theorem oplusU_left_top {P : Assn α} {m : Set α} (h : P m) : (P ⊕ᵤ ⊤ᵤ) m :=
  ⟨m, ∅, (Set.union_empty m).symm, h, trivial⟩

theorem oplusU_drop {P Q : Assn α} {m : Set α} (h : (P ⊕ᵤ Q) m) : (P ⊕ᵤ ⊤ᵤ) m := by
  obtain ⟨m₁, m₂, rfl, h₁, _⟩ := h
  exact ⟨m₁, m₂, rfl, h₁, trivial⟩

/-- True positives: `atomU p ⊕ ⊤` yields a reachable outcome satisfying `p`. -/
theorem true_positivesU {p : α → Prop} {m : Set α} (h : (atomU p ⊕ᵤ ⊤ᵤ) m) :
    ∃ x ∈ m, p x := by
  obtain ⟨m₁, m₂, rfl, ⟨⟨x, hx⟩, hall⟩, -⟩ := h
  exact ⟨x, Set.mem_union_left _ hx, hall x hx⟩

end OL

/-!
## The unary Outcome Logic triple `⦅P⦆ c ⦅Q⦆`

`⌜b⌝` is the atom of a program guard, e.g. `⌜x = 1⌝`; the term form `⌜p⌝` also works.
-/

namespace OL

open RelOL

/-- Outcome Logic triple. -/
def triple (P : Assn State) (c : Cmd) (Q : Assn State) : Prop :=
  ∀ m, P m → Q (semLift c m)

scoped notation "⌜" p "⌝" => atomU p
scoped syntax "⌜" rbexp "⌝" : term
macro_rules | `(⌜$b:rbexp⌝) => `(atomU ⟦$b:rbexp⟧)
scoped notation:50 "⦅" P "⦆ " c:50 " ⦅" Q "⦆" => triple P c Q

variable {P P' Q Q' R P₁ P₂ Q₁ Q₂ : Assn State} {c c₁ c₂ : Cmd}

/-- OL consequence rule. -/
theorem triple_conseq (hP : P' ⟹ᵤ P) (h : ⦅P⦆ c ⦅Q⦆) (hQ : Q ⟹ᵤ Q') : ⦅P'⦆ c ⦅Q'⦆ :=
  fun m hm => hQ _ (h m (hP m hm))

/-- OL sequencing rule. -/
theorem triple_seq (h₁ : ⦅P⦆ c₁ ⦅Q⦆) (h₂ : ⦅Q⦆ c₂ ⦅R⦆) : ⦅P⦆ c₁ ;; c₂ ⦅R⦆ := by
  intro m hm
  rw [semLift_seq]
  exact h₂ _ (h₁ m hm)

/-- OL split rule. -/
theorem triple_split (h₁ : ⦅P₁⦆ c ⦅Q₁⦆) (h₂ : ⦅P₂⦆ c ⦅Q₂⦆) : ⦅P₁ ⊕ᵤ P₂⦆ c ⦅Q₁ ⊕ᵤ Q₂⦆ := by
  rintro m ⟨m₁, m₂, rfl, hm₁, hm₂⟩
  rw [semLift_union]
  exact oplusU_intro (h₁ _ hm₁) (h₂ _ hm₂)

/-- OL choice rule. -/
theorem triple_choice (h₁ : ⦅P⦆ c₁ ⦅Q₁⦆) (h₂ : ⦅P⦆ c₂ ⦅Q₂⦆) : ⦅P⦆ c₁ + c₂ ⦅Q₁ ⊕ᵤ Q₂⦆ := by
  intro m hm
  simp only [Cmd.add_def, semLift_choice]
  exact oplusU_intro (h₁ m hm) (h₂ m hm)

end OL

/-! ## Unary Outcome Logic is the one-sided degeneration of RelOL -/

namespace RelOL

open OL

variable {α : Type}

/-- Embed a unary assertion as a relational assertion over a trivial second carrier. -/
def embedU (P : OL.Assn α) : RAssn α Unit := fun m _ => P m

/-- OL subsumption, judgment level. -/
theorem triple_iff_quadSem {P Q : OL.Assn State} {c : Cmd} :
    OL.triple P c Q ↔ quadSem (semLift c) id (embedU P) (embedU Q) :=
  ⟨fun h m _ hm => h m hm, fun h m hm => h m ∅ hm⟩

/-- The embedding maps unary `⊕` to relational `⊕` — exactly. -/
theorem embedU_oplus (P Q : OL.Assn α) :
    embedU (oplusU P Q) = (embedU P ⊕ₒ embedU Q) := by
  funext m m'
  apply propext
  constructor
  · rintro ⟨m₁, m₂, rfl, hP, hQ⟩
    exact ⟨m₁, m₂, m', m', rfl, (Set.union_self m').symm, hP, hQ⟩
  · rintro ⟨m₁, m₂, m₁', m₂', rfl, -, hP, hQ⟩
    exact ⟨m₁, m₂, rfl, hP, hQ⟩

end RelOL

/-! ## Relational Hoare Logic is the weak-atom fragment of RelOL -/

namespace RelOL

/-- Benton-style relational Hoare judgment. -/
def rhl (r : State → State → Prop) (c c' : Cmd) (r' : State → State → Prop) : Prop :=
  ∀ s s', r s s' → ∀ t ∈ sem c s, ∀ t' ∈ sem c' s', r' t t'

/-- RHL subsumption. -/
theorem rhl_iff_quad {r r' : State → State → Prop} {c c' : Cmd} :
    rhl r c c' r' ↔ ⦃atomW r⦄ c ~ c' ⦃atomW r'⦄ := by
  constructor
  · intro h
    refine quad_of fun m m' hall t ht t' ht' => ?_
    obtain ⟨s, hs, ht⟩ := mem_semLift.mp ht
    obtain ⟨s', hs', ht'⟩ := mem_semLift.mp ht'
    exact h s s' (hall s hs s' hs') t ht t' ht'
  · intro h s s' hr t ht t' ht'
    have hq := quad_apply h (m := {s}) (m' := {s'}) (by simpa using hr)
    rw [semLift_singleton, semLift_singleton] at hq
    exact hq t ht t' ht'

/-- The singleton-precondition family form of the bridge. -/
theorem rhl_singleton_iff {r r' : State → State → Prop} {c c' : Cmd} :
    rhl r c c' r' ↔ ∀ s s', r s s' →
      ⦃fun m m' => m = {s} ∧ m' = {s'}⦄ c ~ c' ⦃atomW r'⦄ := by
  constructor
  · intro h s s' hr
    refine quad_of ?_
    rintro m m' ⟨rfl, rfl⟩
    rw [semLift_singleton, semLift_singleton]
    exact fun t ht t' ht' => h s s' hr t ht t' ht'
  · intro h s s' hr t ht t' ht'
    have hq := quad_apply (h s s' hr) (m := {s}) (m' := {s'}) ⟨rfl, rfl⟩
    rw [semLift_singleton, semLift_singleton] at hq
    exact hq t ht t' ht'

/-- Upgrade for commands that cannot diverge. -/
theorem rhl_iff_quad_atom {r r' : State → State → Prop} {c c' : Cmd}
    (hc : Cmd.Total c) (hc' : Cmd.Total c') :
    rhl r c c' r' ↔ ∀ s s', r s s' →
      ⦃fun m m' => m = {s} ∧ m' = {s'}⦄ c ~ c' ⦃atom r'⦄ := by
  rw [rhl_singleton_iff]
  constructor
  · intro h s s' hr
    refine quad_of ?_
    rintro m m' ⟨rfl, rfl⟩
    refine ⟨?_, ?_, quad_apply (h s s' hr) ⟨rfl, rfl⟩⟩
    · rw [semLift_singleton]; exact sem_nonempty hc s
    · rw [semLift_singleton]; exact sem_nonempty hc' s'
  · intro h s s' hr
    refine quad_of ?_
    rintro m m' ⟨rfl, rfl⟩
    exact (quad_apply (h s s' hr) ⟨rfl, rfl⟩).2.2

/-! ### Benton's core rules, through the bridge -/

/-- RHL skip rule. -/
theorem rhl_skip (r : State → State → Prop) : rhl r .skip .skip r := by
  rw [rhl_iff_quad]
  exact quad_skip _

/-- RHL consequence rule. -/
theorem rhl_conseq {r₀ r r' r₁ : State → State → Prop} {c c' : Cmd}
    (hpre : ∀ s s', r₀ s s' → r s s') (h : rhl r c c' r')
    (hpost : ∀ t t', r' t t' → r₁ t t') : rhl r₀ c c' r₁ := by
  rw [rhl_iff_quad] at h ⊢
  exact quad_consequence (atomW_mono hpre) h (atomW_mono hpost)

/-- RHL assignment rule. -/
theorem rhl_assign {r' : State → State → Prop} (x x' : String)
    (e e' : State → Int) :
    rhl (fun s s' => r' (Function.update s x (e s)) (Function.update s' x' (e' s')))
      (Cmd.assign x e) (Cmd.assign x' e') r' := by
  intro s s' hr t ht t' ht'
  simp only [sem_assign, Set.mem_singleton_iff] at ht ht'
  subst ht ht'
  exact hr

/-- Benton's sequencing rule. -/
theorem rhl_seq {r rm r' : State → State → Prop} {c₁ c₂ c₁' c₂' : Cmd}
    (h₁ : rhl r c₁ c₁' rm) (h₂ : rhl rm c₂ c₂' r') :
    rhl r (.seq c₁ c₂) (.seq c₁' c₂') r' := by
  rw [rhl_iff_quad] at h₁ h₂ ⊢
  exact quad_seq h₁ h₂

/-- Benton's synchronized conditional. -/
theorem rhl_ite {r r' : State → State → Prop} {b b' : State → Prop}
    {c₁ c₂ c₁' c₂' : Cmd}
    (hguard : ∀ s s', r s s' → (b s ↔ b' s'))
    (h₁ : rhl (fun s s' => r s s' ∧ b s ∧ b' s') c₁ c₁' r')
    (h₂ : rhl (fun s s' => r s s' ∧ ¬ b s ∧ ¬ b' s') c₂ c₂' r') :
    rhl r (.ite b c₁ c₂) (.ite b' c₁' c₂') r' := by
  intro s s' hr t ht t' ht'
  by_cases hb : b s
  · have hb' : b' s' := (hguard s s' hr).mp hb
    rw [sem_ite_pos hb] at ht
    rw [sem_ite_pos hb'] at ht'
    exact h₁ s s' ⟨hr, hb, hb'⟩ t ht t' ht'
  · have hb' : ¬ b' s' := fun h => hb ((hguard s s' hr).mpr h)
    rw [sem_ite_neg hb] at ht
    rw [sem_ite_neg hb'] at ht'
    exact h₂ s s' ⟨hr, hb, hb'⟩ t ht t' ht'

/-- Benton's synchronized `While`, partial-correctness reading. -/
theorem rhl_while {r : State → State → Prop} {b b' : State → Prop} {c c' : Cmd}
    (hguard : ∀ s s', r s s' → (b s ↔ b' s'))
    (hbody : rhl (fun s s' => r s s' ∧ b s ∧ b' s') c c' r) :
    rhl r (.while b c) (.while b' c')
      (fun t t' => r t t' ∧ ¬ b t ∧ ¬ b' t') := by
  have aux : ∀ n n' (s s' : State), r s s' →
      ∀ t ∈ loopIter b (sem c) n s, ∀ t' ∈ loopIter b' (sem c') n' s',
        r t t' ∧ ¬ b t ∧ ¬ b' t' := by
    intro n
    induction n with
    | zero => intro n' s s' _ t ht; simp at ht
    | succ n ih =>
      intro n' s s' hr t ht t' ht'
      by_cases hb : b s
      · have hb' : b' s' := (hguard s s' hr).mp hb
        rw [loopIter_succ_pos hb] at ht
        obtain ⟨u, hu, ht⟩ := mem_kleisli.mp ht
        cases n' with
        | zero => simp at ht'
        | succ n' =>
          rw [loopIter_succ_pos hb'] at ht'
          obtain ⟨u', hu', ht'⟩ := mem_kleisli.mp ht'
          exact ih n' u u' (hbody s s' ⟨hr, hb, hb'⟩ u hu u' hu') t ht t' ht'
      · have hb' : ¬ b' s' := fun h => hb ((hguard s s' hr).mpr h)
        rw [loopIter_succ_neg hb] at ht
        cases n' with
        | zero => simp at ht'
        | succ n' =>
          rw [loopIter_succ_neg hb'] at ht'
          simp only [Set.mem_singleton_iff] at ht ht'
          subst ht ht'
          exact ⟨hr, hb, hb'⟩
  intro s s' hr t ht t' ht'
  rw [sem_while] at ht ht'
  obtain ⟨n, ht⟩ := mem_loopSem.mp ht
  obtain ⟨n', ht'⟩ := mem_loopSem.mp ht'
  exact aux n n' s s' hr t ht t' ht'

/-- Asynchronous While (the rDo shape): left-only, right-only and joint steps under the
schedulers `L`, `Rt`; no termination premise. -/
theorem rhl_while_async {r : State → State → Prop} {b b' : State → Prop} {c c' : Cmd}
    (L Rt : State → State → Prop)
    (hside : ∀ s s', r s s' → (b s ↔ b' s') ∨ (L s s' ∧ b s) ∨ (Rt s s' ∧ b' s'))
    (hL : rhl (fun s s' => r s s' ∧ b s ∧ L s s') c .skip r)
    (hR : rhl (fun s s' => r s s' ∧ b' s' ∧ Rt s s') .skip c' r)
    (hJ : rhl (fun s s' => r s s' ∧ b s ∧ b' s' ∧ ¬ L s s' ∧ ¬ Rt s s') c c' r) :
    rhl r (.while b c) (.while b' c') (fun t t' => r t t' ∧ ¬ b t ∧ ¬ b' t') := by
  have aux : ∀ N, ∀ n n', n + n' ≤ N → ∀ (s s' : State), r s s' →
      ∀ t ∈ loopIter b (sem c) n s, ∀ t' ∈ loopIter b' (sem c') n' s',
        r t t' ∧ ¬ b t ∧ ¬ b' t' := by
    intro N
    induction N with
    | zero =>
      intro n n' hN s s' _ t ht
      obtain rfl : n = 0 := by omega
      simp at ht
    | succ N ih =>
      intro n n' hN s s' hr t ht t' ht'
      cases n with
      | zero => simp at ht
      | succ n =>
      cases n' with
      | zero => simp at ht'
      | succ n' =>
      by_cases hLs : b s ∧ L s s'
      · rw [loopIter_succ_pos hLs.1] at ht
        obtain ⟨u, hu, ht⟩ := mem_kleisli.mp ht
        exact ih n (n' + 1) (by omega) u s'
          (hL s s' ⟨hr, hLs.1, hLs.2⟩ u hu s' (by simp)) t ht t' ht'
      by_cases hRs : b' s' ∧ Rt s s'
      · rw [loopIter_succ_pos hRs.1] at ht'
        obtain ⟨v, hv, ht'⟩ := mem_kleisli.mp ht'
        exact ih (n + 1) n' (by omega) s v
          (hR s s' ⟨hr, hRs.1, hRs.2⟩ s (by simp) v hv) t ht t' ht'
      · have hiff : b s ↔ b' s' := by
          rcases hside s s' hr with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact h
          · exact absurd ⟨h2, h1⟩ hLs
          · exact absurd ⟨h2, h1⟩ hRs
        by_cases hb : b s
        · have hb' : b' s' := hiff.mp hb
          rw [loopIter_succ_pos hb] at ht
          rw [loopIter_succ_pos hb'] at ht'
          obtain ⟨u, hu, ht⟩ := mem_kleisli.mp ht
          obtain ⟨v, hv, ht'⟩ := mem_kleisli.mp ht'
          exact ih n n' (by omega) u v
            (hJ s s' ⟨hr, hb, hb', fun h => hLs ⟨hb, h⟩, fun h => hRs ⟨hb', h⟩⟩ u hu v hv)
            t ht t' ht'
        · have hb' : ¬ b' s' := fun h => hb (hiff.mpr h)
          rw [loopIter_succ_neg hb, Set.mem_singleton_iff] at ht
          rw [loopIter_succ_neg hb', Set.mem_singleton_iff] at ht'
          subst ht ht'
          exact ⟨hr, hb, hb'⟩
  intro s s' hr t ht t' ht'
  rw [sem_while] at ht ht'
  obtain ⟨n, ht⟩ := mem_loopSem.mp ht
  obtain ⟨n', ht'⟩ := mem_loopSem.mp ht'
  exact aux (n + n') n n' le_rfl s s' hr t ht t' ht'

end RelOL

/-!
## Exact-coupling pRHL

`Generic.prhl R k l S` relates two kernels by exact couplings of their output
weights. `Generic.prhl_iff_quad` shows it is exactly the `couple` fragment of
the outcome judgment, so the pRHL rules (`prhl_seq`, `prhl_ite`, `prhl_while`,
`prhl_while_async`, the one-sided rules in `Prob.OneSided`) and the refutation
certificates (`MassDeficitCert.refutes_prhl`) are instances of RelOL rules.
-/

namespace RelOL.Algebra.Weighted

variable {α β : Type u}

/-! ### Forgetting weights -/

/-- The support of the left marginal. -/
theorem mem_support_margL_iff (J : RelOL.Weight (α × β)) (a : α) :
    a ∈ support (margL J) ↔ ∃ b, (a, b) ∈ support J := by
  classical
  simp [support, margL, ENNReal.tsum_eq_zero]

/-- The support of the right marginal. -/
theorem mem_support_margR_iff (J : RelOL.Weight (α × β)) (b : β) :
    b ∈ support (margR J) ↔ ∃ a, (a, b) ∈ support J := by
  classical
  simp [support, margR, ENNReal.tsum_eq_zero]

/-- An exact joint gives a Set coupling of the supports. -/
theorem IsCoupling.support_couple {R : α → β → Prop} {μ : RelOL.Weight α}
    {ν : RelOL.Weight β} {J : RelOL.Weight (α × β)} (h : IsCoupling R μ ν J) :
    RelOL.couple R (support μ) (support ν) := by
  constructor
  · intro a ha
    have ha' : a ∈ support (margL J) := by rwa [h.margL_eq]
    obtain ⟨b, hab⟩ := (mem_support_margL_iff J a).mp ha'
    refine ⟨b, ?_, h.supported a b hab⟩
    rw [← h.margR_eq]
    exact (mem_support_margR_iff J b).mpr ⟨a, hab⟩
  · intro b hb
    have hb' : b ∈ support (margR J) := by rwa [h.margR_eq]
    obtain ⟨a, hab⟩ := (mem_support_margR_iff J b).mp hb'
    refine ⟨a, ?_, h.supported a b hab⟩
    rw [← h.margL_eq]
    exact (mem_support_margL_iff J a).mpr ⟨b, hab⟩

/-- Forgetting weights is sound for couplings; the converse fails. -/
theorem Coupled.support_couple {R : α → β → Prop} {μ : RelOL.Weight α} {ν : RelOL.Weight β}
    (h : Coupled R μ ν) : RelOL.couple R (support μ) (support ν) := by
  obtain ⟨J, hJ⟩ := h
  exact hJ.support_couple

end RelOL.Algebra.Weighted
