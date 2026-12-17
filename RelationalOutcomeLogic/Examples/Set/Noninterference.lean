import RelationalOutcomeLogic.Set.Metatheory
import RelationalOutcomeLogic.Tactics

/-!
# Noninterference

A leak refuted by a certificate, nondeterminism that is not leakage, generalized
noninterference (∀∃), and a loop that leaks.
-/

/-! ## Noninterference: a leak is certified, and the certificate refutes NI -/

namespace RelOL

/-- Concrete-state builder for the NI example. -/
def st (x low : Int) : State := fun v => if v = "x" then x else if v = "low" then low else 0

@[simp] theorem st_x (x low : Int) : st x low "x" = x := by simp [st]

@[simp] theorem st_low (x low : Int) : st x low "low" = low := by simp [st]

/-- Branches on the secret `x` and leaks it through `low`. -/
def prog : Cmd := IF x > 0 THEN low ::= 1 ELSE low ::= 0 END

def L : State → State → Prop := fun s s' => s "low" = s' "low"

def NI (c : Cmd) : Prop := ⦃⌈L⌉⦄ c ~ c ⦃⌈L⌉⦄

/-- Low-equal inputs on opposite sides of the branch. -/
def preIns : RAssn State State := ⌈↑L ∧ x > 0 ∧ x' ≤ 0⌉

theorem preIns_sat : preIns {st 1 0} {st 0 0} := by
  rw [preIns, atom_singleton_iff]
  refine ⟨rfl, ?_, ?_⟩ <;> simp

/-- The two secrets force opposite branches. -/
theorem branch_leak_derivation :
    Generic.Derives preIns prog prog ⌈low = 1 ∧ low' = 0⌉ := by
  rol_compute
  rintro s t ⟨_, hx, ht⟩
  simp [hx, not_lt.mpr ht, atom_singleton_iff]

/-- A leaking outcome pair is jointly reachable. -/
theorem insecure : ⦃preIns⦄ prog ~ prog ⦃⌈low = 1 ∧ low' = 0⌉ ⊕ₒ ⊤ₒ⦄ :=
  (branch_leak_derivation.post fun _ _ h => oplus_left_top h).sound

/-- The certificate is the disproof (Principle of Denial). -/
theorem not_NI : ¬ NI prog := by
  intro hNI
  have hNI' : ⦃preIns⦄ prog ~ prog ⦃⌈L⌉⦄ :=
    quad_consequence (atom_mono fun s s' h => h.1) hNI fun _ _ h => h
  refine denial insecure ?_ ⟨{st 1 0}, {st 0 0}, preIns_sat⟩ hNI'
  rintro n n' hT hL
  obtain ⟨t, ht, t', ht', h1, h0⟩ := rel_true_positives hT
  have heq : t "low" = t' "low" := atom_pair_elim hL ht ht'
  omega

end RelOL

/-! ## Generalised noninterference (∀∃), refuted by a certificate with an exhaustive component -/

namespace RelOL

def sth (h low : Int) : State :=
  fun v => if v = "h" then h else if v = "low" then low else 0

@[simp] theorem sth_h (h low : Int) : sth h low "h" = h := by simp [sth]

@[simp] theorem sth_low (h low : Int) : sth h low "low" = low := by simp [sth]

/-- Publishes the secret `h`, or `0`. -/
def gniProg : Cmd := (low ::= h) + (low ::= 0)

/-- Every outcome is low-matched by some outcome from any other initial state. -/
def GNI (c : Cmd) : Prop :=
  ∀ s s' : State, ∀ t ∈ sem c s, ∃ t' ∈ sem c s', t "low" = t' "low"

def preGNI : RAssn State State := ⌈h = 1 ∧ h' = 0⌉

theorem preGNI_sat : preGNI {sth 1 0} {sth 0 0} := by
  rw [preGNI, atom_singleton_iff]
  simp

theorem gni_right_low {s' : State} (hh' : s' "h" = 0) :
    ∀ t' ∈ sem gniProg s', t' "low" = 0 := by
  intro t' ht'
  simp only [gniProg, Cmd.add_def, sem_choice, sem_assign, Set.mem_union,
    Set.mem_singleton_iff] at ht'
  rcases ht' with rfl | rfl
  · simp [hh']
  · simp

/-- A reachable `(low = 1, low = 0)` pair, and the right side is exhaustively `low = 0`. -/
theorem gni_cert :
    ⦃preGNI⦄ gniProg ~ gniProg
      ⦃⌈low = 1 ∧ low' = 0⌉ ⊕ₒ fun _ n' => ∀ t' ∈ n', t' "low" = 0⦄ := by
  rintro m m' ⟨⟨s₀, hs₀⟩, ⟨s₀', hs₀'⟩, hall⟩
  have hright : ∀ t' ∈ semLift gniProg m', t' "low" = 0 := by
    intro t' ht'
    obtain ⟨s', hs', ht'⟩ := mem_semLift.mp ht'
    exact gni_right_low (hall s₀ hs₀ s' hs').2 t' ht'
  refine ⟨(fun s => Function.update s "low" (s "h")) '' m, semLift gniProg m,
    semLift gniProg m', semLift gniProg m', ?_, (Set.union_self _).symm, ?_, ?_⟩
  · refine (Set.union_eq_self_of_subset_left ?_).symm
    rintro t ⟨s, hs, rfl⟩
    refine mem_semLift.mpr ⟨s, hs, ?_⟩
    simp only [gniProg, Cmd.add_def, sem_choice, sem_assign]
    exact Set.mem_union_left _ rfl
  · refine ⟨⟨_, Set.mem_image_of_mem _ hs₀⟩,
      semLift_nonempty (by simp [gniProg]) ⟨s₀', hs₀'⟩, ?_⟩
    rintro t ⟨s, hs, rfl⟩ t' ht'
    obtain ⟨hh, -⟩ := hall s hs s₀' hs₀'
    exact ⟨by simp [hh], hright t' ht'⟩
  · exact hright

theorem not_GNI : ¬ GNI gniProg := by
  intro hGNI
  have hc := quad_apply gni_cert (m := {sth 1 0}) (m' := {sth 0 0}) preGNI_sat
  rw [semLift_singleton, semLift_singleton] at hc
  obtain ⟨n₁, n₂, n₁', n₂', he, he', hatom, hQ⟩ := hc
  rw [set_add_eq] at he he'
  obtain ⟨⟨t, ht⟩, ⟨u', hu'⟩, hcross⟩ := hatom
  have ht1 : t "low" = 1 := (hcross t ht u' hu').1
  have htmem : t ∈ sem gniProg (sth 1 0) := by
    rw [he]; exact Set.mem_union_left _ ht
  obtain ⟨t', ht', heq⟩ := hGNI (sth 1 0) (sth 0 0) t htmem
  have ht0 : t' "low" = 0 := by
    have : t' ∈ n₁' ∪ n₂' := he' ▸ ht'
    rcases this with h | h
    · exact (hcross t ht t' h).2
    · exact hQ t' h
  omega

end RelOL

/-! ## Coupling noninterference: nondeterminism is not leakage -/

namespace RelOL

def CNI (c : Cmd) : Prop := ⦃couple L⦄ c ~ c ⦃couple L⦄

/-- Publishes `0` or `1`, independently of the secret. -/
def secProg : Cmd := (low ::= 0) + (low ::= 1)

/-- The product-model `NI` rejects the secure `secProg`: the rectangle demands that
all cross pairs agree. -/
theorem not_NI_secProg : ¬ NI secProg := by
  intro h
  have hpost := quad_apply h (m := {st 0 0}) (m' := {st 0 0}) (atom_singleton_iff.mpr rfl)
  rw [semLift_singleton] at hpost
  have h0 : Function.update (st 0 0) "low" (0 : Int) ∈ sem secProg (st 0 0) := by
    simp [secProg]
  have h1 : Function.update (st 0 0) "low" (1 : Int) ∈ sem secProg (st 0 0) := by
    simp [secProg]
  have hbad := atom_pair_elim hpost h0 h1
  simp [L] at hbad

/-- Pair the branches by their public result and substitute the two assignments. -/
theorem secProg_derivation :
    Generic.Derives (couple L) secProg secProg (couple L) := by
  rol_vcg <;> simp [L]

/-- Coupling-NI accepts the program by soundness of the command proof. -/
theorem CNI_secProg : CNI secProg := secProg_derivation.sound

/-- Coupling-NI still rejects the leaky `prog`. -/
theorem not_CNI_prog : ¬ CNI prog := by
  intro h
  have := h {st 1 0} {st 0 0} (couple_singleton_iff.mpr rfl)
  symexec [prog, L, st_x, st_low] at this

theorem GNI_iff_coupleL {c : Cmd} :
    GNI c ↔ ∀ s s' : State, coupleL (fun t t' => t "low" = t' "low") (sem c s) (sem c s') :=
  Iff.rfl

theorem GNI_secProg : GNI secProg := by
  intro s s' t ht
  simp only [secProg, Cmd.add_def, sem_choice, sem_assign, Set.mem_union,
    Set.mem_singleton_iff] at ht
  rcases ht with rfl | rfl
  · exact ⟨Function.update s' "low" 0, by simp [secProg], by simp⟩
  · exact ⟨Function.update s' "low" 1, by simp [secProg], by simp⟩

end RelOL

/-! ## A loop that leaks: the two sides run different numbers of iterations -/

namespace RelOL

def leakBody : Cmd := x ::= x - 1 ;; low ::= low + 1

/-- Copies the positive part of the secret `x` into `low`. -/
def leakLoop : Cmd := WHILE x > 0 DO leakBody END

/-- One iteration on the left, none on the right. -/
def preLoop : RAssn State State := ⌈x = 1 ∧ x' = 0 ∧ low = 0 ∧ low' = 0⌉

theorem preLoop_sat : preLoop {st 1 0} {st 0 0} := by
  rw [preLoop, atom_singleton_iff]
  simp

/-- Two guard tests on the left and one on the right witness the leak. -/
theorem loop_leak_derivation :
    Generic.Derives preLoop leakLoop leakLoop (⌈low = 1 ∧ low' = 0⌉ ⊕ₒ ⊤ₒ) := by
  rol_fuel 2 1
  refine Generic.Derives.post (Q := ⌈low = 1 ∧ low' = 0⌉) ?_ (fun _ _ h => oplus_left_top h)
  rol_compute
  rintro s t ⟨hx, ht, hl, hr⟩
  simp [hx, ht, hl, hr, atom_singleton_iff]

theorem leak_insecure : ⦃preLoop⦄ leakLoop ~ leakLoop ⦃⌈low = 1 ∧ low' = 0⌉ ⊕ₒ ⊤ₒ⦄ :=
  loop_leak_derivation.sound

theorem not_NI_leakLoop : ¬ NI leakLoop := by
  intro hNI
  have hNI' : ⦃preLoop⦄ leakLoop ~ leakLoop ⦃⌈L⌉⦄ :=
    quad_consequence (atom_mono fun s s' h => by simp [L, h.2.2.1, h.2.2.2]) hNI fun _ _ h => h
  refine denial leak_insecure ?_ ⟨{st 1 0}, {st 0 0}, preLoop_sat⟩ hNI'
  rintro n n' hT hL
  obtain ⟨t, ht, t', ht', h1, h0⟩ := rel_true_positives hT
  have heq : t "low" = t' "low" := atom_pair_elim hL ht ht'
  omega

end RelOL
