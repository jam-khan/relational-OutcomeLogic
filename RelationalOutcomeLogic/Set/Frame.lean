import RelationalOutcomeLogic.Set.Rules

/-!
# Framing and substitution for the two stores

A modifies set bounds the variables an action can write. The command rules
combine these bounds structurally, including through unbounded iteration.
A frame may depend on both stores. It must survive changes inside the two
write sets, which may be different.
-/

namespace RelOL

open Generic (Derives)
open OutcomeModel (SupportedIn osum)

/-- The two stores agree at each variable outside the write set. -/
def State.AgreeOutside (W : Finset String) (s t : State) : Prop :=
  ∀ x ∉ W, s x = t x

/-- A two-state predicate depends only on the unmodified parts of the stores. -/
def State.Stable (L R : Finset String) (F : State → State → Prop) : Prop :=
  ∀ s t u v, AgreeOutside L s u → AgreeOutside R t v → F s t → F u v

/-- Simultaneous substitution evaluates each right-hand side in its own
input store, then evaluates the relational assertion in the updated stores. -/
def State.subst (x : String) (e : State → Int) (y : String) (f : State → Int)
    (Q : State → State → Prop) (s t : State) : Prop :=
  Q (Function.update s x (e s)) (Function.update t y (f t))

/-- A structural bound on the variables a command can change. Opaque actions
must justify their own bounds on all possible return states. -/
inductive Cmd.Modifies (W : Finset String) : Cmd → Prop where
  | skip : Modifies W .skip
  | act {k : State → Set State} (step : ∀ s t, t ∈ k s → State.AgreeOutside W s t) :
      Modifies W (.act k)
  | seq {c d : Cmd} : Modifies W c → Modifies W d → Modifies W (.seq c d)
  | choice {c d : Cmd} : Modifies W c → Modifies W d → Modifies W (.choice c d)
  | ite {g : State → Prop} {c d : Cmd} : Modifies W c → Modifies W d → Modifies W (.ite g c d)
  | loop {g : State → Prop} {c : Cmd} : Modifies W c → Modifies W (.while g c)

namespace Cmd.Modifies

variable {W W' : Finset String} {c : Cmd}

/-- An assignment can change only its target variable. -/
theorem assign {x : String} {e : State → Int} (hx : x ∈ W) :
    Modifies W (Cmd.assign x e) := by
  apply act
  intro s t ht z hz
  change t = Function.update s x (e s) at ht
  rw [ht, Function.update_of_ne (show z ≠ x from fun eq => hz (eq.symm ▸ hx))]

/-- Every larger write set is also a valid bound. -/
theorem mono (hc : Modifies W c) (h : W ⊆ W') : Modifies W' c := by
  induction hc with
  | skip => exact .skip
  | act step => exact .act fun s t ht x hx => step s t ht x (fun h' => hx (h h'))
  | seq _ _ ih jh => exact .seq ih jh
  | choice _ _ ih jh => exact .choice ih jh
  | ite _ _ ih jh => exact .ite ih jh
  | loop _ ih => exact .loop ih

private def Keeps (W : Finset String) (X Y : Set State) :=
  ∀ t ∈ Y, ∃ s ∈ X, State.AgreeOutside W s t

private theorem Keeps.refl (X : Set State) : Keeps W X X :=
  fun t ht => ⟨t, ht, fun _ _ => rfl⟩

private theorem Keeps.trans {X Y Z : Set State} (p : Keeps W X Y) (q : Keeps W Y Z) :
    Keeps W X Z := by
  intro z hz
  obtain ⟨y, hy, q⟩ := q z hz
  obtain ⟨x, hx, p⟩ := p y hy
  exact ⟨x, hx, fun v hv => (p v hv).trans (q v hv)⟩

private def part (g : State → Prop) (X : Set State) := {s ∈ X | g s}

private theorem partition (g : State → Prop) (X : Set State) :
    part g X ∪ part (fun s => ¬ g s) X = X := by
  ext s
  simp only [part, Set.mem_union, Set.mem_ofPred_eq]
  tauto

private theorem guarded (g : State → Prop) (X : Set State) : SupportedIn g (part g X) :=
  set_supportedIn_iff.mpr fun _ h => h.2

-- Choose outputs of the body derivation round by round. This supplies both
-- the exact layers of the loop rule and the write bound for each exit.
private theorem loop_run {g : State → Prop}
    (body : ∀ X : Set State, ∃ Y, Derives (exactly X X) c c (exactly Y Y) ∧ Keeps W X Y)
    (X : Set State) :
    ∃ Y, Derives (exactly X X) (.while g c) (.while g c) (exactly Y Y) ∧ Keeps W X Y := by
  choose k hk keep using body
  let r : ℕ → Set State := Nat.rec X (fun _ A => k (part g A))
  let a := fun n => part g (r n)
  let e := fun n => part (fun s => ¬ g s) (r n)
  have init : a 0 ∪ e 0 = X := partition g X
  have inv (n : ℕ) : Keeps W X (r n) := by
    induction n with
    | zero => exact Keeps.refl _
    | succ n ih =>
      have active : Keeps W X (a n) := fun s hs => ih s hs.1
      exact active.trans (keep (a n))
  refine ⟨osum e, ?_, ?_⟩
  · have step (n : ℕ) : Derives (exactly (a n) (a n)) c c
        (exactly (a (n + 1) ∪ e (n + 1)) (a (n + 1) ∪ e (n + 1))) := by
      have split : a (n + 1) ∪ e (n + 1) = k (a n) := partition g (r (n + 1))
      rw [split]
      exact hk (a n)
    have proof := Derives.while_exact (g := g) (h := g) a e a e
      (fun n => ⟨guarded _ _, guarded _ _⟩) (fun n => ⟨guarded _ _, guarded _ _⟩) step
    rwa [set_add_eq, init] at proof
  · rw [set_osum_eq]
    intro t ht
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ht
    exact inv n t hn.1

private theorem run (hc : Modifies W c) (X : Set State) :
    ∃ Y, Derives (exactly X X) c c (exactly Y Y) ∧ Keeps W X Y := by
  induction hc generalizing X with
  | skip => exact ⟨X, .skip _, Keeps.refl _⟩
  | @act k step =>
    refine ⟨kleisli k X, .act_exact X X k k, ?_⟩
    intro t ht
    obtain ⟨s, hs, st⟩ := mem_kleisli.mp ht
    exact ⟨s, hs, step s t st⟩
  | seq _ _ ih jh =>
    obtain ⟨Y, p, a⟩ := ih X
    obtain ⟨Z, q, b⟩ := jh Y
    exact ⟨Z, p.seq q, a.trans b⟩
  | choice _ _ ih jh =>
    obtain ⟨Y, p, a⟩ := ih X
    obtain ⟨Z, q, b⟩ := jh X
    have proof := p.choice q
    rw [Generic.oplus_exactly] at proof
    exact ⟨Y ∪ Z, proof, fun t h => h.elim (a t) (b t)⟩
  | @ite g c d _ _ ih jh =>
    obtain ⟨Y, p, a⟩ := ih (part g X)
    obtain ⟨Z, q, b⟩ := jh (part (fun s => ¬ g s) X)
    have proof := Derives.ite (g := g) (h := g)
      (Generic.exactly_entail_iff.mpr ⟨guarded _ _, guarded _ _⟩)
      (Generic.exactly_entail_iff.mpr ⟨guarded _ _, guarded _ _⟩) p q
    rw [Generic.oplus_exactly, Generic.oplus_exactly, set_add_eq, partition] at proof
    refine ⟨Y ∪ Z, proof, ?_⟩
    rintro t (ht | ht)
    · obtain ⟨s, hs, st⟩ := a t ht
      exact ⟨s, hs.1, st⟩
    · obtain ⟨s, hs, st⟩ := b t ht
      exact ⟨s, hs.1, st⟩
  | loop _ ih => exact loop_run ih X

end Cmd.Modifies

section Frame

variable {L R : Finset String} {c d : RelOL.Cmd} {F A B : State → State → Prop}
  {P Q : RelOL.RAssn State State}

/-- Every output pair inherits a stable fact from some pair of inputs.
Weak atoms permit either command to diverge. -/
theorem Generic.Derives.preserve (left : RelOL.Cmd.Modifies L c)
    (right : RelOL.Cmd.Modifies R d)
    (stable : State.Stable L R F) : Derives (atomW F) c d (atomW F) := by
  apply Derives.of_exact
  intro X Y pre
  obtain ⟨U, p, a⟩ := left.run X
  obtain ⟨V, q, b⟩ := right.run Y
  refine (Derives.pair p q).post ((Generic.exactly_entail_iff (Q := atomW F)).mpr ?_)
  intro u hu v hv
  obtain ⟨s, hs, su⟩ := a u hu
  obtain ⟨t, ht, tv⟩ := b v hv
  exact stable s t u v su tv (pre s hs t ht)

/-- Keep a stable relation alongside any outcome assertion. -/
theorem Generic.Derives.frame (proof : Derives P c d Q)
    (left : RelOL.Cmd.Modifies L c)
    (right : RelOL.Cmd.Modifies R d) (stable : State.Stable L R F) :
    Derives (Generic.both P (atomW F)) c d (Generic.both Q (atomW F)) :=
  proof.conj (.preserve left right stable)

/-- Frame a stable conjunct inside a pair of strong atoms. Reachability
comes from the original derivation. -/
theorem Generic.Derives.frame_atom (proof : Derives (atom A) c d (atom B))
    (left : RelOL.Cmd.Modifies L c)
    (right : RelOL.Cmd.Modifies R d) (stable : State.Stable L R F) :
    Derives (atom fun s t => A s t ∧ F s t) c d (atom fun s t => B s t ∧ F s t) := by
  refine Derives.consequence ?_ (proof.frame left right stable) ?_
  · exact fun _ _ h => ⟨atom_mono (fun _ _ p => p.1) _ _ h,
      fun s hs t ht => (atom_pair_elim h hs ht).2⟩
  · exact fun _ _ h => ⟨h.1.1, h.1.2.1, fun s hs t ht =>
      ⟨atom_pair_elim h.1 hs ht, h.2 s hs t ht⟩⟩

/-- Frame a stable conjunct for partial correctness, without a termination premise. -/
theorem Generic.Derives.frame_atomW (proof : Derives (atomW A) c d (atomW B))
    (left : RelOL.Cmd.Modifies L c)
    (right : RelOL.Cmd.Modifies R d) (stable : State.Stable L R F) :
    Derives (atomW fun s t => A s t ∧ F s t) c d (atomW fun s t => B s t ∧ F s t) := by
  refine Derives.consequence ?_ (proof.frame left right stable) ?_
  · exact fun _ _ h => ⟨fun s hs t ht => (h s hs t ht).1,
      fun s hs t ht => (h s hs t ht).2⟩
  · exact fun _ _ h s hs t ht => ⟨h.1 s hs t ht, h.2 s hs t ht⟩

end Frame

section Substitution

variable {x y : String} {e f : State → Int} {A B : State → State → Prop}

/-- Assign in each store using the preimage of a two-state postcondition. -/
theorem Generic.Derives.assign_subst :
    Derives (atom (State.subst x e y f B))
      (RelOL.Cmd.assign x e) (RelOL.Cmd.assign y f) (atom B) :=
  .assign_atom fun _ _ h => h

/-- The same substitution works with weak atoms, even on empty input sets. -/
theorem Generic.Derives.assign_substW :
    Derives (atomW (State.subst x e y f B))
      (RelOL.Cmd.assign x e) (RelOL.Cmd.assign y f) (atomW B) := by
  apply Derives.act
  intro X Y h u hu v hv
  obtain ⟨s, hs, rfl⟩ := mem_kleisli.mp hu
  obtain ⟨t, ht, rfl⟩ := mem_kleisli.mp hv
  exact h s hs t ht

/-- Reduce paired assignments to a statewise implication for weak atoms. -/
theorem Generic.Derives.assign_atomW (step : ∀ s t, A s t → State.subst x e y f B s t) :
    Derives (atomW A)
      (RelOL.Cmd.assign x e) (RelOL.Cmd.assign y f) (atomW B) :=
  Derives.pre (atomW_mono step) .assign_substW

/-- Propagate the substituted weak atom to the preceding commands. -/
theorem Generic.Derives.seq_assign_atomW {P : RelOL.RAssn State State} {c d : RelOL.Cmd}
    (first : Derives P c d (atomW (State.subst x e y f B))) :
    Derives P (.seq c (RelOL.Cmd.assign x e)) (.seq d (RelOL.Cmd.assign y f)) (atomW B) :=
  first.seq .assign_substW

-- Each right-hand side uses the same one-store syntax as its assignment.
scoped syntax "⌈" rassn "⌉" noWs "[" ident " ↦ " rexp " | " ident " ↦ " rexp "]" : term
scoped syntax "⌈" rassn "⌉ʷ" noWs "[" ident " ↦ " rexp " | " ident " ↦ " rexp "]" : term

macro_rules
  | `(⌈$b:rassn⌉[$x:ident ↦ $e:rexp | $y:ident ↦ $f:rexp]) =>
    `(atom (State.subst $(Lean.quote x.getId.toString) ⟦$e:rexp⟧
      $(Lean.quote y.getId.toString) ⟦$f:rexp⟧ (fun s t => rassn% s t $b)))
  | `(⌈$b:rassn⌉ʷ[$x:ident ↦ $e:rexp | $y:ident ↦ $f:rexp]) =>
    `(atomW (State.subst $(Lean.quote x.getId.toString) ⟦$e:rexp⟧
      $(Lean.quote y.getId.toString) ⟦$f:rexp⟧ (fun s t => rassn% s t $b)))

end Substitution

end RelOL
