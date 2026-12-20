import Kuno.Lang.Observation
import RelationalOutcomeLogic.Generic.Execution
import RelationalOutcomeLogic.Prob.Observation

/-!
# Relational proof rules for Kuno statements

Intermediate relations see the two complete states, including unread tapes.
Every rule constructs a pRelOL derivation. A projected exit law alone cannot
be substituted in a sequence.
-/

namespace Kuno.Logic
open Lang RelOL RelOL.Prob
open Generic (Derives couple Executes)

variable {w : ℕ} {g h : Shape} {p : Policy}
  {a c : Stmt w g} {b d : Stmt w h}
  {R S T : State w g → State w h → Prop}

/-- An alignment is a pRelOL proof between the actual interpreted commands. -/
abbrev Align (p : Policy) (R : State w g → State w h → Prop)
    (a : Stmt w g) (b : Stmt w h) (S : State w g → State w h → Prop) :=
  Derives (couple R) (interpret p a) (interpret p b) (couple S)

/-- A deterministic block certificate for pairing fragments of unequal length. -/
abbrev Update (p : Policy) (a : Stmt w g) (f : State w g → State w g) :=
  Executes (interpret p a) (fun s => Weight.pure (f s))

namespace Update

theorem op (x : Op w g) : Update p (.op x) (fun s => s.perform x) := Executes.act

theorem read (x : Slot g) (tag : String) (es : List (Expr w g)) :
    Update .tape (.read x tag es) (fun s => s.read x tag es) := Executes.act

theorem seq {f k : State w g → State w g} (left : Update p a f) (right : Update p c k) :
    Update p (.seq a c) (fun s => k (f s)) := by
  have cert := Executes.seq left right
  simp only [Weight.outcome_bind, Weight.pure_bind] at cert
  exact cert

end Update

namespace Align

/-- Strengthen the incoming relation and weaken the outgoing relation. -/
theorem consequence {R' S' : State w g → State w h → Prop}
    (pre : ∀ s t, R' s t → R s t) (proof : Align p R a b S)
    (post : ∀ s t, S s t → S' s t) : Align p R' a b S' :=
  Derives.consequence (Generic.couple_mono pre) proof (Generic.couple_mono post)

/-- Substitute two deterministic blocks into the desired postcondition. -/
theorem update {f : State w g → State w g} {k : State w h → State w h}
    (left : Update p a f) (right : Update p b k)
    (step : ∀ s t, R s t → S (f s) (k t)) : Align p R a b S :=
  Executes.coupling left right fun s t r => Coupled.pure (step s t r)

/-- The intermediate assertion must account for the inputs to both suffixes. -/
theorem seq (first : Align p R a b S) (second : Align p S c d T) :
    Align p R (.seq a c) (.seq b d) T :=
  Derives.seq first second

/-- Couple live reads by any joint law of two uniform words. If both sides
have already stopped, neither draws a word. -/
theorem draw {x : Slot g} {y : Slot h} {l r : String}
    {es : List (Expr w g)} {fs : List (Expr w h)}
    {D : Fin (2 ^ w) → Fin (2 ^ w) → Prop}
    (pair : Coupled D (uniform (2 ^ w)) (uniform (2 ^ w)))
    (sync : ∀ s t, R s t → s.active = t.active)
    (live : ∀ s t, R s t → s.active = true → ∀ i j, D i j → S (s.fill x i) (t.fill y j))
    (stop : ∀ s t, R s t → s.active = false → S s t) :
    Align .fresh R (.read x l es) (.read y r fs) S := by
  apply Derives.couple_ite (fun s t h => by rw [sync s t h])
  · apply Derives.couple_act
    intro s t h
    exact pair.pushforward (s.fill x) (t.fill y) (live s t h.1 h.2.1)
  · exact .skip_of_entail (Generic.couple_mono fun s t h =>
      stop s t h.1 (Bool.eq_false_iff.mpr h.2.1))

theorem branch {l : Test w g} {r : Test w h}
    (sync : ∀ s t, R s t → (l.guard s ↔ r.guard t))
    (yes : Align p (fun s t => R s t ∧ l.guard s) a b S)
    (no : Align p (fun s t => R s t ∧ ¬ l.guard s) c d S) :
    Align p R (.branch l a c) (.branch r b d) S :=
  Derives.couple_ite sync
    (yes.pre (Generic.couple_mono fun _ _ h => ⟨h.1, h.2.1⟩))
    (no.pre (Generic.couple_mono fun _ _ h => ⟨h.1, h.2.1⟩))

theorem loop {l : Test w g} {r : Test w h} (inv : State w g → State w h → Prop)
    (init : ∀ s t, R s t → inv s t)
    (sync : ∀ s t, inv s t → (l.guard s ↔ r.guard t))
    (body : Align p (fun s t => inv s t ∧ l.guard s) a b inv)
    (exit : ∀ s t, inv s t → ¬ l.guard s → S s t) :
    Align p R (.loop l a) (.loop r b) S :=
  Derives.couple_while_inv inv init sync
    (body.pre (Generic.couple_mono fun _ _ h => ⟨h.1, h.2.1⟩))
    (fun s t h no _ => exit s t h no)

/-- A single trial relates two do-while loops. Rejection restores the
precondition. Success, exhaustion and fault must all establish the exit
relation. This rule assumes neither termination nor a fixed retry limit. -/
theorem retry {l : Test w g} {r : Test w h}
    (trial : Align p R a b (fun s t =>
      (l.guard s ↔ r.guard t) ∧ (l.guard s → R s t) ∧ (¬ l.guard s → S s t))) :
    Align p R (.seq a (.loop l a)) (.seq b (.loop r b)) S :=
  seq trial (loop _ (fun _ _ h => h) (fun _ _ h => h.1)
    (trial.pre (Generic.couple_mono fun _ _ h => h.1.2.1 h.2))
    (fun _ _ h no => h.2.2 no))

end Align
end Kuno.Logic
