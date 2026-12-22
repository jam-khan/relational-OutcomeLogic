import Kuno.Lang.Distributions
import Kuno.Sampling.Syntax

/-!
# Sampling from independent fresh input

Each live request draws independently. The cursor counts successful source
draws. It agrees with the word counter on embedded entries. A bounded draw
may later require several words, so its physical cost needs a separate proof.
Checkpoint annotations describe exhaustion on finite input and are inert here.
-/

namespace Kuno.Sampling

open Lang RelOL
open RelOL.Prob hiding Cmd
open scoped ENNReal

noncomputable section

variable {w : Nat} {g h : Shape} {β γ : Type}

/-- Install an accepted value and count one abstract draw. -/
def accept (s : State w g) (x : Slot g) (i : Nat) : State w g :=
  { s with store := s.store.put x (.ofNat w i), cursor := s.cursor + 1 }

/-- Accepted values below a word bound are represented without wraparound. -/
theorem accept_value (s : State w g) (x : Slot g) {i : Nat} (hi : i < 2 ^ w) :
    ((accept s x i).store.slot[x.val]).toNat = i := by
  simp [accept, Store.put, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]

/-- Reading a point of an injective image recovers its original weight. -/
theorem pushforward_point (μ : Weight β) {f : β → γ}
    (inj : Function.Injective f) (i : β) : pushforward f μ (f i) = μ i := by
  rw [pushforward, Weight.bind_apply, tsum_eq_single i]
  · simp [Weight.pure_apply]
  · intro j ne
    simp [Weight.pure_apply, show f i ≠ f j from fun h => ne (inj h).symm]

/-- The existing bounded-integer entry faults on a zero divisor. A zero
bound has that same visible failure here, before consuming randomness. -/
def invalidBound (s : State w g) : State w g :=
  { s with store := { s.store with control := .fault .divideZero } }

/-- A positive bound chooses uniformly from exactly its finite interval. -/
def below (s : State w g) (x : Slot g) (n : Nat) : Weight (State w g) :=
  if n = 0 then Weight.pure (invalidBound s)
  else pushforward (fun i : Fin n => accept s x i.val) (Kuno.uniform n)

theorem below_probability (s : State w g) (x : Slot g) (n : Nat) :
    Weight.IsProbability (below s x n) := by
  unfold below
  split
  · exact Weight.isProbability_pure _
  · rename_i h
    simpa only [Weight.IsProbability, mass_pushforward] using uniform_prob (Nat.pos_of_ne_zero h)

namespace Cmd

/-- Structural translation to the probability calculus. A loop uses the
increasing limit of its finite unfoldings, with divergence as missing mass. -/
def interpret : Cmd w g → Prob.Cmd (State w g)
  | .op a => .assign (fun s => s.perform a)
  | .word x _ => .ite (fun s => s.active = true)
      (Prob.Cmd.draw (fun _ => Kuno.uniform (2 ^ w)) (fun s => s.fill x)) .skip
  | .uniform x n _ => .sample fun s =>
      if s.active then below s x (n.eval s.store).toNat else Weight.pure s
  | .seq a b => .seq a.interpret b.interpret
  | .branch p c d => .ite p.guard c.interpret d.interpret
  | .loop p c => .while p.guard c.interpret

/-- The state distribution retains private slots so a suffix can use them. -/
def run (c : Cmd w g) : State w g → Weight (State w g) := sem c.interpret

theorem normalized (c : Cmd w g) : c.interpret.Normalized := by
  induction c with
  | op => exact Prob.Cmd.normalized_assign _
  | word =>
    simp only [interpret, Prob.Cmd.Normalized, Prob.Cmd.normalized_draw]
    exact ⟨fun _ => uniform_prob (by positivity), trivial⟩
  | uniform =>
    rw [interpret, Prob.Cmd.normalized_sample]
    intro s
    split
    · exact below_probability ..
    · exact Weight.isProbability_pure _
  | seq _ _ a b | branch _ _ _ a b => exact ⟨a, b⟩
  | loop _ _ a => exact a

theorem subprob (c : Cmd w g) (s : State w g) : Weight.IsSubprob (c.run s) :=
  sem_isSubprob c.normalized s

/-- Compatibility holds before closing over the store or hiding the counter. -/
@[simp] theorem interpret_ofStmt (a : Stmt w g) :
    (ofStmt a).interpret = Lang.interpret .fresh a := by
  induction a <;> simp [ofStmt, interpret, Lang.interpret, *]

variable {s : State w g} {x : Slot g} {e : Expr w g} {k : OnEmpty w g}
  {p : Test w g} {a b : Cmd w g}

theorem run_stopped (c : Cmd w g) (hs : s.active = false) : c.run s = Weight.pure s := by
  unfold run
  induction c with
  | op => simp [interpret, State.perform, hs]
  | word => rw [interpret, sem_ite_neg (by simp [hs]), sem_skip]
  | uniform => simp [interpret, hs]
  | seq _ _ ha hb => rw [interpret, sem_seq, ha, Weight.pure_bind, hb]
  | branch _ _ _ _ hd =>
    rw [interpret, sem_ite_neg (by simp [Test.guard, Test.holds, hs]), hd]
  | loop => rw [interpret, sem_while_neg (by simp [Test.guard, Test.holds, hs])]

theorem run_word (hs : s.active = true) :
    (word x k).run s = pushforward (s.fill x) (Kuno.uniform (2 ^ w)) := by
  rw [run, interpret, sem_ite_pos (by exact hs)]
  rfl

theorem run_uniform (hs : s.active = true) :
    (uniform x e k).run s = below s x (e.eval s.store).toNat := by
  simp only [run, interpret, sem_sample, hs, ↓reduceIte]

theorem run_invalid (hs : s.active = true) (zero : (e.eval s.store).toNat = 0) :
    (uniform x e k).run s = Weight.pure (invalidBound s) := by
  rw [run_uniform hs, zero, below, ite_eq_left rfl]

/-- A live draw assigns mass 1/n to each of the n distinct successor states.
The bound is evaluated in the incoming store, even when it mentions x. -/
theorem uniform_point (hs : s.active = true) (i : Fin (e.eval s.store).toNat) :
    (uniform x e k).run s (accept s x i.val) = ((e.eval s.store).toNat : ℝ≥0∞)⁻¹ := by
  have inj : Function.Injective (fun j : Fin (e.eval s.store).toNat => accept s x j.val) := by
    intro a b eq
    have h := congrArg (fun t : State w g => (t.store.slot[x.val]).toNat) eq
    exact Fin.ext ((accept_value s x (a.isLt.trans (e.eval s.store).isLt)).symm.trans
      (h.trans (accept_value s x (b.isLt.trans (e.eval s.store).isLt))))
  rw [run_uniform hs, below, ite_eq_right (Fin.pos i).ne']
  exact pushforward_point _ inj i

/-- A loop whose live body returns to its entry state with certainty has
no exits. The least fixed point keeps this distinct from a fault. -/
theorem run_loop_stuck (hp : p.holds s = true) (body : a.run s = Weight.pure s) :
    (loop p a).run s = 0 := by
  have empty (n : Nat) : loopIter p.guard a.run n s = 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [loopIter_succ_pos (show p.guard s from hp), body, Weight.pure_bind, ih]
  change (⨆ n, loopIter p.guard a.run n s) = 0
  simp only [empty, iSup_const]

/-! ## Equations for calculating a law

The continuation can read the entire state until the last command. These
equations keep intermediate states out of sums over the state space.
-/

/-- Run a fragment and apply a probabilistic continuation. -/
def after (c : Cmd w g) (s : State w g) (f : State w g → Weight β) : Weight β :=
  Weight.bind (c.run s) f

variable (f : State w g → Weight β)

theorem after_stopped (c : Cmd w g) (hs : s.active = false) : c.after s f = f s := by
  rw [after, run_stopped c hs, Weight.pure_bind]

theorem after_op (o : Op w g) (s : State w g) : (op o).after s f = f (s.perform o) :=
  Weight.pure_bind _ _

theorem after_seq (a b : Cmd w g) (s : State w g) :
    (seq a b).after s f = a.after s (fun t => b.after t f) :=
  Weight.bind_assoc _ _ _

theorem after_word (hs : s.active = true) :
    (word x k).after s f = Weight.bind (Kuno.uniform (2 ^ w)) (fun i => f (s.fill x i)) := by
  rw [after, run_word hs, bind_pushforward]

theorem after_uniform {n : Nat} (hs : s.active = true)
    (value : (e.eval s.store).toNat = n) (pos : 0 < n) :
    (uniform x e k).after s f =
      Weight.bind (Kuno.uniform n) (fun i => f (accept s x i.val)) := by
  rw [after, run_uniform hs, value, below, ite_eq_right pos.ne', bind_pushforward]

theorem after_invalid (hs : s.active = true) (zero : (e.eval s.store).toNat = 0) :
    (uniform x e k).after s f = f (invalidBound s) := by
  rw [after, run_invalid hs zero, Weight.pure_bind]

theorem after_branch_yes (hp : p.holds s = true) :
    (branch p a b).after s f = a.after s f := by
  rw [after, run, interpret, sem_ite_pos (show p.guard s from hp)]
  rfl

theorem after_branch_no (hp : p.holds s = false) :
    (branch p a b).after s f = b.after s f := by
  rw [after, run, interpret, sem_ite_neg (by simp [Test.guard, hp])]
  rfl

theorem after_loop_step (hp : p.holds s = true) :
    (loop p a).after s f = a.after s (fun t => (loop p a).after t f) := by
  rw [after, run, interpret, sem_while_pos (show p.guard s from hp), semLift, Weight.bind_assoc]
  rfl

theorem after_loop_exit (hp : p.holds s = false) :
    (loop p a).after s f = f s := by
  rw [after, run, interpret, sem_while_neg (by simp [Test.guard, hp]), Weight.pure_bind]

end Cmd

namespace Program

/-- The fresh law includes return or fault, memory, and the number of draws. -/
def law (p : Program w g) (s : Store w g) : Weight (Result w) :=
  p.body.after { store := s } (fun t => Weight.pure t.result)

/-- Expected source draws on exits. Use with a total-mass proof to account
for an entire call. A bounded draw counts once regardless of implementation. -/
def expectedDraws (p : Program w g) (s : Store w g) : ℝ≥0∞ :=
  Weight.expectation (p.law s) fun r => r.cursor

theorem subprob (p : Program w g) (s : Store w g) : Weight.IsSubprob (p.law s) :=
  (p.body.subprob _).bind fun _ => Weight.isSubprob_pure _

/-- Embedding an executable entry preserves its full fresh-input distribution. -/
@[simp] theorem law_ofEntry (e : Entry w g) (s : Store w g) :
    (ofEntry e).law s = freshLaw e.body s := by
  simp only [law, ofEntry, Cmd.after, Cmd.run, Cmd.interpret_ofStmt]
  rfl

theorem law_of_projection {p : Program w g} {e : Entry w g} (h : p.toEntry? = some e)
    (s : Store w g) : p.law s = freshLaw e.body s := by
  rw [toEntry?_eq_some_iff.mp h, law_ofEntry]

end Program

/-! ## Replacing fragments

The relation between fragments includes any private slots used later.
Only a complete program may discard them through a public observation.
-/

/-- Starting from related states, the two commands have terminating
distributions coupled on the postcondition. -/
def Relates (R : State w g → State w h → Prop) (a : Cmd w g) (b : Cmd w h)
    (S : State w g → State w h → Prop) : Prop :=
  ∀ s t, R s t → Coupled S (a.run s) (b.run t)

namespace Relates

variable {R S T : State w g → State w h → Prop} {a c : Cmd w g} {b d : Cmd w h}
  {p : Test w g} {q : Test w h} {x : Slot g} {y : Slot h}
  {k : OnEmpty w g} {l : OnEmpty w h}

theorem consequence {R' S' : State w g → State w h → Prop}
    (pre : ∀ s t, R' s t → R s t) (step : Relates R a b S)
    (post : ∀ s t, S s t → S' s t) : Relates R' a b S' :=
  fun s t r => (step s t (pre s t r)).mono post

theorem same (a : Cmd w g) : Relates Eq a a Eq := by
  rintro s _ rfl
  exact Coupled.refl _

/-- Composition allows a different number of instructions on either side. -/
theorem seq (first : Relates R a b S) (second : Relates S c d T) :
    Relates R (.seq a c) (.seq b d) T :=
  fun s t r => (first s t r).bind _ _ second

theorem op {u : Op w g} {v : Op w h}
    (step : ∀ s t, R s t → S (s.perform u) (t.perform v)) :
    Relates R (.op u) (.op v) S :=
  fun s t r => Coupled.pure (step s t r)

theorem branch (sync : ∀ s t, R s t → (p.guard s ↔ q.guard t))
    (yes : Relates (fun s t => R s t ∧ p.guard s) a b S)
    (no : Relates (fun s t => R s t ∧ ¬p.guard s) c d S) :
    Relates R (.branch p a c) (.branch q b d) S := by
  intro s t r
  simp only [Cmd.run, Cmd.interpret]
  by_cases hp : p.guard s
  · rw [sem_ite_pos hp, sem_ite_pos ((sync s t r).mp hp)]
    exact yes s t ⟨r, hp⟩
  · rw [sem_ite_neg hp, sem_ite_neg (mt (sync s t r).mpr hp)]
    exact no s t ⟨r, hp⟩

/-- Use the probability calculus's synchronized loop rule on the two
body kernels. The invariant need not imply termination. -/
theorem loop (I : State w g → State w h → Prop)
    (init : ∀ s t, R s t → I s t)
    (sync : ∀ s t, I s t → (p.guard s ↔ q.guard t))
    (body : Relates (fun s t => I s t ∧ p.guard s) a b I)
    (exit : ∀ s t, I s t → ¬p.guard s → S s t) :
    Relates R (.loop p a) (.loop q b) S := by
  have proof : Generic.Derives (couple R)
      (.while p.guard (.act a.run)) (.while q.guard (.act b.run)) (couple S) :=
    Generic.Derives.couple_while_inv I init sync
      (.couple_act fun s t h => body s t ⟨h.1, h.2.1⟩)
      (fun s t i hp _ => exit s t i hp)
  intro s t r
  have h := proof.sound _ _ (Coupled.pure r)
  simp only [Weight.outcome_bind, Weight.pure_bind] at h
  exact h

theorem word (sync : ∀ s t, R s t → s.active = t.active)
    (draw : ∀ s t, R s t → s.active = true → ∀ i, S (s.fill x i) (t.fill y i))
    (stop : ∀ s t, R s t → s.active = false → S s t) :
    Relates R (.word x k) (.word y l) S := by
  intro s t r
  cases hs : s.active with
  | false =>
    rw [Cmd.run_stopped _ hs, Cmd.run_stopped _ ((sync s t r).symm.trans hs)]
    exact Coupled.pure (stop s t r hs)
  | true =>
    rw [Cmd.run_word hs, Cmd.run_word ((sync s t r).symm.trans hs)]
    exact coupled_same_draw fun i _ => draw s t r hs i

/-- Share an integer between equal positive bounds. Values of the bounds
and the postcondition can depend on the entire incoming pair of states. -/
theorem uniform {e : Expr w g} {f : Expr w h}
    (sync : ∀ s t, R s t → s.active = t.active)
    (bounds : ∀ s t, R s t → s.active = true →
      0 < (e.eval s.store).toNat ∧ (e.eval s.store).toNat = (f.eval t.store).toNat)
    (draw : ∀ s t, R s t → s.active = true → ∀ i, i < (e.eval s.store).toNat →
      S (accept s x i) (accept t y i))
    (stop : ∀ s t, R s t → s.active = false → S s t) :
    Relates R (.uniform x e k) (.uniform y f l) S := by
  intro s t r
  cases hs : s.active with
  | false =>
    rw [Cmd.run_stopped _ hs, Cmd.run_stopped _ ((sync s t r).symm.trans hs)]
    exact Coupled.pure (stop s t r hs)
  | true =>
    obtain ⟨pos, eq⟩ := bounds s t r hs
    rw [Cmd.run_uniform hs, Cmd.run_uniform ((sync s t r).symm.trans hs), ← eq]
    simp only [below, ite_eq_right pos.ne']
    exact coupled_same_draw fun i _ => draw s t r hs i.val i.isLt

/-- A replacement may use a different local frame. Coupling its entry and
exit states suffices for equality of the caller's observations. -/
theorem observe {p : Program w g} {q : Program w h} {s : Store w g} {t : Store w h}
    (body : Relates R p.body q.body S) (init : R { store := s } { store := t })
    (view : Result w → β) (post : ∀ a b, S a b → view a.result = view b.result) :
    pushforward view (p.law s) = pushforward view (q.law t) := by
  have joint := body _ _ init
  change pushforward view (pushforward State.result _) =
    pushforward view (pushforward State.result _)
  rw [pushforward_pushforward, pushforward_pushforward]
  exact coupled_eq_iff.mp (joint.pushforward _ _ post)

end Relates

/-! ## Observable equivalence for fresh input -/

/-- The caller specifies an input domain and the visible part of each exit.
An observer of the cursor sees source draws, including raw word requests. -/
structure Contract (w : Nat) (g : Shape) (β : Type) where
  allowed : Store w g → Prop
  observe : Result w → β

namespace Contract

/-- Retain control and final memory while hiding the draw count. -/
def closed (ok : Store w g → Prop) : Contract w g (Control w × Array (Array (Word w))) :=
  ⟨ok, Result.closed⟩

/-- Retain the complete result, including draw count. -/
def counting (ok : Store w g → Prop) : Contract w g (Result w) := ⟨ok, id⟩

/-- Missing mass remains observable. No conditioning on success occurs. -/
def Equivalent (I : Contract w g β) (p q : Program w g) : Prop :=
  ∀ s, I.allowed s → pushforward I.observe (p.law s) = pushforward I.observe (q.law s)

variable {I : Contract w g β} {p q r : Program w g}

theorem Equivalent.refl (p : Program w g) : I.Equivalent p p := fun _ _ => rfl

theorem Equivalent.symm (h : I.Equivalent p q) : I.Equivalent q p :=
  fun s ok => (h s ok).symm

theorem Equivalent.trans (h : I.Equivalent p q) (j : I.Equivalent q r) : I.Equivalent p r :=
  fun s ok => (h s ok).trans (j s ok)

theorem Equivalent.map (h : I.Equivalent p q) (view : β → γ) :
    (Contract.mk I.allowed (view ∘ I.observe)).Equivalent p q := by
  intro s ok
  have eq := congrArg (pushforward view) (h s ok)
  rw [pushforward_pushforward, pushforward_pushforward] at eq
  exact eq

/-- A randomized client may use the visible reply in its own computation. -/
theorem Equivalent.bind (h : I.Equivalent p q) (s : Store w g) (ok : I.allowed s)
    (next : β → Weight γ) :
    Weight.bind (p.law s) (fun r => next (I.observe r)) =
      Weight.bind (q.law s) (fun r => next (I.observe r)) := by
  rw [← bind_pushforward I.observe _ next, ← bind_pushforward I.observe _ next, h s ok]

/-- Close a local coupling only after proving agreement on the public result. -/
theorem Equivalent.ofRelates {R S : State w g → State w g → Prop}
    (init : ∀ s, I.allowed s → R { store := s } { store := s })
    (body : Relates R p.body q.body S)
    (post : ∀ s t, S s t → I.observe s.result = I.observe t.result) :
    I.Equivalent p q :=
  fun s ok => body.observe (p := p) (q := q) (init s ok) I.observe post

/-- An exact interface to the existing contracts, admitting fresh calls only. -/
def freshOnly (I : Contract w g β) : Lang.Contract w g β where
  allowed s
    | .fresh => I.allowed s
    | .finite _ | .replay _ => False
  observe := I.observe

theorem ofEntry_iff (I : Contract w g β) (a b : Entry w g) :
    I.Equivalent (.ofEntry a) (.ofEntry b) ↔ I.freshOnly.Equivalent a.body b.body := by
  constructor
  · intro step s u ok
    cases u with
    | fresh => simpa [freshOnly, Supply.law] using step s ok
    | finite | replay => exact False.elim ok
  · intro step s ok
    simpa [freshOnly, Supply.law] using step s .fresh ok

end Contract

end
end Kuno.Sampling
