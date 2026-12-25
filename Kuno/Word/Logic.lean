import Kuno.Word.Contracts

/-! # Relational sampler proofs -/

/-!
## Statement rules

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

/-!
## From derivations to contracts

The two executions start with the same marginal input law. The proof may
couple their inputs differently. Only a final projection can hide the cursor.
-/

namespace Kuno.Logic
open Lang RelOL RelOL.Prob
open Generic (Derives couple exactly)
open scoped ENNReal

variable {w : ℕ} {g : Shape} {β : Type}
  {a b : Stmt w g} {s : Store w g} {u : Supply w}
  {Q : Result w → Result w → Prop} {I : Contract w g β}

def policy : Supply w → Policy
  | .fresh => .fresh
  | _ => .tape

noncomputable section

/-- Finite randomness is supplied at entry. Fresh randomness is drawn inside
the command. A replay request fixes the initial tape on both sides. -/
def inputs (s : Store w g) : Supply w → Weight (State w g)
  | .replay xs => Weight.pure { store := s, tape := xs }
  | .finite k => pushforward (fun xs => { store := s, tape := xs }) (iid (uniform (2 ^ w)) k)
  | .fresh => Weight.pure { store := s }

/-- A pRelOL derivation for a single call, before hiding any exit fields. -/
def Claim (s : Store w g) (u : Supply w) (a b : Stmt w g) (Q : Result w → Result w → Prop) :=
  Derives (exactly (inputs s u) (inputs s u)) (interpret (policy u) a) (interpret (policy u) b)
    (couple fun x y => Q x.result y.result)

/-- A derivation for every call that the interface admits. -/
def Proves (I : Contract w g β) (a b : Stmt w g) : Prop :=
  ∀ s u, I.allowed s u → Claim s u a b (fun x y => I.observe x = I.observe y)

/-- Choose a joint input law, align the programs, then discharge the exit relation. -/
theorem Claim.of_align {R S : State w g → State w g → Prop}
    (init : Coupled R (inputs s u) (inputs s u)) (steps : Align (policy u) R a b S)
    (exit : ∀ x y, S x y → Q x.result y.result) : Claim s u a b Q :=
  Derives.consequence (Generic.exactly_entail_iff.mpr init) steps (Generic.couple_mono exit)

/-- Work backward through deterministic blocks to an input coupling. -/
theorem Claim.of_updates {f k : State w g → State w g}
    (left : Update (policy u) a f) (right : Update (policy u) b k)
    (init : Coupled (fun x y => Q (f x).result (k y).result) (inputs s u) (inputs s u)) :
    Claim s u a b Q :=
  Claim.of_align init (Align.update (S := fun x y => Q x.result y.result) left right
    (fun _ _ h => h)) (fun _ _ h => h)

/-- A fresh pair of calls starts at two copies of the given state. -/
theorem Claim.of_fresh (steps : Align .fresh
    (fun x y => x = { store := s } ∧ y = { store := s }) a b
    (fun x y => Q x.result y.result)) : Claim s .fresh a b Q :=
  Claim.of_align (Coupled.pure ⟨rfl, rfl⟩) steps (fun _ _ h => h)

theorem Claim.post {T : Result w → Result w → Prop} (proof : Claim s u a b Q)
    (imp : ∀ x y, Q x y → T x y) : Claim s u a b T :=
  Derives.post proof (Generic.couple_mono fun x y => imp x.result y.result)

/-- Factoring out the initial distribution gives exactly the existing call semantics. -/
theorem law_eq (a : Stmt w g) (s : Store w g) (u : Supply w) :
    u.law a s = pushforward State.result (semLift (interpret (policy u) a) (inputs s u)) := by
  cases u with
  | replay => rw [Supply.law, inputs, semLift_pure]; rfl
  | fresh => rw [Supply.law, freshLaw, inputs, semLift_pure]; rfl
  | finite => rw [Supply.law, inputs, semLift, bind_pushforward, pushforward_bind]; rfl

theorem Claim.sound (proof : Claim s u a b Q) : Coupled Q (u.law a s) (u.law b s) := by
  rw [law_eq, law_eq]
  have h := Derives.sound proof _ _ (Generic.exactly_self _ _)
  exact Coupled.pushforward h State.result State.result (fun _ _ rel => rel)

/-- A derivation for each admitted call gives equality after applying the public observation. -/
theorem Proves.sound (proof : Proves I a b) : I.Equivalent a b :=
  Contract.Equivalent.ofCoupling fun s u ok => (proof s u ok).sound

theorem Proves.transcript (proof : Proves I a b) (client : I.Client) (n : ℕ) :
    I.transcript a client n [] = I.transcript b client n [] :=
  proof.sound.transcript client n

/-- A pRelOL proof of the pathwise bound supplies a coupling of exits. -/
theorem Improves.of_claim {saving : ℝ≥0∞}
    (proof : ∀ s u, I.allowed s u → Claim s u a b (fun x y =>
      I.observe x = I.observe y ∧ (y.cursor : ℝ≥0∞) + saving ≤ x.cursor))
    (total : ∀ s u, I.allowed s u → Weight.IsProbability (u.law a s))
    (finite : ∀ s u, I.allowed s u → exitWords (u.law a s) ≠ ∞) :
    Improves I a b saving :=
  Improves.ofCoupling (fun s u ok => (proof s u ok).sound) total finite

end
end Kuno.Logic

/-!
## Unequal blocks of draws

For a fixed buffer we permute two words before execution, keeping the suffix.
For fresh draws the unused half of the coupling is marginalized out. No
operational read is inserted into the optimized program.
-/

namespace Kuno.Logic
open Lang RelOL RelOL.Prob
open Generic (Executes)
open scoped ENNReal
noncomputable section

variable {w : ℕ} {g h : Shape} {α : Type}
private abbrev U (w : ℕ) := Fin (2 ^ w)
private def joint (w : ℕ) : Weight (U w × U w) :=
  fun p => uniform (2 ^ w) p.1 * uniform (2 ^ w) p.2

private theorem joint_bind (f : U w × U w → Weight α) :
    Weight.bind (joint w) f =
      Weight.bind (uniform (2 ^ w)) (fun i => Weight.bind (uniform (2 ^ w)) fun j => f (i,j)) := by
  funext y
  simp only [Weight.bind_apply, joint, tsum_fintype, Fintype.sum_prod_type, Finset.mul_sum,
    mul_assoc]

private theorem permute (e : Equiv.Perm (U w × U w)) :
    Coupled (fun p q => q = e p) (joint w) (joint w) :=
  coupled_bijection e (fun _ => rfl) (fun _ _ => rfl)

/-- Expose two iid words without unfolding the law of the whole buffer. -/
theorem inputs_pair {s : Store w g} {k : ℕ} (e : Equiv.Perm (U w × U w))
    {R : State w g → State w g → Prop}
    (rel : ∀ p : U w × U w, ∀ xs : Tape w,
      R { store := s, tape := p.1 :: p.2 :: xs }
        { store := s, tape := (e p).1 :: (e p).2 :: xs }) :
    Coupled R (inputs s (.finite (k + 2))) (inputs s (.finite (k + 2))) := by
  have split : inputs s (.finite (k + 2)) =
      Weight.bind (joint w) fun p =>
        pushforward (fun xs => ({ store := s, tape := p.1 :: p.2 :: xs } : State w g))
          (iid (uniform (2 ^ w)) k) := by
    rw [inputs, iid, iid, joint_bind]
    simp only [pushforward_bind, pushforward_pushforward]
  rw [split]
  apply (permute e).bind
  rintro p _ rfl
  exact coupled_same_draw fun xs _ => rel p xs

/-- Lift a coupling of trials to equal-length tapes, relating every pair of
corresponding words even if the sampler stops before the end. -/
theorem inputs_iid {s : Store w g} {k : ℕ}
    {D : U w → U w → Prop} (pair : Coupled D (uniform (2 ^ w)) (uniform (2 ^ w)))
    {R : State w g → State w g → Prop}
    (rel : ∀ xs ys, List.Forall₂ D xs ys →
      R { store := s, tape := xs } { store := s, tape := ys }) :
    Coupled R (inputs s (.finite k)) (inputs s (.finite k)) := by
  rw [inputs]
  exact (coupled_iid pair k).pushforward _ _ rel

/-- A fresh read acts only on a running state. -/
theorem read_exec (x : Slot g) (l : String) (es : List (Expr w g)) :
    Executes (interpret .fresh (.read x l es)) (fun s =>
      if s.active then pushforward (s.fill x) (uniform (2 ^ w)) else Weight.pure s) :=
  Executes.ite (g := fun s : State w g => s.active = true) Executes.act Executes.skip

/-- Read then transform the state deterministically, keeping the draw explicit. -/
theorem read_update {a : Stmt w g} {f : State w g → State w g}
    (x : Slot g) (l : String) (es : List (Expr w g)) (tail : Update .fresh a f) :
    Executes (interpret .fresh (.seq (.read x l es) a)) (fun s =>
      if s.active then pushforward (fun i => f (s.fill x i)) (uniform (2 ^ w))
      else Weight.pure (f s)) := by
  have cert := (read_exec x l es).seq tail
  have eq (s : State w g) :
      Weight.bind (if s.active then pushforward (s.fill x) (uniform (2 ^ w)) else Weight.pure s)
        (fun t => Weight.pure (f t)) =
      if s.active then pushforward (fun i => f (s.fill x i)) (uniform (2 ^ w))
      else Weight.pure (f s) := by
    split
    · rw [bind_pushforward]; rfl
    · rw [Weight.pure_bind]
  simp only [Weight.outcome_bind, eq] at cert
  exact cert

/-- Replace two live fresh reads with one. The local obligation compares
the two final states on every pair and the first word of its permutation. -/
theorem Align.fuse {x y : Slot g} {z : Slot h} {l m n : String}
    {es fs : List (Expr w g)} {gs : List (Expr w h)}
    {a : Stmt w g} {b : Stmt w h} {f : State w g → State w g} {k : State w h → State w h}
    {R S : State w g → State w h → Prop}
    (e : Equiv.Perm (U w × U w)) (left : Update .fresh a f) (right : Update .fresh b k)
    (live : ∀ s t, R s t → s.active = true ∧ t.active = true)
    (rel : ∀ s t, R s t → ∀ p : U w × U w,
      S (f ((s.fill x p.1).fill y p.2)) (k (t.fill z (e p).1))) :
    Align .fresh R (.seq (.read x l es) (.seq (.read y m fs) a)) (.seq (.read z n gs) b) S := by
  apply Executes.coupling ((read_exec x l es).seq (read_update y m fs left))
    (read_update z n gs right)
  intro s t st
  obtain ⟨hs, ht⟩ := live s t st
  have active (i : U w) : (s.fill x i).active = true := hs
  simp only [Weight.outcome_bind, hs, ht, ite_true, bind_pushforward, active]
  have proj := (permute e).pushforward (fun p => f ((s.fill x p.1).fill y p.2))
    (fun p => k (t.fill z p.1)) (S := S) (by rintro p _ rfl; exact rel s t st p)
  unfold pushforward at proj
  rw [joint_bind, joint_bind] at proj
  have one := uniform_prob (by positivity : 0 < 2 ^ w)
  simp only [Weight.bind_const_of_isProbability _ one] at proj
  exact proj

end
end Kuno.Logic

/-!
## Eliminating a private draw

Factor the original ticket space as a new ticket and a discarded coordinate.
A bijection proves both uniformity of the new ticket and independence from
the discarded coordinate. The observation can retain any part of the history
for which the local simulation goes through.
-/

namespace Kuno.Logic
open RelOL RelOL.Prob
open Generic (Derives)
open scoped ENNReal
noncomputable section

variable {A B C X Y : Type} [Fintype A] [Fintype B]

/-- State-dependent draw fusion with a local obligation on the public outputs. -/
theorem fuseTickets [Finite C] [Nonempty C] {R S : X → Y → Prop} {f : X → A → X} {g : Y → B → Y}
    (e : ∀ x y, R x y → A ≃ B × C)
    (step : ∀ x y (h : R x y) a, S (f x a) (g y (e x y h a).1)) :
    Derives (couple R) (Cmd.draw (fun _ => flat A) f) (Cmd.draw (fun _ => flat B) g)
      (couple S) := by
  apply Derives.couple_act
  intro x y h
  exact (compress (e x y h) (R := fun a b => S (f x a) (g y b))
    (step x y h)).pushforward _ _ fun _ _ rel => rel

/-- Close a draw proof at an observable reply, allowing different ticket types. -/
def Draws (f : A → X) (g : B → X) :=
  Derives (couple (Eq : X → X → Prop)) (Cmd.draw (fun _ => flat A) (fun _ => f))
    (Cmd.draw (fun _ => flat B) (fun _ => g)) (couple Eq)

theorem Draws.of_equiv [Finite C] [Nonempty C] {f : A → X} {g : B → X}
    (e : A ≃ B × C) (h : ∀ a, f a = g (e a).1) : Draws f g :=
  fuseTickets (fun _ _ _ => e) (fun _ _ _ => h)

theorem Draws.sound {f : A → X} {g : B → X} (proof : Draws f g) :
    pushforward f (flat A) = pushforward g (flat B) := by
  classical
  by_cases ne : Nonempty X
  · obtain ⟨x⟩ := ne
    have h := Derives.sound proof _ _ (Coupled.pure (rfl : x = x))
    simp only [Weight.outcome_bind, Weight.pure_bind] at h
    exact coupled_eq_iff.mp h
  · exact funext fun x => (ne ⟨x⟩).elim

variable {n m d M : ℕ} {f g : ℕ → X}

/-- Drop a common multiplicity. Each block of d consecutive tickets must
produce the same public value. -/
theorem Draws.divide (hd : 0 < d) (same : ∀ i < m * d, f i = g (i / d)) :
    Draws (fun i : Fin (m * d) => f i) (fun j : Fin m => g j) := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact Draws.of_equiv finProdFinEquiv.symm (fun i => same i i.isLt)

/-- The accepted-ticket law can also come from a command derivation. -/
theorem Draws.bounded (proof : Draws (fun i : Fin n => f i) (fun j : Fin m => g j))
    (hn : 0 < n) (hm : 0 < m) (ln : n ≤ M) (lm : m ≤ M)
    (same : M % n = M % m) (i k : ℕ) :
    pushforward (scanned n f i) (iid (uniform M) k) =
      pushforward (scanned m g i) (iid (uniform M) k) :=
  bounded_of_law proof.sound hn hm ln lm same i k

end
end Kuno.Logic

/-!
## Adaptive clients

Expected consumption for a client that can choose to stop after each
reply. Each issued call incurs its charge, even if the client later diverges.
-/

namespace Kuno.Logic
open Lang RelOL RelOL.Prob
open scoped ENNReal
noncomputable section

variable {w : ℕ} {g : Shape} {β : Type} {I : Contract w g β}
  {a b : Stmt w g} {saving : ℝ≥0∞}

/-- Sum a per-call expected charge along the same public histories as
`Contract.transcript`. A client stop has zero cost. -/
def expected (c : Stmt w g) (client : I.Client) (charge : I.Request → ℝ≥0∞) :
    ℕ → I.History → ℝ≥0∞
  | 0, _ => 0
  | n + 1, h => Weight.expectation (client.next h) fun
    | none => 0
    | some q => charge q + Weight.expectation (pushforward I.observe (q.val.2.law c q.val.1))
        (fun y => expected c client charge n ((q, y) :: h))

/-- Charge the expected cursor on each issued call. Use for normalized samplers. -/
def expectedWords (c : Stmt w g) (client : I.Client) :=
  expected c client (fun q => exitWords (q.val.2.law c q.val.1))

/-- The expected number of issued calls can be smaller than the horizon. -/
def expectedCalls (c : Stmt w g) (client : I.Client) :=
  expected c client (fun _ => 1)

/-- Savings accumulate with the expected number of calls, including for
randomized clients whose later arguments depend on earlier responses. -/
theorem Improves.adaptive (proof : Improves I a b saving) (client : I.Client) (n : ℕ)
    (h : I.History) :
    expectedWords b client n h + saving * expectedCalls a client n h ≤
      expectedWords a client n h := by
  unfold expectedWords expectedCalls
  induction n generalizing h with
  | zero => simp [expected]
  | succ n ih =>
    rw [expected, expected, expected, ← expectation_const_mul_cost,
      ← Weight.expectation_add_cost]
    apply Weight.expectation_mono_on_support
    rintro (_ | q) _
    · simp
    · dsimp only
      rw [← proof.same q.val.1 q.val.2 q.property, mul_add, mul_one,
        ← expectation_const_mul_cost, add_add_add_comm, ← Weight.expectation_add_cost]
      exact add_le_add (proof.bound _ _ q.property)
        (Weight.expectation_mono_on_support _ fun y _ => ih ((q, y) :: h))

end
end Kuno.Logic
