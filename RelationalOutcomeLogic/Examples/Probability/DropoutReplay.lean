import RelationalOutcomeLogic.Tactics

/-!
# Dropout checkpoint replay

An abstract stream is a tape with a cursor. Saving a mask and saving its
stream interval must produce the same forward and backward observations.
The trace is a ghost observation, never consulted by the program. An
incorrect replay reads at the live cursor instead of the saved offset.
-/

namespace RelOL.Prob.DropoutReplay

open scoped ENNReal
open Generic (Derives)

abbrev Tape := ℕ → Bool
abbrev Mask := List Bool
abbrev Slice := ℕ × ℕ

/-- The reference stores masks. The checkpoint implementation stores intervals. -/
structure Store (α : Type) where
  tape : Tape
  cursor : ℕ
  stack : List α
  trace : List Mask

def init {α : Type} (t : Tape) : Store α := ⟨t, 0, [], []⟩

def read (t : Tape) (s : Slice) : Mask := (List.range s.2).map (fun i => t (s.1 + i))

inductive Op where
  | forward (width : ℕ)
  | advance (width : ℕ)
  | backward

/-- A replay reads its own interval and restores the live stream position.
Empty-stack backward is a no-op on both sides. -/
def step {α : Type} (save : Tape → Slice → α) (load : Tape → α → Mask)
    (op : Op) (s : Store α) : Store α :=
  match op with
  | .forward n =>
    let slice := (s.cursor, n)
    ⟨s.tape, s.cursor + n, save s.tape slice :: s.stack, read s.tape slice :: s.trace⟩
  | .advance n => {s with cursor := s.cursor + n}
  | .backward =>
    match s.stack with
    | [] => s
    | a :: tail => {s with stack := tail, trace := load s.tape a :: s.trace}

def cached := step read (fun _ m => m)
def replay := step (fun _ s => s) read

/-- The implementation represents the entire stack of live mask values. -/
def view (s : Store Slice) : Store Mask :=
  ⟨s.tape, s.cursor, s.stack.map (read s.tape), s.trace⟩

def Inv (a : Store Mask) (b : Store Slice) := a = view b

theorem view_step (op : Op) (s : Store Slice) :
    cached op (view s) = view (replay op s) := by
  rcases s with ⟨t,i,stack,tr⟩
  cases op <;> cases stack <;> rfl

noncomputable section

def program {α : Type} (exec : Op → Store α → Store α) : List Op → Cmd (Store α)
  | [] => .skip
  | op :: ops => .seq (.assign (exec op)) (program exec ops)

/-- Any nesting of checkpoints and intervening RNG advances preserves the
trace, cursor and all outstanding checkpoints, for every initial tape. -/
theorem replay_derivation (ops : List Op) :
    Derives (couple Inv) (program cached ops) (program replay ops) (couple Inv) := by
  induction ops with
  | nil => exact .skip _
  | cons op ops ih =>
    rw [program, program]
    rol_seq (couple Inv)
    · rol_step
      rintro _ s rfl
      exact view_step op s
    · exact ih

/-- Couple the initial random tapes once. No independence assumptions on
the tape or alignment of repeated random draws are needed thereafter. -/
theorem seeded_derivation (law : Weight Tape) (ops : List Op) :
    Derives (couple fun _ _ => True)
      (.seq (Cmd.draw (fun _ => law) (fun _ t => init t)) (program cached ops))
      (.seq (Cmd.draw (fun _ => law) (fun _ t => init t)) (program replay ops))
      (couple Inv) := by
  rol_seq (couple Inv)
  · rol_rnd fun _ _ _ => Equiv.refl Tape
    · intros; rfl
    · intros; rfl
  · exact replay_derivation ops

/-- A client can read the entire observation and the next stream position
from either run. The comparison is independent of the internal stack type. -/
theorem trace_equal (law : Weight Tape) (ops : List Op) (a : Store Mask) (b : Store Slice) :
    pushforward (fun s => (s.cursor, s.trace))
      (sem (.seq (Cmd.draw (fun _ => law) (fun _ t => init t)) (program cached ops)) a) =
    pushforward (fun s => (s.cursor, s.trace))
      (sem (.seq (Cmd.draw (fun _ => law) (fun _ t => init t)) (program replay ops)) b) := by
  have runs := (seeded_derivation law ops).sound_at (a := a) (b := b) (Coupled.pure trivial)
  apply coupled_eq_iff.mp
  apply runs.pushforward
  rintro _ _ rfl
  rfl

/-! ## A single wrong cursor

For a scalar activation x = 1, dropout with keep probability 1/2 gives
y = 2 m x. With loss y²/2, the computed input gradient is 4 m_forward m_backward.
-/

/-- A faulty backward pass consumes fresh bits from the current cursor. -/
def redraw (s : Store Slice) : Store Slice :=
  match s.stack with
  | [] => s
  | a :: tail =>
    ⟨s.tape, s.cursor + a.2, tail, read s.tape (s.cursor, a.2) :: s.trace⟩

abbrev Pair := Bool × Bool

def bits : Weight Pair := fun _ => 1/4

def observe (fault : Bool) (ab : Pair) : Pair :=
  let s := replay (.forward 1) (init fun i => if i = 0 then ab.1 else ab.2)
  let t := if fault then redraw s else replay .backward s
  match t.trace with
  | [b] :: [a] :: _ => (a,b)
  | _ => (false,false)

def law (fault : Bool) := pushforward (observe fault) bits

def gradient (ab : Pair) : ℝ≥0∞ := if ab.1 && ab.2 then 4 else 0

theorem law_probability (fault : Bool) : Weight.IsProbability (law fault) := by
  rw [Weight.IsProbability, law, mass_pushforward]
  simp only [Weight.mass_eq_tsum, ENNReal.tsum_prod', tsum_bool, bits]
  rol_num

theorem observation (fault a b : Bool) :
    observe fault (a,b) = (a, if fault then b else a) := by
  cases fault <;> rfl

private theorem row (fault a b : Bool) :
    law fault (a,b) = if fault then 1/4 else if a = b then 1/2 else 0 := by
  cases fault <;> cases a <;> cases b <;>
    simp only [law, pushforward, Weight.bind_apply, ENNReal.tsum_prod', tsum_bool,
      observation, bits] <;> norm_num [Weight.pure] <;> rol_num

/-- Neither marginal can detect this fault. -/
theorem marginals :
    margL (law false) = margL (law true) ∧ margR (law false) = margR (law true) := by
  constructor
  · funext a
    change (∑' b, law false (a,b)) = ∑' b, law true (a,b)
    cases a <;> simp only [tsum_bool, row, Bool.false_eq_true, Bool.true_eq_false,
      if_false, if_true, zero_add, add_zero] <;> rol_num
  · funext b
    change (∑' a, law false (a,b)) = ∑' a, law true (a,b)
    cases b <;> simp only [tsum_bool, row, Bool.false_eq_true, Bool.true_eq_false,
      if_false, if_true, zero_add, add_zero] <;> rol_num

def mismatch (ab : Pair) := ab.1 ≠ ab.2

theorem mismatch_prob :
    Weight.eventProb (law false) mismatch = 0 ∧ Weight.eventProb (law true) mismatch = 1/2 := by
  constructor <;> simp only [Weight.eventProb, Weight.expectation,
    ENNReal.tsum_prod', tsum_bool, row] <;> norm_num [mismatch]
  rol_num

/-- The common input tape gives the upper bound. The observed mismatch
event proves that no coupling of the joint traces can spend less. -/
theorem optimal_error (δ : ℝ≥0∞) :
    approxCouple δ Eq (law false) (law true) ↔ 1/2 ≤ δ := by
  constructor
  · intro h
    have gap := h.eventGap_le (A := mismatch) (B := mismatch) (fun _ _ e => by rw [e])
    simpa [eventGap, mismatch_prob.1, mismatch_prob.2] using gap
  · intro bound
    have error := mismatch_prob.2
    have redraw_id : observe true = id := funext fun ⟨a,b⟩ => observation true a b
    have redraw_law : law true = bits := by rw [law, redraw_id]; exact Weight.bind_pure _
    rw [redraw_law] at error
    apply (approxCouple_same_draw (R := Eq) bits (observe false) (observe true)
      mismatch ?_).mono (error.le.trans bound) (fun _ _ h => h)
    rintro ⟨a,b⟩ _ ok
    have e : a = b := not_not.mp ok
    simp [observation, e]

/-- An observable training consequence. The expected gradient is halved. -/
theorem gradient_bias :
    Weight.expectation (law false) gradient = 2 ∧ Weight.expectation (law true) gradient = 1 := by
  constructor <;>
    simp only [Weight.expectation, ENNReal.tsum_prod', tsum_bool, row] <;>
    norm_num [gradient] <;> rol_num

end
end RelOL.Prob.DropoutReplay
