import Kuno.Lang.Tuned
import Kuno.Tape

/-!
# Forward Fisher–Yates on a finite tape

One transition consumes one word. Rejection leaves the position and array
unchanged. A paired success commits both swaps in order.
-/

namespace Kuno.Shuffle
open Lang Lang.Programs

abbrev Rows := Array (Word 64)
abbrev M := 2 ^ 64

def swap (a : Rows) (i j : Nat) : Rows :=
  (a.setIfInBounds i (a[j]?.getD 0)).setIfInBounds j (a[i]?.getD 0)

@[simp] theorem swap_size (a : Rows) (i j : Nat) : (swap a i j).size = a.size := by
  simp [swap]

def paired (i n : Nat) : Bool := decide (n < 2 ^ 32 ∧ (n-i) % 2 = 0)

def bound (pair : Bool) (i : Nat) := if pair then (i+1)*(i+2) else i+1

theorem bound_pos (p : Bool) (i : Nat) : 0 < bound p i := by
  cases p <;> simp [bound]

theorem pair_room {i n : Nat} (lt : i < n) (h : paired i n) : i + 2 ≤ n ∧ n < 2 ^ 32 := by
  simp only [paired, decide_eq_true_eq] at h
  omega

theorem fits {i n : Nat} (lt : i < n) (hn : n < M) {p : Bool}
    (allowed : p → paired i n) : bound p i < M := by
  cases p with
  | false => exact show i+1 < M from by omega
  | true =>
    obtain ⟨le, small⟩ := pair_room lt (allowed rfl)
    have h := Nat.mul_lt_mul_of_lt_of_lt (show i + 1 < 2 ^ 32 by omega) (Nat.lt_of_le_of_lt le small)
    exact h

structure Stage where
  i : Nat
  a : Rows
  deriving DecidableEq, Repr

def Stage.draw (s : Stage) (p : Bool) (r : Nat) : Stage :=
  if p then
    let b := s.i + 2
    ⟨b, swap (swap s.a s.i (r / b)) (s.i+1) (r % b)⟩
  else ⟨s.i + 1, swap s.a s.i r⟩

@[simp] theorem Stage.draw_size (s : Stage) (p : Bool) (r : Nat) :
    (s.draw p r).a.size = s.a.size := by cases p <;> simp [draw]

def Stage.step (s : Stage) (duo : Bool) (x : Fin M) : Stage :=
  let p := duo && paired s.i s.a.size
  match trial M (bound p s.i) x.val with
  | none => s
  | some r => s.draw p r

/-- Cursor is local to this chunk. Unused suffixes belong to the caller. -/
def feed (duo : Bool) (s : Stage) : Tape 64 → Stage × Nat
  | [] => (s,0)
  | x :: xs =>
    if s.i < s.a.size then
      let z := feed duo (s.step duo x) xs
      (z.1,z.2+1)
    else (s,0)

theorem stopped (duo : Bool) (s : Stage) (xs : Tape 64) (done : s.a.size ≤ s.i) :
    feed duo s xs = (s,0) := by cases xs <;> simp [feed, Nat.not_lt.mpr done]

theorem feed_append (duo : Bool) (s : Stage) (xs ys : Tape 64) :
    feed duo s (xs ++ ys) =
      let t := feed duo s xs
      let u := feed duo t.1 ys
      (u.1,t.2 + u.2) := by
  induction xs generalizing s with
  | nil => simp [feed]
  | cons x xs ih =>
    by_cases h : s.i < s.a.size
    · simp [feed, h, ih, Nat.add_right_comm]
    · simp [stopped duo s _ (Nat.le_of_not_gt h)]

theorem feed_size (duo : Bool) (s : Stage) (xs : Tape 64) :
    (feed duo s xs).1.a.size = s.a.size := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : s.i < s.a.size
    · simp only [feed, ite_eq_left h, ih]
      simp only [Stage.step]
      split <;> simp
    · rw [stopped _ _ _ (Nat.le_of_not_gt h)]

/-- A request for refill has consumed every available word, including
rejections. This justifies advancing the input buffer by the reported cursor. -/
theorem exhausted (duo : Bool) (s : Stage) (xs : Tape 64)
    (need : (feed duo s xs).1.i < (feed duo s xs).1.a.size) :
    (feed duo s xs).2 = xs.length := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : s.i < s.a.size
    · simp only [feed, ite_eq_left h] at need ⊢
      rw [ih _ need, List.length_cons]
    · simp [feed, h] at need

def reply (s : Stage) (c : Nat) : Result 64 :=
  ⟨if s.i < s.a.size then .need "Next" [.ofNat 64 s.i] else .done "Complete" [], #[s.a], c⟩

def outcome (duo : Bool) (s : Stage) (xs : Tape 64) : Result 64 :=
  let z := feed duo s xs
  reply z.1 z.2

abbrev answer := outcome true

def input (s : Stage) : Store 64 gccShuffleSig :=
  { slot := #v[.ofNat 64 s.i,0,0,0,0,0,0,0,0], mem := #v[s.a] }

/-- One accepted word suffices for both swaps of three positions.
The single-draw caller still has a visible checkpoint. -/
theorem short_tape :
    let s : Stage := ⟨1, #[0,1,2]⟩
    (feed false s [1]).1.i = 2 ∧ (feed true s [1]).1.i = 3 := by decide

/-- A caller uses only the checkpoint and memory from the preceding return.
It adds the two local cursors and never restarts a completed shuffle. -/
def continueWith (duo : Bool) (out : Result 64) (ys : Tape 64) : Result 64 :=
  match out.control with
  | .need "Next" [i] =>
    let z := outcome duo ⟨i.toNat, out.memory[0]?.getD #[]⟩ ys
    { z with cursor := out.cursor + z.cursor }
  | _ => out

theorem resume (duo : Bool) (s : Stage) (fit : s.a.size < M) (xs ys : Tape 64) :
    outcome duo s (xs ++ ys) = continueWith duo (outcome duo s xs) ys := by
  have size := feed_size duo s xs
  unfold outcome
  rw [feed_append]
  generalize feed duo s xs = z at *
  obtain ⟨u,c⟩ := z
  change u.a.size = s.a.size at size
  by_cases lt : u.i < u.a.size
  · have fits : u.i < M := by omega
    simp [continueWith, reply, lt, outcome, Nat.mod_eq_of_lt fits]
  · simp [continueWith, reply, lt, stopped duo u ys (Nat.le_of_not_gt lt)]

end Kuno.Shuffle
