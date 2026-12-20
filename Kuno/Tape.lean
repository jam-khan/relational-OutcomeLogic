import Std

/-!
# A bounded integer sampler on a finite tape

The base M is the number of possible words. The cursor counts words already
consumed. A failed trial still advances it. The machine uses the largest word
to encode exhaustion, so the assembly contract requires the bound to fit.
-/

namespace Kuno

/-- Multiply-high rejection. The threshold is computed in the caller. -/
def trial (M n u : Nat) : Option Nat :=
  if u * n % M < M % n then none else some (u * n / M)

/-- A sample, if available, and the final absolute cursor. -/
abbrev Answer := Option Nat × Nat

/-- Scan the unread suffix starting at cursor `i`. -/
def scan {M : Nat} (n : Nat) : Nat → List (Fin M) → Answer
  | i, [] => (none, i)
  | i, u :: us =>
    match trial M n u.val with
    | none => scan n (i + 1) us
    | some k => (some k, i + 1)

/-- A later chunk is touched only on exhaustion. -/
def resume {M : Nat} (n : Nat) (r : Answer) (ys : List (Fin M)) : Answer :=
  match r.1 with
  | none => scan n r.2 ys
  | some _ => r

theorem scan_append {M : Nat} (n i : Nat) (xs ys : List (Fin M)) :
    scan n i (xs ++ ys) = resume n (scan n i xs) ys := by
  induction xs generalizing i with
  | nil => rfl
  | cons u us ih =>
    cases h : trial M n u.val <;> simp only [List.cons_append, scan, h]
    · exact ih _
    · rfl

theorem high_lt {M n x : Nat} (hx : x < M) (hn : 0 < n) :
    x * n / M < n := by
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < M)).2
  rw [Nat.mul_comm n]
  exact Nat.mul_lt_mul_of_pos_right hx hn

/-- Combined range, cursor and exhaustion invariant for every tape. -/
theorem scan_spec {M n : Nat} (hn : 0 < n) (i : Nat) (xs : List (Fin M)) :
    let r := scan n i xs
    r.2 ≤ i + xs.length ∧
      match r.1 with
      | none => r.2 = i + xs.length
      | some x => i < r.2 ∧ x < n := by
  induction xs generalizing i with
  | nil => exact ⟨Nat.le_refl _, rfl⟩
  | cons u us ih =>
    by_cases h : u.val * n % M < M % n
    · simp only [scan, trial, ite_eq_left h, List.length_cons]
      have step := ih (i+1)
      simp only [Nat.add_assoc, Nat.add_comm 1] at step
      cases eq : (scan n (i+1) us).1 <;> simp only [eq] at step ⊢
      · exact step
      · exact ⟨step.1, Nat.lt_trans (Nat.lt_succ_self _) step.2.1, step.2.2⟩
    · simp only [scan, trial, ite_eq_right h, List.length_cons]
      exact ⟨by omega, Nat.lt_succ_self _, high_lt u.isLt hn⟩

/-- Two word-width products, retaining the low half for the second multiplication. -/
def batchTrial (M a b x : Nat) : Option (Nat × Nat) :=
  let y := x * a % M * b
  if y % M < M % (a * b) then none else some (x * a / M, y / M)

/-- The low word controls rejection. The two high words give the quotient
and remainder of the accepted rank, even before testing for rejection. -/
theorem batch_products {M b : Nat} (hM : 0 < M) (hb : 0 < b) (a x : Nat) :
    let n := a * b
    let y := x * a % M * b
    y % M = x * n % M ∧ x * a / M = x * n / M / b ∧ y / M = x * n / M % b := by
  intro n y
  have eq : x * n = M * (x * a / M * b) + y := by
    unfold n y
    rw [← Nat.mul_assoc M, ← Nat.add_mul, Nat.div_add_mod, Nat.mul_assoc]
  have hi : y / M < b := high_lt (Nat.mod_lt _ hM) hb
  rw [eq, Nat.mul_add_mod, Nat.mul_add_div hM, Nat.mul_comm _ b, Nat.mul_add_div hb,
    Nat.mul_add_mod, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, Nat.add_zero]
  exact ⟨rfl, rfl, rfl⟩

/-- The fused instruction sequence has exactly the same rejection decision and
pair as a single trial with the product bound, on the very same word. -/
theorem batch_trial {M b : Nat} (hM : 0 < M) (hb : 0 < b) (a x : Nat) :
    batchTrial M a b x = (trial M (a * b) x).map (fun r => (r / b, r % b)) := by
  obtain ⟨low, left, right⟩ := batch_products hM hb a x
  unfold batchTrial trial
  dsimp only
  rw [low, left, right]
  split <;> rfl

/-- A single step of radix recycling. Rejection retains the rejected offset. -/
def recycle (m n u : Nat) : Option Nat × Nat :=
  if u < m - m % n then (some (u % n), u / n)
  else (none, u - (m - m % n))

/-- The conditional size of the remaining reservoir is branch dependent. -/
def residualSize (m n : Nat) : Option Nat → Nat
  | some _ => m / n
  | none => m % n

end Kuno
