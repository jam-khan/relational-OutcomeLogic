import Kuno.Lang.Weighted
import Kuno.Logic.WordCost
import Kuno.Compiler.Law

/-!
# Weighted table replacements under two observation contracts

A finite call exposes the index, refill request and exact cursor. A fresh
call here exposes only the index. The tables are private implementation data.
-/

namespace Kuno.Lang.Programs.Weighted
open Logic Compiler RelOL RelOL.Prob
open scoped ENNReal

variable {fast : Bool} {a b : Table} {n m d : ℕ} {f g : ℕ → ℕ}

def observe (r : Result 64) := (r.control, r.cursor)

def answer (a : Table) (n : ℕ) (f : ℕ → ℕ) (xs : Tape 64) :=
  reply a (scanned n f 0 xs)

/-- Behavior of each backend on every tape, independently of the size of
the source table or the number of retries. -/
theorem implementation (ok : Valid fast a n f) (xs : Tape 64) :
    Implements (entry fast) { store := input a n, tape := xs } (answer a n f xs) := by
  obtain ⟨t, run, eq⟩ := execute ok xs
  rw [answer, ← eq]
  exact implements_of_exec (entry fast) (by unfold TagsFit; decide) run

/-- Apply any ticket rewrite that keeps the rejection mass. Ordered inverse
tables, compressed runs and permutations are all special cases. -/
theorem compiled_of_law (src : Valid false a n f) (dst : Valid true b m g)
    (law : pushforward (fun i : Fin n => f i) (flat _) =
      pushforward (fun j : Fin m => g j) (flat _))
    (sync : 2 ^ 64 % n = 2 ^ 64 % m) :
    (∀ xs, Implements weighted { store := input a n, tape := xs } (answer a n f xs) ∧
      Implements Tuned.inverse { store := input b m, tape := xs } (answer b m g xs)) ∧
    ∀ k, pushforward (observe ∘ answer a n f) (iid (uniform (2 ^ 64)) k) =
      pushforward (observe ∘ answer b m g) (iid (uniform (2 ^ 64)) k) := by
  refine ⟨fun xs => ⟨implementation src xs, implementation dst xs⟩, fun k => ?_⟩
  have eq := congrArg (pushforward (fun r : Answer => (tag r.1, r.2)))
    (bounded_of_law law src.pos dst.pos src.fit.le dst.fit.le sync 0 k)
  rw [pushforward_pushforward, pushforward_pushforward] at eq
  exact eq

/-- Specialization to a pRelOL certificate for the accepted tickets. -/
theorem compiled (src : Valid false a n f) (dst : Valid true b m g)
    (tickets : Draws (fun i : Fin n => f i) (fun j : Fin m => g j))
    (sync : 2 ^ 64 % n = 2 ^ 64 % m) :
    (∀ xs, Implements weighted { store := input a n, tape := xs } (answer a n f xs) ∧
      Implements Tuned.inverse { store := input b m, tape := xs } (answer b m g xs)) ∧
    ∀ k, pushforward (observe ∘ answer a n f) (iid (uniform (2 ^ 64)) k) =
      pushforward (observe ∘ answer b m g) (iid (uniform (2 ^ 64)) k) :=
  compiled_of_law src dst tickets.sound sync

private theorem need_one (hn : 0 < n) (a : Table) (f : ℕ → ℕ) :
    pushforward (fun r => r.1.needs)
      (pushforward (observe ∘ answer a n f) (iid (uniform (2 ^ 64)) 1)) true =
      (↑(2 ^ 64 % n : ℕ) : ℝ≥0∞) / ↑(2 ^ 64 : ℕ) := by
  have pos : 0 < 2 ^ 64 := by decide
  have rate := tape_exhaustion pos hn 0 1
  rw [pow_one, retry_rate pos] at rate
  rw [← rate, pushforward_pushforward, tapeLaw, pushforward_apply, pushforward_apply]
  apply congrArg Weight.mass
  funext xs
  have miss (r : Option ℕ) : (tag (r.map f)).needs = true ↔ r = none := by
    cases r <;> simp [tag, Control.needs]
  simp only [Weight.restrict, Function.comp_apply, observe, answer, reply, scanned, miss]
  split_ifs <;> rfl

/-- Exposing exhaustion makes threshold equality necessary. A client
with just one word distinguishes every change in rejection mass. -/
theorem finite_iff (src : Valid false a n f) (dst : Valid true b m g)
    (tickets : Draws (fun i : Fin n => f i) (fun j : Fin m => g j)) :
    (∀ k, pushforward (observe ∘ answer a n f) (iid (uniform (2 ^ 64)) k) =
      pushforward (observe ∘ answer b m g) (iid (uniform (2 ^ 64)) k)) ↔
      2 ^ 64 % n = 2 ^ 64 % m := by
  refine ⟨?_, fun sync => (compiled src dst tickets sync).2⟩
  intro laws
  have eq := need_one src.pos a f
  rw [laws 1, need_one dst.pos] at eq
  have e := congrArg (fun x : ℝ≥0∞ => x * ↑(2 ^ 64 : ℕ)) eq
  simp only [ENNReal.div_mul_cancel (by norm_num : (↑(2 ^ 64 : ℕ) : ℝ≥0∞) ≠ 0) (by simp)] at e
  exact_mod_cast e.symm

/-- Lift a finite scan specification through independent refill. -/
theorem fresh_lookup {code : Stmt 64 weightedSig} (pos : 0 < n) (fit : n < 2 ^ 64)
    (run : ∀ xs, ∃ t, Exec code { store := input a n, tape := xs } t ∧
      t.result = reply a (scanned n f 0 xs)) :
    pushforward Result.control (freshLaw code (input a n)) =
      pushforward (fun i : Fin n => tag (some (f i))) (flat (Fin n)) := by
  rw [fresh_observed _ rfl Result.control Control.needs (fun _ => rfl) 0,
    ← bounded_limit pos fit.le (fun i => tag (some (f i))) 0]
  apply iSup_congr
  intro k
  rw [max_eq_right (Nat.zero_le k), finiteLaw_of_exec _ _ k _ run,
    pushforward_pushforward, bind_pushforward, tapeLaw, bind_pushforward]
  apply congrArg (Weight.bind _)
  funext xs
  simp only [scanned, reply]
  have filter (r : Option ℕ) :
      (if (tag (r.map f)).needs then 0 else Weight.pure (tag (r.map f))) =
        onHit (fun i => tag (some (f i))) r := by cases r <;> rfl
  exact filter _

/-- The actual Kuno entry with unlimited independent draws returns a
uniform ticket interpreted by its table. -/
theorem fresh (ok : Valid fast a n f) :
    pushforward Result.control (freshLaw (entry fast).body (input a n)) =
      pushforward (fun i : Fin n => tag (some (f i))) (flat (Fin n)) :=
  fresh_lookup ok.pos ok.fit (execute ok)

/-- No equality of rejection rates is needed when both the cursor and the
private table are hidden and independent refill is available. -/
theorem fresh_equivalent_of_law (src : Valid false a n f) (dst : Valid true b m g)
    (law : pushforward (fun i : Fin n => f i) (flat _) =
      pushforward (fun j : Fin m => g j) (flat _)) :
    pushforward Result.control (freshLaw weighted.body (input a n)) =
      pushforward Result.control (freshLaw Tuned.inverse.body (input b m)) := by
  have eq := congrArg (pushforward (fun i => tag (some i))) law
  rw [pushforward_pushforward, pushforward_pushforward] at eq
  exact (fresh src).trans (eq.trans (fresh dst).symm)

/-- Specialization to a pRelOL certificate for the accepted tickets. -/
theorem fresh_equivalent (src : Valid false a n f) (dst : Valid true b m g)
    (tickets : Draws (fun i : Fin n => f i) (fun j : Fin m => g j)) :
    pushforward Result.control (freshLaw weighted.body (input a n)) =
      pushforward Result.control (freshLaw Tuned.inverse.body (input b m)) :=
  fresh_equivalent_of_law src dst tickets.sound

/-- The expected number of words is exact for the source program. Normalization
is a separate conclusion so no divergence can masquerade as an improvement. -/
theorem fresh_cost (ok : Valid fast a n f) :
    Weight.IsProbability (freshLaw (entry fast).body (input a n)) ∧
    exitWords (freshLaw (entry fast).body (input a n)) =
      ((2 ^ 64 : ℕ) : ℝ≥0∞) / ↑(2 ^ 64 - 2 ^ 64 % n : ℕ) := by
  constructor
  · have : Nonempty (Fin n) := ⟨⟨0, ok.pos⟩⟩
    rw [Weight.IsProbability, ← mass_pushforward Result.control, fresh ok, mass_pushforward]
    exact flat_prob
  rw [exitWords, fresh_eq_iSup _ _ rfl, Weight.expectation_iSup _ (completed_mono _ _),
    ← cursor_limit ok.pos ok.fit.le]
  apply iSup_congr
  intro k
  have restrict (μ : Weight (Result 64)) :
      Weight.expectation (Weight.restrict μ fun r => r.control.needs = false)
        (fun r => (r.cursor : ℝ≥0∞)) =
      Weight.expectation μ (fun r => if r.control.needs then 0 else (r.cursor : ℝ≥0∞)) := by
    unfold Weight.expectation
    apply tsum_congr
    intro r
    cases h : r.control.needs <;> simp [Weight.restrict, h]
  rw [restrict, finiteLaw_of_exec _ _ k _ (execute ok), Weight.expectation_pushforward]
  apply congrArg (Weight.expectation _)
  funext xs
  have charges (r : Answer) :
      (if (tag (r.1.map f)).needs then (0 : ℝ≥0∞) else ↑r.2) = completedCursor r := by
    rcases r with ⟨_|i,j⟩ <;> rfl
  exact charges _

/-- A common multiplicity can be factored out for unlimited refill.
The cursor decreases strictly when the discarded interval shrinks. -/
theorem divide (src : Valid false a (m * d) f) (dst : Valid true b m g)
    (hd : 0 < d) (same : ∀ i < m * d, f i = g (i / d)) :
    pushforward Result.control (freshLaw weighted.body (input a (m * d))) =
      pushforward Result.control (freshLaw Tuned.inverse.body (input b m)) ∧
    exitWords (freshLaw Tuned.inverse.body (input b m)) ≤
      exitWords (freshLaw weighted.body (input a (m * d))) ∧
    (2 ^ 64 % m < 2 ^ 64 % (m * d) →
      exitWords (freshLaw Tuned.inverse.body (input b m)) <
        exitWords (freshLaw weighted.body (input a (m * d)))) := by
  refine ⟨fresh_equivalent src dst (Draws.divide hd same), ?_⟩
  change exitWords (freshLaw (entry true).body _) ≤ exitWords (freshLaw (entry false).body _) ∧
    (_ → exitWords (freshLaw (entry true).body _) < exitWords (freshLaw (entry false).body _))
  rw [(fresh_cost src).2, (fresh_cost dst).2]
  constructor
  · apply ENNReal.div_le_div_left
    apply Nat.cast_le.mpr
    have le : 2 ^ 64 % m ≤ 2 ^ 64 % (m * d) := by
      have e := Nat.mod_mod_of_dvd (2 ^ 64) (dvd_mul_right m d)
      exact e ▸ Nat.mod_le _ _
    omega
  · intro lt
    apply ENNReal.div_lt_div_left (by simp) (by simp)
    apply Nat.cast_lt.mpr
    have := (Nat.mod_lt (2 ^ 64) src.pos).trans src.fit
    omega

/-- A source CDF and a common factor suffice to certify a compact
replacement for fresh calls. Strict cost reduction needs a smaller threshold. -/
theorem Blocks.fresh (h : Blocks a m d) :
    pushforward Result.control (freshLaw weighted.body (input a (m * d))) =
      pushforward Result.control (freshLaw Tuned.inverse.body (input (compact a m d) m)) ∧
    exitWords (freshLaw Tuned.inverse.body (input (compact a m d) m)) ≤
      exitWords (freshLaw weighted.body (input a (m * d))) ∧
    (2 ^ 64 % m < 2 ^ 64 % (m * d) →
      exitWords (freshLaw Tuned.inverse.body (input (compact a m d) m)) <
        exitWords (freshLaw weighted.body (input a (m * d)))) :=
  divide h.source h.target h.factor (fun _ _ => rfl)

/-- With matching thresholds this same construction works for any finite
capacity and preserves both the status and the number of words consumed. -/
theorem Blocks.compiled (h : Blocks a m d) (sync : 2 ^ 64 % (m * d) = 2 ^ 64 % m) :
    let b := compact a m d
    let src := answer a (m * d) (fun i => label a d (i / d))
    let dst := answer b m (label a d)
    (∀ xs, Implements weighted { store := input a (m * d), tape := xs } (src xs) ∧
      Implements Tuned.inverse { store := input b m, tape := xs } (dst xs)) ∧
    ∀ k, pushforward (observe ∘ src) (iid (uniform (2 ^ 64)) k) =
      pushforward (observe ∘ dst) (iid (uniform (2 ^ 64)) k) :=
  Weighted.compiled h.source h.target h.tickets sync

end Kuno.Lang.Programs.Weighted
