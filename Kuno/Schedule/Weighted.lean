import Kuno.Compiler.Weighted
import Kuno.Schedule.Law

/-! Check a proposed table compression before constructing an inverse array.
The caller picks the factor and the number of array entries it can afford. -/

namespace Kuno.Schedule.Weighted
open Lang Lang.Programs Lang.Programs.Weighted Compiler Logic

/-- Finite calls expose both the cursor and requests. A fresh call exposes
the final index and uses independent refill. Neither mode promises replay. -/
inductive Mode where
  | buffered | freshIndex
  deriving DecidableEq

structure Selection (a : Table) (total : ℕ) (mode : Mode) where
  count : ℕ
  factor : ℕ
  product : count * factor = total
  blocks : Blocks a count factor
  sync : mode = .buffered → 2 ^ 64 % total = 2 ^ 64 % count
  artifact : Artifact Tuned.inverse

private def Ordered (a : Table) :=
  ∀ i : Fin (a.size - 1), a[i.val].toNat ≤ a[i.val + 1].toNat

private theorem sorted {a : Table} (ok : Ordered a) (i j : ℕ)
    (hi : i < a.size) (hj : j < a.size) (le : i ≤ j) : a[i].toNat ≤ a[j].toNat := by
  induction j, le using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (ok ⟨j, by omega⟩)

/-- A convenient candidate. A smaller divisor may retain the retry rate
when the greatest common divisor changes it. -/
def common (a : Table) (total : ℕ) := a.foldl (fun g v => Nat.gcd g v.toNat) total

private def check (p : Prop) [Decidable p] (message : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error message

/-- Check the table in a linear pass. Build no inverse array on failure. -/
def select (a : Table) (total d limit : ℕ) (mode : Mode) (script : Script) :
    Except String (Selection a total mode) := do
  let m := total / d
  let ⟨valid⟩ ← check (0 < m ∧ 0 < d ∧ m * d = total ∧ total < 2 ^ 64 ∧ a.size < 2 ^ 64)
    "invalid total, factor or table size"
  if m > limit then throw "inverse table exceeds the entry limit"
  let ⟨sync⟩ ← check (mode = .buffered → 2 ^ 64 % total = 2 ^ 64 % m)
    "one-word buffers can distinguish these thresholds"
  let ⟨order⟩ ← check (∀ i : Fin (a.size - 1), a[i.val].toNat ≤ a[i.val + 1].toNat)
    "decreasing CDF"
  let ⟨rows⟩ ← check (∀ i : Fin a.size, d ∣ a[i.val].toNat ∧ a[i.val].toNat ≤ m * d)
    "prefix exceeds total or breaks the common factor"
  have blocks : Blocks a m d :=
    ⟨valid.1, valid.2.1, valid.2.2.1.trans_lt valid.2.2.2.1,
      valid.2.2.2.2, sorted order, fun i h => rows ⟨i,h⟩⟩
  return ⟨m, d, valid.2.2.1, blocks, sync, ← run Tuned.inverse script⟩

variable {a : Table} {n : ℕ} {mode : Mode}

/-- The prepared arguments and table for the selected implementation. -/
def Selection.store (p : Selection a n mode) := input (compact a p.count p.factor) p.count

/-- The selected schedule realizes the certified compact result on every tape. -/
theorem Selection.machine (p : Selection a n mode) (xs : Tape 64) :
    Implements p.artifact.entry { store := p.store, tape := xs }
      (answer (compact a p.count p.factor) p.count (label a p.factor) xs) := by
  obtain ⟨t, run, eq⟩ := execute p.blocks.target xs
  rw [answer, ← eq]
  exact implements_of_exec p.artifact.entry (by unfold TagsFit; decide)
    ((p.artifact.same _ _).mp run)

open RelOL RelOL.Prob

/-- Finite calls retain the status, output and cursor. -/
theorem Selection.buffered (p : Selection a n .buffered) (k : ℕ) :
    pushforward observe (finiteLaw weighted.body (input a n) k) =
      pushforward observe (finiteLaw p.artifact.entry.body p.store k) := by
  have sync : 2 ^ 64 % (p.count * p.factor) = 2 ^ 64 % p.count := by
    rw [p.product]
    exact p.sync rfl
  have eq := (p.blocks.compiled sync).2 k
  have left := finiteLaw_of_exec _ _ k _ (execute p.blocks.source)
  rw [p.product] at left
  rw [← p.artifact.same.finite]
  unfold Selection.store
  change pushforward observe (finiteLaw (entry false).body _ _) =
    pushforward observe (finiteLaw (entry true).body _ _)
  rw [left, finiteLaw_of_exec _ _ k _ (execute p.blocks.target),
    pushforward_pushforward, pushforward_pushforward]
  simpa only [Function.comp_def, answer, p.product] using eq

/-- Every selection is also safe for fresh draws with a private cursor.
A smaller threshold certifies a strict expected word reduction. -/
theorem Selection.fresh (p : Selection a n mode) :
    let src := freshLaw weighted.body (input a n)
    let dst := freshLaw p.artifact.entry.body p.store
    pushforward Result.control src = pushforward Result.control dst ∧
    exitWords dst ≤ exitWords src ∧
    (2 ^ 64 % p.count < 2 ^ 64 % n → exitWords dst < exitWords src) := by
  have kept : freshLaw Tuned.inverse.body p.store =
      freshLaw p.artifact.entry.body p.store := p.artifact.same.supply p.store .fresh
  dsimp only
  rw [← kept]
  simpa only [p.product, Selection.store] using p.blocks.fresh

end Kuno.Schedule.Weighted
