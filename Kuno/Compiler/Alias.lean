import Kuno.Lang.Alias
import Kuno.Compiler.Weighted
import Kuno.Schedule.Law
import Kuno.Speculative

/-! A checked alias table supports per-tape machine replay. With independent
refill the returned index has precisely the requested normalized law. -/
namespace Kuno.Alias
open Lang Lang.Programs Lang.Programs.Weighted Logic RelOL RelOL.Prob Compiler Schedule
open scoped ENNReal

noncomputable def target (ws : List ℕ) : Weight ℕ :=
  fun i => (↑(ws[i]?.getD 0) : ℝ≥0∞) / ws.sum

theorem fresh (ws : List ℕ) (ok : admissible ws) :
    pushforward Result.control (freshLaw kernel.body (store ws)) =
      pushforward (fun i => tag (some i)) (target ws) := by
  have h : target ws = pushforward (fun r : Fin (ws.sum * ws.length) =>
      pick (build ws) r) (flat _) := (funext (law ws (Nat.pos_of_mul_pos_left ok.1))).symm
  rw [h, pushforward_pushforward]
  exact fresh_lookup ok.1 ok.2.1 (execute ok)

/-- The same prepared table and compiled schedule realize the finite scan
and the fresh index law. The fresh client hides the cursor. -/
theorem compiled {ws : List ℕ} (a : Artifact kernel) (ok : admissible ws) :
    (∀ xs : Tape 64, ∃ t, Exec kernel.body { store := store ws, tape := xs } t ∧
      t.result = answer (encode (build ws)) (ws.sum * ws.length) (pick (build ws)) xs ∧
      ∀ (name : String) [Kraken.WellFormedLayout (a.scratchCode name)]
        (e : Env weightedSig), Input e kernel { store := store ws, tape := xs } →
        CallSpec (a.scratchCode name) (some name) e.ra (fun m => m = e.entry)
          (fun _ m => Final e t m true ∧ decode e m = some t.result)
          (by simp [Artifact.scratchCode, compileWith, Kraken.Program.labels, mark])) ∧
    pushforward Result.control (freshLaw kernel.body (store ws)) =
      pushforward (fun i => tag (some i)) (target ws) := by
  refine ⟨fun xs => ?_, fresh ws ok⟩
  obtain ⟨t,run,eq⟩ := execute ok xs
  exact ⟨t, run, eq, fun name _ _ init =>
    a.scratch_correct name (by unfold TagsFit; decide) init run⟩

open Speculative

/-- Prefix mass for the first k labels. Zero-weight rows give equal boundaries. -/
def prefixMass (ws : List ℕ) := excess (fun i => ws[i]?.getD 0) (fun _ => 0)

private theorem sum_eq (ws : List ℕ) : prefixMass ws ws.length = ws.sum := by
  simp only [prefixMass, Speculative.excess, Nat.sub_zero]
  rw [← Fin.sum_univ_eq_sum_range, ← List.sum_ofFn]
  simp [List.ofFn_getElem]

/-- Search, compact inverse and alias tables all have the same fresh index
law when the caller supplies the corresponding CDF and a checked factor.
Only the prefix array omits its final boundary. -/
theorem alternatives {ws : List ℕ} (ok : admissible ws) {a : Table} {m d : ℕ}
    (h : Blocks a m d) (prod : ws.sum = m * d) (size : a.size + 1 = ws.length)
    (prefixes : ∀ i (hi : i < a.size), a[i].toNat = prefixMass ws (i + 1)) :
    let result := pushforward Result.control (freshLaw kernel.body (store ws))
    pushforward Result.control (freshLaw weighted.body (input a (m * d))) = result ∧
    pushforward Result.control (freshLaw Tuned.inverse.body (input (compact a m d) m)) =
      result := by
  let q := fun i : ℕ => ws[i]?.getD 0
  let f := select q (fun _ => 0) ws.length
  have sum : excess q (fun _ => 0) ws.length = m * d := (sum_eq ws).trans prod
  have valid : Valid false a (m * d) f := by
    refine ⟨h.source.pos, h.fits, h.size, fun j hj => ?_⟩
    obtain ⟨lt, lo, hi⟩ := select_interval (hj.trans_eq sum.symm)
    change Cut a j (f j)
    refine ⟨h.size, ?_, ?_⟩
    · change f j < ws.length at lt
      omega
    intro k hk
    refine ⟨a[k], Array.getElem?_eq_getElem hk, ?_⟩
    rw [prefixes k hk]
    constructor
    · intro before
      exact le_of_not_gt fun after =>
        before.not_ge ((excess_mono q (fun _ => 0) after).trans lo)
    · intro le
      exact hi.trans_le (excess_mono q (fun _ => 0) (Nat.succ_le_succ le))
  have eq : pushforward (fun j : Fin (m * d) => f j) (flat _) = target ws := by
    funext i
    rw [point, Fintype.card_fin, target, prod]
    congr 2
    rw [Fin.sum_univ_eq_sum_range (fun j => if f j = i then 1 else 0)]
    by_cases inside : i < ws.length
    · have counts := select_count (p := q) (q := fun _ => 0) inside
      rw [sum, Nat.sub_zero] at counts
      exact counts
    · have miss (j) (hj : j ∈ Finset.range (m * d)) : f j ≠ i := by
        have lt : f j < ws.length :=
          (select_interval ((Finset.mem_range.mp hj).trans_eq sum.symm)).1
        omega
      rw [Finset.sum_eq_zero (fun j hj => ite_eq_right (miss j hj))]
      simp [List.getElem?_eq_none (le_of_not_gt inside)]
  have base := congrArg (pushforward (fun i => tag (some i))) eq
  rw [pushforward_pushforward] at base
  have left := (Weighted.fresh valid).trans (base.trans (fresh ws ok).symm)
  exact ⟨left, h.fresh.1.symm.trans left⟩

/-- Strict upper bound search omits the last boundary. -/
def cumulative (ws : List ℕ) : Table :=
  Array.ofFn fun i : Fin (ws.length - 1) => BitVec.ofNat 64 (prefixMass ws (i.val + 1))

theorem cumulative_law {ws : List ℕ} (ok : admissible ws) :
    pushforward Result.control (freshLaw weighted.body (input (cumulative ws) ws.sum)) =
      pushforward (fun i => tag (some i)) (target ws) := by
  have n := Nat.pos_of_mul_pos_left ok.1
  have fit := (Nat.le_mul_of_pos_right ws.sum n).trans_lt ok.2.1
  have size : (cumulative ws).size + 1 = ws.length := by
    simp [cumulative, Nat.sub_add_cancel n]
  have small := ok.2.2
  have le (i) (hi : i < (cumulative ws).size) : prefixMass ws (i + 1) ≤ ws.sum :=
    (excess_mono _ _ (by omega : i + 1 ≤ ws.length)).trans_eq (sum_eq ws)
  have row (i) (hi : i < (cumulative ws).size) :
      (cumulative ws)[i].toNat = prefixMass ws (i + 1) := by
    simp only [cumulative, Array.getElem_ofFn, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ((le i hi).trans_lt fit)]
  have blocks : Blocks (cumulative ws) ws.sum 1 := by
    refine ⟨Nat.pos_of_mul_pos_right ok.1, by decide, by simpa, by omega, ?_, ?_⟩
    · intro i j hi hj h
      rw [row i hi, row j hj]
      exact excess_mono _ _ (Nat.succ_le_succ h)
    · intro i hi
      rw [row i hi, Nat.mul_one]
      exact ⟨one_dvd _, le i hi⟩
  simpa only [Nat.mul_one, fresh ws ok] using
    (alternatives ok blocks (Nat.mul_one _).symm size row).1

/-- Adjust the boundary between two adjacent rows of unchanged combined mass. -/
def patch (a : Table) (i x : ℕ) : Table :=
  let before := if i = 0 then 0 else a[i - 1]?.getD 0
  a.setIfInBounds i (before + .ofNat 64 x)

private theorem next (ws : List ℕ) (j : ℕ) :
    prefixMass ws (j + 1) = prefixMass ws j + ws[j]?.getD 0 := by
  simp only [prefixMass, excess_succ, Nat.sub_zero]

/-- A local redistribution, including swapping the two weights, gives exactly
the rebuilt CDF and leaves the bounded draw arguments unchanged. -/
theorem patch_eq {xs ys : List ℕ} {i : ℕ}
    (size : xs.length = ys.length) (inside : i + 1 < xs.length)
    (same : ∀ j, j ≠ i → j ≠ i + 1 → xs[j]?.getD 0 = ys[j]?.getD 0)
    (pair : xs[i]?.getD 0 + xs[i + 1]?.getD 0 = ys[i]?.getD 0 + ys[i + 1]?.getD 0) :
    patch (cumulative xs) i (ys[i]?.getD 0) = cumulative ys ∧ xs.sum = ys.sum := by
  have stable (j : ℕ) (h : j ≠ i + 1) : prefixMass xs j = prefixMass ys j := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      cases j with
      | zero => simp [prefixMass, Speculative.excess]
      | succ j =>
        by_cases hit : j = i + 1
        · subst j
          rw [next, next xs, next ys, next ys, ih i (by omega) (by omega),
            Nat.add_assoc, Nat.add_assoc, pair]
        · rw [next, next, ih j (by omega) hit, same j (by omega) hit]
  have prior : (if i = 0 then 0 else (cumulative xs)[i - 1]?.getD 0) =
      BitVec.ofNat 64 (prefixMass ys i) := by
    cases i with
    | zero => simp [prefixMass, Speculative.excess]
    | succ k =>
      simp [cumulative, show k < xs.length - 1 by omega, stable (k + 1) (by omega)]
  constructor
  · apply Array.ext (by simp [patch, cumulative, size])
    intro j h _
    have hj : j < (cumulative xs).size := by simpa [patch] using h
    simp only [patch, prior]
    rw [Array.getElem_setIfInBounds hj]
    split
    · subst j
      simp only [cumulative, Array.getElem_ofFn, next ys, BitVec.ofNat_add]
    · rename_i ne
      simp only [cumulative, Array.getElem_ofFn, stable (j + 1) (by omega)]
  · rw [← sum_eq, ← sum_eq ys, ← size]
    exact stable _ (by omega)

end Kuno.Alias
