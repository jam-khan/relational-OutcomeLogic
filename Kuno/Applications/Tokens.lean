import Kuno.Samplers.Weighted.Tables
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Next-token sampling

The client observes a token ID. Ranking precedes temperature and nucleus
truncation. The draw starts from the retained, normalized cumulative
probabilities, with the terminal 1 implicit. Floating-point preparation
and the host's tie policy are outside the machine theorem.
-/

namespace Kuno.Tokens
open Lang Lang.Programs Compiler Schedule Logic RelOL RelOL.Prob
open Kraken (WellFormedLayout)

private theorem take_filter {α : Type} {p : α → Bool} {xs : List α} {k : ℕ}
    (order : xs.Pairwise fun x y => p y → p x)
    (enough : k ≤ (xs.filter p).length) :
    (xs.filter p).take k = xs.take k := by
  induction xs generalizing k with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp order
    cases k with
    | zero => simp
    | succ k =>
      by_cases hit : p x = true
      · rw [List.filter_cons_of_pos hit, List.length_cons, Nat.succ_le_succ_iff] at enough
        rw [List.filter_cons_of_pos hit, List.take_succ_cons, List.take_succ_cons,
          ih rest enough]
      · have empty : xs.filter p = [] := List.filter_eq_nil_iff.mpr
          (fun y hy yes => hit (first y hy yes))
        simp [hit, empty] at enough

/-- A witness from each of k disjoint blocks suffices. The witnesses
occur in ranked order, with any fixed tie policy. Keep equality at the
cutoff so the same policy still applies to tied scores. -/
theorem prune {α β : Type} [LinearOrder β] (score : α → β) (cutoff : β)
    {ranked witnesses : List α} {k : ℕ}
    (sorted : ranked.Pairwise fun x y => score y ≤ score x)
    (sub : witnesses.Sublist ranked) (many : k ≤ witnesses.length)
    (high : ∀ x ∈ witnesses, cutoff ≤ score x) :
    (ranked.filter fun x => decide (cutoff ≤ score x)).take k = ranked.take k := by
  apply take_filter (sorted.imp fun h yes => decide_eq_true ((of_decide_eq_true yes).trans h))
  have all : witnesses.filter (fun x => decide (cutoff ≤ score x)) = witnesses :=
    List.filter_eq_self.mpr (fun x hx => decide_eq_true (high x hx))
  have bound := (sub.filter (fun x => decide (cutoff ≤ score x))).length_le
  rw [all] at bound
  exact many.trans bound

noncomputable section

/-- The first prefix reaching the threshold can be found without normalizing
every weight. Normalizing the retained prefixes once gives the same CDF as
renormalizing after truncation. Both identities are over exact reals. -/
theorem nucleus (prefixes : List ℝ) (p total retained : ℝ) (pos : 0 < total) :
    (prefixes.findIdx fun x => decide (p ≤ x / total)) =
      (prefixes.findIdx fun x => decide (p * total ≤ x)) ∧
    (prefixes.map fun x => x / total / (retained / total)) =
      (prefixes.map fun x => x / retained) := by
  constructor
  · simp only [le_div_iff₀ pos]
  · exact congrArg (fun f => prefixes.map f) (funext fun x =>
      div_div_div_cancel_right₀ pos.ne' x retained)

/-- The 53 most significant bits of one uniform 64-bit word. -/
abbrev grid : ℕ := 2 ^ 53

/-- Exclusive upper endpoint. An exact grid boundary belongs to the next row. -/
def cut (p : ℝ) : ℕ := ⌈p * (grid : ℝ)⌉₊

/-- A strict comparison against the real CDF agrees with the integer test. -/
theorem crossing (j : ℕ) (p : ℝ) : j < cut p ↔ (j : ℝ) / grid < p := by
  rw [cut, Nat.lt_ceil, div_lt_iff₀ (by positivity : (0 : ℝ) < grid)]

private theorem bound {p : ℝ} (h : p ≤ 1) : cut p ≤ grid := by
  rw [cut, Nat.ceil_le]
  exact mul_le_of_le_one_left (by positivity) h

/-- Exact set of tickets in a row. In particular, zero-width rows
receive no tickets, including at the origin and at repeated cuts. -/
theorem interval {p q : ℝ} (hq : q ≤ 1) :
    (Finset.range grid).filter (fun j : ℕ => p ≤ (j : ℝ) / grid ∧ (j : ℝ) / grid < q) =
      Finset.Ico (cut p) (cut q) := by
  ext j
  rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico,
    ← not_lt (a := (j : ℝ) / grid) (b := p), ← crossing, ← crossing, not_lt]
  exact and_iff_right_of_imp (fun h => h.2.trans_le (bound hq))

/-- Absolute probability error for any interval of cumulative mass.
The comparison is with the supplied endpoints, before grid rounding. -/
theorem error {p q : ℝ} (hp : 0 ≤ p) (hle : p ≤ q) (hq : q ≤ 1) :
    let hits := (Finset.range grid).filter fun j : ℕ =>
      p ≤ (j : ℝ) / grid ∧ (j : ℝ) / grid < q
    |(hits.card : ℝ) / grid - (q - p)| < 1 / (grid : ℝ) := by
  have pos : (0 : ℝ) < grid := by positivity
  have mono : cut p ≤ cut q := Nat.ceil_mono (mul_le_mul_of_nonneg_right hle pos.le)
  have diff (x : ℝ) (hx : 0 ≤ x) :
      x * grid ≤ (cut x : ℝ) ∧ (cut x : ℝ) < x * grid + 1 :=
    ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (mul_nonneg hx pos.le)⟩
  dsimp only
  rw [interval hq, Nat.card_Ico, Nat.cast_sub mono, div_sub' pos.ne',
    abs_div, abs_of_pos pos, div_lt_div_iff_of_pos_right pos, abs_lt]
  constructor <;> linarith only [(diff p hp).1, (diff p hp).2,
    (diff q (hp.trans hle)).1, (diff q (hp.trans hle)).2]

/-- The final candidate covers all tickets left by the stored prefixes. -/
structure Valid (cdf : Array ℝ) : Prop where
  size : cdf.size < 2 ^ 64
  prob : ∀ i (hi : i < cdf.size), 0 ≤ cdf[i] ∧ cdf[i] ≤ 1
  sorted : ∀ i j (hi : i < cdf.size) (hj : j < cdf.size), i ≤ j → cdf[i] ≤ cdf[j]

/-- Mathematical inverse CDF on a uniform ticket. -/
def rank (cdf : Array ℝ) (j : ℕ) :=
  cdf.findIdx fun p => decide ((j : ℝ) / grid < p)

/-- Prepared input of the existing weighted sampler. -/
def table (cdf : Array ℝ) : Weighted.Table :=
  cdf.map fun p => BitVec.ofNat 64 (cut p)

variable {cdf : Array ℝ}

/-- Certify the integer table directly against the real crossing test. -/
theorem valid (ok : Valid cdf) : Weighted.Valid false (table cdf) grid (rank cdf) := by
  have size : (table cdf).size = cdf.size := by simp [table]
  have fit : (table cdf).size < 2 ^ 64 := size ▸ ok.size
  refine ⟨by decide, by decide, fit, fun j _ => ?_⟩
  change Cut (table cdf) j (rank cdf j)
  refine ⟨fit, by rw [size]; exact Array.findIdx_le_size, fun i hi =>
    ⟨(table cdf)[i], Array.getElem?_eq_getElem hi, ?_⟩⟩
  have idx : i < cdf.size := hi.trans_eq size
  have small := (bound (ok.prob i idx).2).trans_lt (show grid < 2 ^ 64 by decide)
  simp only [table, Array.getElem_map, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, crossing]
  unfold rank
  constructor
  · intro lt
    exact le_of_not_gt fun h =>
      (Bool.eq_false_iff.mp (Array.not_of_lt_findIdx h)) (decide_eq_true lt)
  · intro le
    have yes := Array.findIdx_getElem (w := le.trans_lt idx)
    exact (of_decide_eq_true yes).trans_le (ok.sorted _ i (le.trans_lt idx) idx le)

/-- Group each 2048 consecutive words into one ticket, observing only
the caller's token ID. Repeated IDs are allowed. -/
theorem tickets (cdf : Array ℝ) (token : ℕ → ℕ) :
    Draws (fun u : Fin (2 ^ 64) => token (rank cdf (u.val / 2048)))
      (fun j : Fin grid => token (rank cdf j)) :=
  Draws.divide (m := grid) (d := 2048) (f := fun u => token (rank cdf (u / 2048)))
    (g := fun j => token (rank cdf j)) (by decide) (fun _ _ => rfl)

/-- A single word suffices. The decoded index, unchanged memory and
cursor 1 are observable at the scheduled Kraken call boundary. -/
def Returns (plan : Artifact weighted) (cdf : Array ℝ) (u : Fin (2 ^ 64)) : Prop :=
  let s : State 64 weightedSig := { store := Weighted.input (table cdf) grid, tape := [u] }
  let r := Weighted.reply (table cdf) (some (rank cdf (u.val / 2048)), 1)
  ∃ t, Exec weighted.body s t ∧ t.result = r ∧
    ∀ (name : String) [WellFormedLayout (plan.scratchCode name)] (e : Env weightedSig),
      Input e weighted s →
        CallSpec (plan.scratchCode name) (some name) e.ra (fun m => m = e.entry)
          (fun _ m => Final e t m true ∧ decode e m = some r)
          (by simp [Artifact.scratchCode, compileWith, Kraken.Program.labels, mark])

private theorem single {m n d : ℕ} (split : m = d * n) (pos : 0 < n)
    (f : ℕ → ℕ) (u : Fin m) : scanned n f 0 [u] = (some (f (u.val / d)), 1) := by
  have draw : trial m n u.val = some (u.val / d) := by
    generalize u.val = v
    unfold trial
    rw [split, Nat.mul_mod_left, ite_eq_right (Nat.not_lt_zero _), Nat.mul_div_mul_right _ _ pos]
  simp only [scanned, scan, draw, Option.map_some, Nat.zero_add]

/-- Each checked schedule implements the strict grid draw. A uniform
word followed by token lookup induces the mathematical ticket law. -/
theorem compiled (plan : Artifact weighted) (ok : Valid cdf) (token : ℕ → ℕ) :
    (∀ u, Returns plan cdf u) ∧
    pushforward (fun u : Fin (2 ^ 64) => token (rank cdf (u.val / 2048))) (flat _) =
      pushforward (fun j : Fin grid => token (rank cdf j)) (flat _) := by
  refine ⟨fun u => ?_, (tickets cdf token).sound⟩
  obtain ⟨t, run, eq⟩ := Weighted.execute (valid ok) [u]
  rw [single (d := 2048) (by decide) (by decide)] at eq
  refine ⟨t, run, eq, ?_⟩
  rw [← eq]
  have tags : TagsFit weightedSig := by unfold TagsFit; decide
  intro name layout e init
  exact plan.scratch_correct name tags init run

end
end Kuno.Tokens
