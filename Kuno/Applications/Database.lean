import Kuno.Samplers.Subsets.Selection
import Mathlib.Data.Multiset.Bind

/-!
# Sampling a table through a row-ID join

The client observes an unordered bag, including multiplicities. Both scans refer to
one snapshot. A row may include its ID if the client projects that column too.
The implementation supplies the actual ID array to an inner join, without DISTINCT.
-/

namespace Kuno.Database
open Lang Schedule Subset RelOL RelOL.Prob
open Finset (range)
open Subset.Projection

-- Existing clients can continue to use the database names.
export Subset.Projection (sample sample_probability keys keys_valid query query_law)

variable {α : Type} {n k : ℕ} {b : Data} {row : ℕ → α}

/-- Physical row order is irrelevant. Each position has one payload. -/
def snapshot (n : ℕ) (row : ℕ → α) : Multiset (ℕ × α) :=
  (range n).val.map fun i => (i, row i)

/-- The row count and ID bound certify coverage when physical IDs are unique.
Stability links the payload at each physical ID to the original snapshot. -/
theorem certify (table : Multiset (ℕ × α)) (count : table.card = n)
    (unique : (table.map Prod.fst).Nodup) (bound : ∀ r ∈ table, r.1 < n)
    (stable : ∀ r ∈ table, r.2 = row r.1) : table = snapshot n row := by
  let ids := table.map Prod.fst
  have dense : ids.toFinset = range n := by
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hi)
      exact Finset.mem_range.mpr (bound r hr)
    · rw [Multiset.toFinset_card_of_nodup unique, Multiset.card_map, count, Finset.card_range]
  have coverage : ids = (range n).val := by
    rw [← dense, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr unique]
  rw [snapshot, ← coverage, show ids = table.map Prod.fst from rfl, Multiset.map_map]
  exact (Multiset.map_id table).symm.trans (Multiset.map_congr rfl fun r hr =>
    Prod.ext rfl (stable r hr))

/-- SQL equijoin followed by payload projection. Duplicate keys on either side
multiply output rows, so removing duplicates before this step would change the model. -/
def fetch (table : Multiset (ℕ × α)) (ids : Multiset ℕ) : Multiset α :=
  ids.bind fun i => (table.filter fun r => r.1 = i).map Prod.snd

/-- An immutable dense snapshot returns exactly the rows named by the input bag. -/
theorem fetch_snapshot (ids : Multiset ℕ) (valid : ∀ i ∈ ids, i < n) :
    fetch (snapshot n row) ids = ids.map row := by
  rw [fetch, ← Multiset.bind_singleton]
  apply Multiset.bind_congr
  intro i hi
  have one : (range n).val.filter (· = i) = {i} := by
    rw [← Finset.filter_val, Finset.range_filter_eq, ite_eq_left (valid i hi)]
    rfl
  rw [snapshot, Multiset.filter_map]
  simp only [Function.comp_def, one, Multiset.map_singleton]

open scoped ENNReal in
/-- Probability that every sampled ID lies in the first m positions.
This tests the distribution even when the size and uniqueness checks pass. -/
theorem prefix_probability {m : ℕ} (bound : m ≤ n) (k : ℕ) :
    pushforward (fun ids : Multiset ℕ => decide (ids.toFinset ⊆ range m))
      (sample id n k) true = (m.choose k : ℝ≥0∞) * (n.choose k : ℝ≥0∞)⁻¹ := by
  rw [sample, pushforward_pushforward, pushforward, Weight.bind_apply,
    tsum_eq_sum (s := (range m).powersetCard k)]
  · rw [Finset.sum_congr rfl (g := fun _ => (n.choose k : ℝ≥0∞)⁻¹) (fun s hs => by
      obtain ⟨sub, card⟩ := Finset.mem_powersetCard.mp hs
      have valid := sub.trans (Finset.range_mono bound)
      simp [point, valid, card, sub]), Finset.sum_const, nsmul_eq_mul,
      Finset.card_powersetCard, Finset.card_range]
  · intro s hs
    by_cases sub : s ⊆ range m
    · have ne : s.card ≠ k := fun h => hs (Finset.mem_powersetCard.mpr ⟨sub, h⟩)
      simp [point, ne]
    · simp [sub]

/-- A fixed replacement count for a suffix cannot implement a uniform sample.
The first k positions and the set with the last position replaced by m must
both be possible. They contain zero and one suffix rows respectively. -/
theorem fixed_quota_ne {m q : ℕ} (pos : 0 < k) (fits : k ≤ m) (bound : m < n)
    {law : Weight (Multiset ℕ)}
    (quota : ∀ ids ∈ Weight.support law, (ids.filter (m ≤ ·)).card = q) :
    law ≠ sample id n k := by
  intro eq
  subst law
  have test (s : Finset ℕ) (sub : s ⊆ range n) (size : s.card = k) :
      (s.val.filter (m ≤ ·)).card = q := by
    apply quota
    rw [sample, pushforward, Weight.mem_support_bind_iff]
    refine ⟨s, ?_, by simp⟩
    rw [Weight.mem_support_iff, point, ite_eq_left ⟨sub, size⟩]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  have zero := test (range k) (Finset.range_mono (by omega)) (Finset.card_range _)
  have empty : (range k).val.filter (m ≤ ·) = 0 := by
    exact Multiset.filter_eq_nil.mpr fun i hi => not_le.mpr ((Finset.mem_range.mp hi).trans_le fits)
  rw [empty, Multiset.card_zero] at zero
  have hit := test (insert m (range (k-1)))
    (Finset.insert_subset (Finset.mem_range.mpr bound) (Finset.range_mono (by omega)))
    (by rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_range]; omega)
  rw [← zero, Multiset.card_eq_zero, Multiset.filter_eq_nil] at hit
  exact hit m (Finset.mem_insert_self m (range (k-1))) le_rfl

/-- A full sample detects any difference in the bag returned by the join. -/
theorem full_distinguishes {table : Multiset (ℕ × α)}
    (bad : fetch table (range n).val ≠ (range n).val.map row) :
    pushforward (fun ids : Finset ℕ => fetch table ids.val) (uniformSet n n) ≠
      sample row n n := by
  rw [sample, full, pushforward_pure, pushforward_pure]
  intro eq
  have h := congrArg Weight.support eq
  rw [Weight.support_pure, Weight.support_pure, Set.singleton_eq_singleton_iff] at h
  exact bad h

/-- Reference scan. Keeping a payload in a reservoir slot is equivalent to
keeping its position and applying the fixed row projection. -/
def scan (row : ℕ → α) (n : ℕ) (b : Data) :=
  query n b .reservoir (Multiset.map row)

/-- The reference scan has the specified law even when payloads repeat. -/
theorem scan_law (fit : n < M) (le : b.length ≤ n) :
    (scan row n b).law .fresh = sample row n b.length :=
  query_law .reservoir fit le (by simpa [Method.scratch] using le.trans_lt fit)
    _ (fun _ _ _ => rfl)

/-- Replacing the scan with an indexed inner join preserves the bag law.
The budget counts the sampler's data words, excluding tape and SQL storage. -/
theorem equivalent {table : Multiset (ℕ × α)} (dense : table = snapshot n row)
    (fit : n < M) (le : b.length ≤ n) (extra : ℕ) :
    Chain .fresh (b.length + extra) (scan row n b)
      (query n b (select n b.length extra) (fetch table)) := by
  have step := selected fit le extra
  refine ⟨step.source, step.target, (scan_law fit le).trans ?_⟩
  subst table
  exact (query_law _ fit le (feasible fit le extra).2 _ fun ids h _ =>
    fetch_snapshot ids.val fun i hi => Finset.mem_range.mp (h hi)).symm

/-- Every chosen schedule has the same query law as the reference. Each finite
tape has an exact Kraken return. Feeding the raw completed ID bags to the
mathematical join gives the uniform positional sample projected to payloads. -/
theorem compiled {table : Multiset (ℕ × α)} (dense : table = snapshot n row)
    (fit : n < M) (le : b.length ≤ n) (extra : ℕ)
    (plan : Artifact (select n b.length extra).code) :
    let a := select n b.length extra
    let q := query n b a (fetch table)
    Chain .fresh (b.length + extra) (scan row n b) {q with entry := plan.entry} ∧
    ∃ out : Tape 64 → Result 64,
      (∀ xs, Returns plan (a.arg n b.length) (a.buffer n b) xs (out xs)) ∧
      pushforward q.view (completedLaw out) = sample row n b.length := by
  let a := select n b.length extra
  let q := query n b a (fetch table)
  have chain := (equivalent dense fit le extra).schedule plan
  obtain ⟨_, out, runs, _⟩ := selected_compiled fit le extra plan
  refine ⟨chain, out, runs, ?_⟩
  have limit : freshLaw plan.entry.body q.store = completedLaw out := by
    apply freshLaw_of_exec _ _ (by rfl)
    intro xs
    obtain ⟨t, run, eq, _⟩ := runs xs
    exact ⟨t, (plan.same _ _).mp run, eq⟩
  rw [← limit]
  exact chain.law.symm.trans (scan_law fit le)

end Kuno.Database
