import Kuno.Samplers.Selection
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

/-- Every sample of k distinct positions is equally likely. Equal payloads from
different positions retain their multiplicity and their probabilities add. -/
noncomputable def sample (row : ℕ → α) (n k : ℕ) : Weight (Multiset α) :=
  pushforward (fun ids : Finset ℕ => ids.val.map row) (uniformSet n k)

theorem sample_probability (le : k ≤ n) : Weight.IsProbability (sample row n k) := by
  rw [sample, Weight.IsProbability, mass_pushforward]
  exact probability le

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

/-- The suffix of partial Fisher–Yates and the prefix of bitmap Floyd exclude
private workspace. The other methods have no workspace. -/
def keys (a : Method) (n k : ℕ) (r : Result 64) : Multiset ℕ :=
  let raw := (r.memory[0]?.getD #[]).toList
  let visible := match a with
    | .bitmap => raw.take k
    | .partialShuffle => raw.drop (n-k)
    | _ => raw
  (visible.map BitVec.toNat : List ℕ)

private theorem keys_view (a : Method) (r : Result 64) :
    (keys a n k r).toFinset = (a.view n k r).2 := by
  cases a <;> simp [keys, Method.view, Partial.suffix, Bits.visible, takeRows, observe]

private theorem keys_card {a : Method} {xs : Tape 64} {t : S} (le : b.length ≤ n)
    (run : Exec a.code.body { store := (a.call n b).store, tape := xs } t) :
    (keys a n b.length t.result).card = b.length := by
  have len : (t.result.memory[0]?.getD #[]).size = (a.buffer n b).length := by
    simpa [State.result, Method.call, input] using run.bufferSize ⟨0, by decide⟩
  cases a <;> simp [keys, len, Method.buffer, Bits.buffer, Partial.pool]
  omega

/-- Reading the raw slots is sound. The k-slot result represents a k-set,
so even a bag join cannot replicate a position. -/
theorem keys_valid (a : Method) (fit : n < M) (le : b.length ≤ n)
    (size : b.length + a.scratch n b.length < M) {r : Result 64}
    (hr : r ∈ Weight.support (freshLaw a.code.body (a.call n b).store)) :
    keys a n b.length r = (a.view n b.length r).2.val ∧
    (a.view n b.length r).2 ⊆ range n ∧ (a.view n b.length r).2.card = b.length := by
  have hit : a.view n b.length r ∈ Weight.support ((a.call n b).law .fresh) := by
    apply (Weight.mem_support_bind_iff ..).mpr
    exact ⟨r, hr, by simp [Method.call]⟩
  rw [a.law fit le size, pushforward, Weight.mem_support_bind_iff] at hit
  obtain ⟨s, hs, eq⟩ := hit
  simp only [Weight.support_pure, Set.mem_singleton_iff] at eq
  have ok : s ⊆ range n ∧ s.card = b.length := by
    rw [Weight.mem_support_iff, point] at hs
    exact of_not_not fun h => hs (ite_eq_right h)
  have shape : (a.view n b.length r).2 = s := congrArg Prod.snd eq
  have done : r.control.needs = false := by
    have same : (a.view n b.length r).1 = (complete n s).1 := congrArg Prod.fst eq
    cases a <;> exact congrArg Control.needs same
  choose t run using a.total fit le size
  have finite : r ∈ Weight.support (finiteLaw a.code.body (a.call n b).store r.cursor) := by
    rw [Weight.mem_support_iff, finite_exact _ _ _ _ done, ite_eq_left le_rfl]
    exact hr
  rw [finiteLaw_of_exec _ _ _ (fun xs => (t xs).result)
    (fun xs => ⟨_, run xs, rfl⟩), pushforward, Weight.mem_support_bind_iff] at finite
  obtain ⟨xs, _, found⟩ := finite
  simp only [Weight.support_pure, Set.mem_singleton_iff] at found
  have len : (keys a n b.length r).card = b.length := found.symm ▸ keys_card le (run xs)
  refine ⟨?_, shape.symm ▸ ok⟩
  have unique : (keys a n b.length r).Nodup := by
    rw [← Multiset.toFinset_card_eq_card_iff_nodup, keys_view, shape, ok.2, len]
  rw [← keys_view, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr unique]

/-- Apply the client to a bag of positions in the chosen buffer layout. -/
def query (n : ℕ) (b : Data) (a : Method) (use : Multiset ℕ → Multiset α) :
    Call sig (Multiset α) :=
  { a.call n b with view := use ∘ keys a n b.length }

/-- Lift a position sampler to a query. Only reachable ID bags constrain the client. -/
theorem query_law (a : Method) (fit : n < M) (le : b.length ≤ n)
    (size : b.length + a.scratch n b.length < M) (use : Multiset ℕ → Multiset α)
    (correct : ∀ ids : Finset ℕ, ids ⊆ range n → ids.card = b.length →
      use ids.val = ids.val.map row) :
    (query n b a use).law .fresh = sample row n b.length := by
  have law := congrArg (pushforward (fun y : Exit => y.2.val.map row)) (a.law fit le size)
  rw [Call.law, pushforward_pushforward, pushforward_pushforward] at law
  refine Eq.trans ?_ law
  apply Weight.bind_congr_on_support
  intro r hr
  obtain ⟨eq, inside, count⟩ := keys_valid a fit le size hr
  change Weight.pure (use (keys a n b.length r)) = _
  rw [eq, correct _ inside count]
  rfl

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

/-- Limit of decoded returns with fresh independent refill. Pending requests
are excluded before taking the limit. No normalization on successes is used. -/
noncomputable def decoded (out : Tape 64 → Result 64) : Weight (Result 64) :=
  ⨆ j, Weight.restrict (pushforward out (iid (uniform M) j)) (fun r => r.control.needs = false)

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
      pushforward q.view (decoded out) = sample row n b.length := by
  let a := select n b.length extra
  let q := query n b a (fetch table)
  have chain := (equivalent dense fit le extra).schedule plan
  obtain ⟨_, out, runs, _⟩ := selected_compiled fit le extra plan
  refine ⟨chain, out, runs, ?_⟩
  have limit : freshLaw plan.entry.body q.store = decoded out := by
    rw [fresh_eq_iSup _ _ (by rfl), decoded]
    apply iSup_congr
    intro j
    rw [finiteLaw_of_exec _ _ j out]
    intro xs
    obtain ⟨t, run, eq, _⟩ := runs xs
    exact ⟨t, (plan.same _ _).mp run, eq⟩
  rw [← limit]
  exact chain.law.symm.trans (scan_law fit le)

end Kuno.Database
