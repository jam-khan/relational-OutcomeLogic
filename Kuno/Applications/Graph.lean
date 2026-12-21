import Kuno.Applications.Database

/-!
# Directed negative sampling

Number the off-diagonal entries of the adjacency matrix in row-major order.
In the sparse layout only the sorted forbidden codes are needed. The dense
layout stores the eligible codes in increasing order. Both implement the
same map from uniform positions to edges.
-/

namespace Kuno.Graph
open Lang Schedule Subset RelOL RelOL.Prob Finset

abbrev Edge := ℕ × ℕ

variable {n k i x y : ℕ} {edges : Finset Edge} {e : Edge}

/-- Each direction is a separate candidate. Input loops have no effect. -/
def eligible (n : ℕ) (edges : Finset Edge) (e : Edge) : Prop :=
  e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ e ∉ edges

def encode (n : ℕ) (e : Edge) : ℕ :=
  e.1 * (n - 1) + if e.2 < e.1 then e.2 else e.2 - 1

def decode (n i : ℕ) : Edge :=
  let u := i / (n - 1)
  let r := i % (n - 1)
  (u, if r < u then r else r + 1)

private theorem packed (hu : e.1 < n) (hv : e.2 < n) (hne : e.1 ≠ e.2) :
    encode n e < n * (n - 1) ∧ decode n (encode n e) = e := by
  let r := if e.2 < e.1 then e.2 else e.2 - 1
  have hr : r < n - 1 := by unfold r; split <;> omega
  have pos : 0 < n - 1 := by omega
  constructor
  · have t := Nat.mul_le_mul_right (n - 1) hu
    rw [Nat.succ_mul] at t
    exact lt_of_lt_of_le (Nat.add_lt_add_left hr _) t
  · change decode n (e.1 * (n - 1) + r) = e
    rw [Nat.mul_comm, decode, Nat.mul_add_div pos, Nat.div_eq_of_lt hr, Nat.add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    refine Prod.ext rfl ?_
    dsimp [r]
    split_ifs <;> omega

private theorem unpacked (hi : i < n * (n - 1)) :
    (decode n i).1 < n ∧ (decode n i).2 < n ∧ (decode n i).1 ≠ (decode n i).2 ∧
      encode n (decode n i) = i := by
  have pos : 0 < n - 1 := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hi
  have hu := (Nat.div_lt_iff_lt_mul pos).mpr hi
  have hv := Nat.mod_lt i pos
  have back := Nat.div_add_mod' i (n - 1)
  simp only [encode, decode]
  split_ifs <;> omega

/-- A set removes duplicate positives. The host validates vertex bounds before
building this index, which ignores loops. -/
def blocked (n : ℕ) (edges : Finset Edge) : Finset ℕ :=
  (edges.filter fun p => p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2).image (encode n)

def missing (n : ℕ) (edges : Finset Edge) : Finset ℕ :=
  range (n * (n - 1)) \ blocked n edges

private theorem bounded : blocked n edges ⊆ range (n * (n - 1)) := by
  apply image_subset_iff.mpr
  intro p hp
  obtain ⟨_, hu, hv, ne⟩ := mem_filter.mp hp
  exact mem_range.mpr (packed hu hv ne).1

/-- The number of compressed positions is independent of duplicate edges and loops. -/
theorem population (n : ℕ) (edges : Finset Edge) :
    (missing n edges).card = n * (n - 1) - (blocked n edges).card := by
  rw [missing, card_sdiff_of_subset bounded, card_range]

private theorem available (h : eligible n edges e) : encode n e ∈ missing n edges := by
  obtain ⟨hu, hv, ne, absent⟩ := h
  obtain ⟨ok, back⟩ := packed hu hv ne
  refine mem_sdiff.mpr ⟨mem_range.mpr ok, ?_⟩
  intro hit
  obtain ⟨p, hp, same⟩ := mem_image.mp hit
  obtain ⟨member, a, b, c⟩ := mem_filter.mp hp
  have eq := (packed a b c).2.symm.trans ((congrArg (decode n) same).trans back)
  exact absent (eq ▸ member)

private theorem legal (h : i ∈ missing n edges) :
    eligible n edges (decode n i) ∧ encode n (decode n i) = i := by
  obtain ⟨small, outside⟩ := mem_sdiff.mp h
  obtain ⟨hu, hv, ne, back⟩ := unpacked (mem_range.mp small)
  refine ⟨⟨hu, hv, ne, fun hit => outside ?_⟩, back⟩
  exact mem_image.mpr ⟨_, mem_filter.mpr ⟨hit, hu, hv, ne⟩, back⟩

/-- Zero-based rank in a sorted, duplicate-free array. -/
def rank (s : Finset ℕ) (x : ℕ) : ℕ := (s.filter (· < x)).card

private theorem rank_lt {s : Finset ℕ} (hx : x ∈ s) : rank s x < s.card :=
  card_lt_card ((ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨x, hx, by simp⟩)

private theorem rank_le {s : Finset ℕ} (h : x ≤ y) : rank s x ≤ rank s y :=
  card_le_card fun _ hx => mem_filter.mpr
    ⟨(mem_filter.mp hx).1, lt_of_lt_of_le (mem_filter.mp hx).2 h⟩

private theorem rank_strict {s : Finset ℕ} (hx : x ∈ s) (h : x < y) :
    rank s x < rank s y := by
  apply card_lt_card
  apply (ssubset_iff_of_subset ?_).mpr
  · exact ⟨x, mem_filter.mpr ⟨hx, h⟩, by simp⟩
  · intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1, lt_trans (mem_filter.mp hi).2 h⟩

private theorem rank_image (s : Finset ℕ) : s.image (rank s) = range s.card := by
  refine eq_of_subset_of_card_le (image_subset_iff.mpr fun _ h => mem_range.mpr (rank_lt h)) ?_
  rw [card_range, card_image_of_injOn]
  intro i hi j hj eq
  rcases lt_trichotomy i j with h|h|h
  · exact absurd eq (rank_strict hi h).ne
  · exact h
  · exact absurd eq (rank_strict hj h).ne'

private theorem partition (hx : x < n * (n - 1)) :
    rank (missing n edges) x + rank (blocked n edges) x = x := by
  have inside : (blocked n edges).filter (· < x) ⊆ range x :=
    fun _ hi => mem_range.mpr (mem_filter.mp hi).2
  have eq : (missing n edges).filter (· < x) = range x \ (blocked n edges).filter (· < x) := by
    ext j
    simp only [missing, mem_sdiff, mem_filter, mem_range]
    exact ⟨fun h => ⟨h.2, fun bad => h.1.2 bad.1⟩,
      fun h => ⟨⟨lt_trans h.1 hx, fun bad => h.2 ⟨bad, h.1⟩⟩, h.1⟩⟩
  rw [rank, rank, eq, card_sdiff_add_card_eq_card inside, card_range]

/-- Upper bound in the sorted array b[j] - j, including all ties. -/
def skip (forbidden : Finset ℕ) (r : ℕ) : ℕ :=
  r + (forbidden.filter fun b => b - rank forbidden b ≤ r).card

/-- Skipping the holes recovers exactly the code at the requested rank. -/
theorem skip_rank (hx : x ∈ missing n edges) :
    skip (blocked n edges) (rank (missing n edges) x) = x := by
  have small := mem_range.mp (mem_sdiff.mp hx).1
  have eq : (blocked n edges).filter (fun b =>
      b - rank (blocked n edges) b ≤ rank (missing n edges) x) =
      (blocked n edges).filter (· < x) := by
    apply filter_congr
    intro b hb
    have part := partition (edges := edges) (mem_range.mp (bounded hb))
    rw [show b - rank (blocked n edges) b = rank (missing n edges) b by omega]
    have ne : x ≠ b := fun h => (mem_sdiff.mp hx).2 (h.symm ▸ hb)
    exact ⟨fun h => by
      by_contra! h'
      exact (rank_strict hx (lt_of_le_of_ne h' ne)).not_ge h, fun h => rank_le h.le⟩
  rw [skip, eq]
  exact partition small

/-- Decode a compressed position to an absent directed edge. -/
def edgeAt (n : ℕ) (edges : Finset Edge) (r : ℕ) : Edge :=
  decode n (skip (blocked n edges) r)

def position (n : ℕ) (edges : Finset Edge) (e : Edge) : ℕ :=
  rank (missing n edges) (encode n e)

/-- Every eligible edge has a position and reading this position returns the edge. -/
theorem edge_position (h : eligible n edges e) :
    position n edges e < (missing n edges).card ∧ edgeAt n edges (position n edges e) = e := by
  have hx := available h
  refine ⟨rank_lt hx, ?_⟩
  rw [edgeAt, position, skip_rank hx]
  exact (packed h.1 h.2.1 h.2.2.1).2

/-- Every in-range position gives an eligible edge with that exact rank.
This covers both the sparse upper bound lookup and the dense sorted array. -/
theorem position_edge (hi : i < (missing n edges).card) :
    eligible n edges (edgeAt n edges i) ∧ position n edges (edgeAt n edges i) = i := by
  have mem := mem_range.mpr hi
  rw [← rank_image] at mem
  obtain ⟨x, hx, rfl⟩ := mem_image.mp mem
  obtain ⟨ok, back⟩ := legal hx
  rw [edgeAt, skip_rank hx, position, back]
  exact ⟨ok, rfl⟩

/-- The client observes all output entries, in any order. -/
noncomputable def law (n : ℕ) (edges : Finset Edge) (k : ℕ) : Weight (Multiset Edge) :=
  Database.sample (edgeAt n edges) (missing n edges).card k

/-- A legal reply contains exactly k distinct missing edges. -/
def Valid (n : ℕ) (edges : Finset Edge) (k : ℕ) (reply : Multiset Edge) : Prop :=
  reply.Nodup ∧ reply.card = k ∧ ∀ e ∈ reply, eligible n edges e

variable {reply : Multiset Edge}

/-- No deduplication or filtering step is needed after a completed call. -/
theorem valid (hit : reply ∈ Weight.support (law n edges k)) : Valid n edges k reply := by
  rw [law, Database.sample, pushforward, Weight.mem_support_bind_iff] at hit
  obtain ⟨s, hs, eq⟩ := hit
  simp only [Weight.support_pure, Set.mem_singleton_iff] at eq
  subst reply
  have inside : s ⊆ range (missing n edges).card ∧ s.card = k := by
    rw [Weight.mem_support_iff, Subset.point] at hs
    exact of_not_not fun h => hs (ite_eq_right h)
  have atRank (i : ℕ) (hi : i ∈ s.val) := position_edge (mem_range.mp (inside.1 hi))
  refine ⟨s.nodup.map_on ?_, (Multiset.card_map ..).trans inside.2, ?_⟩
  · intro i hi j hj h
    exact (atRank i hi).2.symm.trans ((congrArg (position n edges) h).trans (atRank j hj).2)
  · intro e he
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp he
    exact (atRank i hi).1

open scoped ENNReal in
/-- Every legal k-set has probability one over the number of k-subsets of the
complement. This is a joint law, including dependence between output edges. -/
theorem uniform (ok : Valid n edges k reply) :
    law n edges k reply = (Nat.choose (missing n edges).card k : ℝ≥0∞)⁻¹ := by
  let index := position n edges
  let read := edgeAt n edges
  have atEdge (e : Edge) (he : e ∈ reply) := edge_position (ok.2.2 e he)
  have unique : (reply.map index).Nodup := by
    refine Multiset.Nodup.map_on ?_ ok.1
    intro a ha b hb h
    exact (atEdge a ha).2.symm.trans ((congrArg read h).trans (atEdge b hb).2)
  let ids : Finset ℕ := ⟨_, unique⟩
  have inside : ids ⊆ range (missing n edges).card := by
    intro i hi
    obtain ⟨e, he, rfl⟩ := Multiset.mem_map.mp (show i ∈ reply.map index from hi)
    exact mem_range.mpr (atEdge e he).1
  have size : ids.card = k := (Multiset.card_map ..).trans ok.2.1
  have same : ids.val.map read = reply := by
    change (reply.map index).map read = reply
    rw [Multiset.map_map]
    exact (Multiset.map_congr rfl fun e h => (atEdge e h).2).trans (Multiset.map_id _)
  rw [law, Database.sample, pushforward, Weight.bind_apply, tsum_eq_single ids]
  · rw [Subset.point, ite_eq_left ⟨inside, size⟩, same]
    simp
  · intro t ne
    rw [Subset.point]
    split
    · rename_i ht
      have diff : reply ≠ t.val.map read := by
        intro eq
        apply ne
        apply Finset.val_inj.mp
        change t.val = reply.map index
        rw [eq, Multiset.map_map]
        symm
        exact (Multiset.map_congr rfl fun i h =>
          (position_edge (mem_range.mp (ht.1 h))).2).trans (Multiset.map_id _)
      simp [read] at diff
      simp [diff]
    · simp

/-- Scanning all pairs and truncating the filtered list to its first k
elements loses a legal reply whenever the sample is nonempty and proper. -/
theorem prefix_ne (pos : 0 < k) (lt : k < (missing n edges).card) :
    Weight.pure ((range k).val.map (edgeAt n edges)) ≠ law n edges k := by
  let ids := insert k (range (k - 1))
  have size : ids.card = k := by
    unfold ids
    rw [card_insert_of_notMem (by simp), card_range]
    omega
  have inside : ids ⊆ range (missing n edges).card :=
    insert_subset (mem_range.mpr lt) (range_mono (by omega))
  have hit : ids.val.map (edgeAt n edges) ∈ Weight.support (law n edges k) := by
    rw [law, Database.sample, pushforward, Weight.mem_support_bind_iff]
    refine ⟨ids, ?_, by simp⟩
    rw [Weight.mem_support_iff, Subset.point, ite_eq_left ⟨inside, size⟩]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  intro eq
  rw [← eq, Weight.support_pure, Set.mem_singleton_iff] at hit
  have found : edgeAt n edges k ∈ (range k).val.map (edgeAt n edges) := by
    rw [← hit]
    exact Multiset.mem_map.mpr ⟨k, mem_insert_self k (range (k - 1)), rfl⟩
  obtain ⟨i, hi, same⟩ := Multiset.mem_map.mp found
  have less := mem_range.mp hi
  exact less.ne ((position_edge (less.trans lt)).2.symm.trans
    ((congrArg (position n edges) same).trans (position_edge lt).2))

/-- For any of the four scheduled subset kernels, the decoded buffer followed
by rank lookup implements the same negative-edge law under independent refill.
Only the position sampler is compiled. -/
theorem compiled (n : ℕ) (edges : Finset Edge) (a : Method) (b : Data)
    (fit : (missing n edges).card < M) (le : b.length ≤ (missing n edges).card)
    (size : b.length + a.scratch (missing n edges).card b.length < M)
    (plan : Artifact a.code) :
    let count := (missing n edges).card
    ∃ out : Tape 64 → Result 64,
      (∀ xs, Returns plan (a.arg count b.length) (a.buffer count b) xs (out xs)) ∧
      pushforward (fun r => (Database.keys a count b.length r).map (edgeAt n edges))
        (Database.decoded out) = law n edges b.length := by
  let count := (missing n edges).card
  choose t run using a.total fit le size
  let out := fun xs => (t xs).result
  refine ⟨out, fun xs => machine plan ⟨_, run xs, rfl⟩, ?_⟩
  have limit : freshLaw a.code.body (a.call count b).store = Database.decoded out := by
    rw [fresh_eq_iSup _ _ (by rfl), Database.decoded]
    apply iSup_congr
    intro j
    rw [finiteLaw_of_exec _ _ j out]
    exact fun xs => ⟨t xs, run xs, rfl⟩
  rw [← limit]
  exact Database.query_law (n := count) (b := b) (row := edgeAt n edges) a fit le size
    (Multiset.map (edgeAt n edges)) (fun _ _ _ => rfl)

end Kuno.Graph
