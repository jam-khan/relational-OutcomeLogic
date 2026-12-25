import Kuno.Samplers.Weighted.Cumulative
import Kuno.Scheduling.Word

/-! # Speculative decoding and token recovery -/

/-!
## Target token law

A proposal ticket is a pair (x,u) with u < q x. All such pairs are equally
likely. The independent recovery ticket v indexes concatenated intervals of
positive target surplus. If there is no surplus, give v a single dummy value.
-/

namespace Kuno.Speculative

open Finset

variable {q p : ℕ → ℕ} {n x y u v : ℕ}

/-- Width of the independent recovery draw, including the degenerate case. -/
def width (q p : ℕ → ℕ) (n : ℕ) := max 1 (excess p q n)

/-- Each rejected proposal ticket funds one unit of recovery mass. -/
theorem balance (h : ∑ i ∈ range n, q i = ∑ i ∈ range n, p i) :
    excess q p n = excess p q n := by
  have eq : ∑ i ∈ range n, (q i + (p i - q i)) = ∑ i ∈ range n, (p i + (q i - p i)) :=
    sum_congr rfl fun i _ => by omega
  rw [sum_add_distrib, sum_add_distrib, h] at eq
  exact (Nat.add_left_cancel eq).symm

/-- Public token, forgetting whether the draft was accepted. -/
def token (q p : ℕ → ℕ) (n x u v : ℕ) : ℕ :=
  if u < p x then x else select p q n v

private theorem proposal_count (q p : ℕ → ℕ) (n x y : ℕ) :
    (∑ u ∈ range (q x), ∑ v ∈ range (width q p n),
      if token q p n x u v = y then 1 else 0) =
    (if x = y then min (q x) (p x) * width q p n else 0) +
    (q x - p x) * ∑ v ∈ range (width q p n), if select p q n v = y then 1 else 0 := by
  have small : {u ∈ range (q x) | u < p x} = range (min (q x) (p x)) := by
    ext u
    simp [lt_min_iff]
  have large : {u ∈ range (q x) | ¬u < p x} = Ico (p x) (q x) := by
    ext u
    simp [and_comm]
  have term (u v : ℕ) : (if token q p n x u v = y then 1 else 0) =
      (if u < p x then (if x = y then 1 else 0) else
        (if select p q n v = y then 1 else 0)) := by
    by_cases h : u < p x <;> simp [token, h]
  simp_rw [term, sum_ite_irrel]
  rw [sum_ite (p := fun u => u < p x), small, large]
  simp

/-- Every target token has exactly its specified multiplicity times the common
recovery width among all equally likely input triples. -/
theorem token_count (h : ∑ i ∈ range n, q i = ∑ i ∈ range n, p i) (hy : y < n) :
    (∑ x ∈ range n, ∑ u ∈ range (q x), ∑ v ∈ range (width q p n),
      if token q p n x u v = y then 1 else 0) = p y * width q p n := by
  simp_rw [proposal_count]
  rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_range.mpr hy), ← sum_mul]
  change _ + excess q p n * _ = _
  rw [balance h]
  have end_le := excess_mono p q (show y + 1 ≤ n from hy)
  rw [excess_succ] at end_le
  by_cases zero : excess p q n = 0
  · rw [zero, zero_mul, add_zero, min_eq_right (by omega)]
  · have eq : width q p n = excess p q n := max_eq_right (by omega)
    rw [eq, select_count hy, mul_comm _ (p y - q y), ← add_mul]
    congr 1
    omega

private theorem reuse_proposal (q p : ℕ → ℕ) (n x y : ℕ)
    (covers : p x < q x → q x - p x = excess p q n) :
    (∑ u ∈ range (q x), if token q p n x u (u - p x) = y then 1 else 0) * width q p n =
    ∑ u ∈ range (q x), ∑ v ∈ range (width q p n),
      if token q p n x u v = y then 1 else 0 := by
  let f := fun u => if token q p n x u (u - p x) = y then 1 else 0
  have keep (k : ℕ) (hk : k ≤ p x) : (∑ u ∈ range k, f u) = if x = y then k else 0 := by
    have eq : ∀ u ∈ range k, f u = if x = y then 1 else 0 :=
      fun u hu => by simp [f, token, (mem_range.mp hu).trans_le hk]
    rw [sum_congr rfl eq]
    simp
  rw [proposal_count]
  change (∑ u ∈ range (q x), f u) * width q p n = _
  by_cases pos : p x < q x
  · have size : q x - p x = width q p n := by
      rw [width, ← covers pos]
      omega
    have split : (∑ u ∈ range (q x), f u) = (∑ u ∈ range (p x), f u) +
        ∑ v ∈ range (width q p n), if select p q n v = y then 1 else 0 := by
      conv_lhs => rw [show q x = p x + width q p n by omega]
      rw [sum_range_add]
      congr 1
      apply sum_congr rfl
      intro i _
      simp [f, token]
    rw [split, keep _ le_rfl, size, min_eq_right pos.le, add_mul,
      mul_comm (∑ v ∈ range (width q p n), if select p q n v = y then 1 else (0 : ℕ))]
    simp
  · rw [keep _ (by omega), min_eq_left (by omega), Nat.sub_eq_zero_of_le (by omega)]
    simp

/-- If every possible rejection spans the whole recovery range, indexing it
by the decision offset eliminates the independent recovery ticket. Each token
then occurs exactly p[y] times among the equally likely proposal tickets. -/
theorem reuse_count (h : ∑ i ∈ range n, q i = ∑ i ∈ range n, p i)
    (covers : ∀ x < n, p x < q x → q x - p x = excess p q n) (hy : y < n) :
    (∑ x ∈ range n, ∑ u ∈ range (q x),
      if token q p n x u (u - p x) = y then 1 else 0) = p y := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < width q p n by unfold width; omega)
  rw [← token_count h hy, sum_mul]
  exact sum_congr rfl fun x hx => reuse_proposal q p n x y (covers x (mem_range.mp hx))

/-- Triples in the finite experiment. Each proposal x occurs q x times for
each recovery ticket. -/
abbrev Ticket (q p : ℕ → ℕ) (n : ℕ) :=
  Σ x : Fin n, Fin (q x) × Fin (width q p n)

theorem rejected (h : ∑ i ∈ range n, q i = ∑ i ∈ range n, p i)
    (hx : x < n) (hu : u < q x) (no : ¬u < p x) : width q p n = excess p q n := by
  have le := excess_mono q p (show x + 1 ≤ n from hx)
  rw [excess_succ, balance h] at le
  exact max_eq_right (by omega)

/-- The token observed on a legal triple belongs to the vocabulary. -/
def report (h : ∑ i ∈ range n, q i = ∑ i ∈ range n, p i) (t : Ticket q p n) : Fin n :=
  ⟨token q p n t.1 t.2.1 t.2.2, by
    unfold token
    split
    · exact t.1.isLt
    · rename_i no
      have hv := t.2.2.isLt.trans_eq (rejected h t.1.isLt t.2.1.isLt no)
      exact (select_interval hv).1⟩

private theorem card_report (h : ∑ i ∈ range n, q i = ∑ i ∈ range n, p i) (y : Fin n) :
    #{t : Ticket q p n | report h t = y} = p y * width q p n := by
  rw [card_filter, Fintype.sum_sigma]
  simp only [Fintype.sum_prod_type, Fin.ext_iff, report]
  rw [← token_count h y.isLt, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro u _
  rw [← Fin.sum_univ_eq_sum_range]

open RelOL RelOL.Prob
open scoped ENNReal

/-- Under the uniform law on triples, the public token has the normalized
target law for positive total mass. -/
theorem law (h : ∑ i ∈ range n, q i = ∑ i ∈ range n, p i) :
    pushforward (report h) (fun _ => (Fintype.card (Ticket q p n) : ℝ≥0∞)⁻¹) =
      fun y : Fin n => (p y : ℝ≥0∞) / ↑(∑ i ∈ range n, p i) := by
  have card : Fintype.card (Ticket q p n) = (∑ i ∈ range n, p i) * width q p n := by
    simp only [Ticket, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
    rw [← sum_mul, Fin.sum_univ_eq_sum_range, h]
  funext y
  rw [pushforward_apply, Weight.mass_eq_tsum, tsum_fintype]
  simp only [Weight.restrict, ← sum_filter, sum_const, nsmul_eq_mul, card, card_report h,
    Nat.cast_mul, ← div_eq_mul_inv]
  exact ENNReal.mul_div_mul_right _ _ (by simp [width]) (by simp)

end Kuno.Speculative

/-!
## Ranking rejected proposals

Each rejected decision has a unique rank among all rejected decisions.
Exchange that rank with the independent recovery ticket, leaving acceptance
alone. The token and acceptance bit are public. The rejected proposal is not.
-/

namespace Kuno.Speculative
open RelOL RelOL.Prob Logic
open scoped ENNReal

/-- Uniform on these pairs means sampling a proposal proportionally to its
draft count and a decision uniformly within that proposal. -/
abbrev Decision (q : ℕ → ℕ) (n : ℕ) := Σ x : Fin n, Fin (q x)

def position (q p : ℕ → ℕ) (x u : ℕ) := excess q p x + (u - p x)

variable {q p : ℕ → ℕ} {n x u : ℕ}

theorem position_lt (hx : x < n) (hu : u < q x) (no : ¬u < p x) :
    position q p x u < excess q p n := by
  apply lt_of_lt_of_le _ (excess_mono q p (show x + 1 ≤ n from hx))
  rw [position, excess_succ]
  omega

private theorem index_position (hx : x < n) (hu : u < q x) (no : ¬u < p x) :
    select q p n (position q p x u) = x := by
  obtain ⟨_, lo, hi⟩ := select_interval (position_lt hx hu no)
  apply le_antisymm
  · apply le_of_not_gt
    intro h
    have := (excess_mono q p h).trans lo
    rw [excess_succ] at this
    unfold position at this
    omega
  · apply le_of_not_gt
    intro h
    have := hi.trans_le (excess_mono q p h)
    unfold position at this
    omega

private def pick (q p : ℕ → ℕ) (n v : ℕ) (hv : v < excess q p n) : Decision q n :=
  let x := select q p n v
  have iv := select_interval hv
  ⟨⟨x, iv.1⟩, ⟨p x + (v - excess q p x), by
    obtain ⟨lo, hi⟩ := iv.2
    rw [excess_succ] at hi
    change p x + (v - excess q p x) < q x
    unfold x
    omega⟩⟩

private theorem decision_ext {a b : Decision q n} (x : a.1.val = b.1.val)
    (eq : a.2.val = b.2.val) : a = b := by
  rcases a with ⟨i,u⟩
  rcases b with ⟨j,v⟩
  obtain rfl : i = j := Fin.ext x
  exact congrArg (Sigma.mk i) (Fin.ext eq)

private theorem pick_position (d : Decision q n) (no : ¬d.2.val < p d.1) :
    pick q p n (position q p d.1 d.2) (position_lt d.1.isLt d.2.isLt no) = d := by
  have sel := index_position d.1.isLt d.2.isLt no
  apply decision_ext sel
  simp only [pick, sel]
  unfold position
  omega

/-- Concatenating the draft intervals turns one uniform integer rank into
a proposal and a decision. Empty intervals can never be selected. -/
def draftRanks (q : ℕ → ℕ) (n : ℕ) : Fin (excess q (fun _ => 0) n) ≃ Decision q n where
  toFun r := pick q (fun _ => 0) n r r.isLt
  invFun d := ⟨position q (fun _ => 0) d.1 d.2,
    position_lt d.1.isLt d.2.isLt (Nat.not_lt_zero _)⟩
  left_inv r := by
    have := (select_interval r.isLt).2.1
    apply Fin.ext
    simp only [position, pick]
    omega
  right_inv d := pick_position d (Nat.not_lt_zero _)

variable (bal : ∑ i ∈ Finset.range n, q i = ∑ i ∈ Finset.range n, p i)
include bal

private theorem inRange {d : Decision q n} (no : ¬d.2.val < p d.1)
    (v : Fin (width q p n)) : v.val < excess q p n := by
  rw [balance bal, ← rejected bal d.1.isLt d.2.isLt no]
  exact v.isLt

private theorem room {d : Decision q n} (no : ¬d.2.val < p d.1) :
    position q p d.1 d.2 < width q p n := by
  rw [rejected bal d.1.isLt d.2.isLt no, ← balance bal]
  exact position_lt d.1.isLt d.2.isLt no

omit bal in
private theorem picked {v : ℕ} (h : v < excess q p n) :
    let d := pick q p n v h
    ¬d.2.val < p d.1 ∧ position q p d.1 d.2 = v := by
  have lo := (select_interval h).2.1
  simp only [pick, position]
  omega

private def exchange (z : Decision q n × Fin (width q p n)) :
    Decision q n × Fin (width q p n) :=
  if no : z.1.2.val < p z.1.1 then z else
    (pick q p n z.2 (inRange bal no z.2), ⟨position q p z.1.1 z.1.2, room bal no⟩)

private theorem twice : Function.Involutive (exchange bal) := by
  rintro ⟨d,v⟩
  by_cases ok : d.2.val < p d.1
  · have eq : exchange bal (d,v) = (d,v) := by rw [exchange, dite_eq_left ok]
    rw [eq, eq]
  obtain ⟨no, pos⟩ := picked (inRange bal ok v)
  have first : exchange bal (d,v) =
      (pick q p n v (inRange bal ok v), ⟨_, room bal ok⟩) := by
    rw [exchange, dite_eq_right ok]
  rw [first, exchange, dite_eq_right no]
  exact Prod.ext (pick_position d ok) (Fin.ext pos)

omit bal in
def asPair (q p : ℕ → ℕ) (n : ℕ) :
    Ticket q p n ≃ Decision q n × Fin (width q p n) where
  toFun t := (⟨t.1, t.2.1⟩, t.2.2)
  invFun z := ⟨z.1.1, z.1.2, z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The extra coordinate exists only in the coupling. -/
def trade : Ticket q p n ≃ Decision q n × Fin (width q p n) :=
  (asPair q p n).trans ⟨exchange bal, exchange bal, twice bal, twice bal⟩

/-- Reuse a rejected decision without sampling a recovery ticket. -/
def rankedReport (d : Decision q n) : Fin n :=
  ⟨token q p n d.1 d.2 (position q p d.1 d.2), by
    rw [token]
    split
    · exact d.1.isLt
    · rename_i no
      exact (select_interval ((position_lt d.1.isLt d.2.isLt no).trans_eq (balance bal))).1⟩

def independent (t : Ticket q p n) : Bool × Fin n :=
  (decide (t.2.1.val < p t.1), report bal t)

def ranked (d : Decision q n) : Bool × Fin n :=
  (decide (d.2.val < p d.1), rankedReport bal d)

/-- The exchange preserves acceptance and the reported token pointwise. -/
theorem match_reply (t : Ticket q p n) :
    independent bal t = ranked bal (trade bal t).1 := by
  let z := asPair q p n t
  change _ = ranked bal (exchange bal z).1
  by_cases ok : z.1.2.val < p z.1.1
  · rw [exchange, dite_eq_left ok]
    change t.2.1.val < p t.1 at ok
    simp [independent, ranked, z, asPair, report, rankedReport, token, ok]
  obtain ⟨no, pos⟩ := picked (inRange bal ok z.2)
  rw [exchange, dite_eq_right ok]
  have no' : ¬ t.2.1.val < p t.1 := ok
  simp only [independent, ranked, Fin.ext_iff, Prod.mk.injEq, report, rankedReport, token,
    no, no', pos, ite_false, decide_false, true_and]
  rfl

/-- Joint law of tag and token. No single-rejecting-proposal premise. -/
theorem rankedProof : Draws (independent bal) (ranked bal) := by
  have : Nonempty (Fin (width q p n)) := ⟨⟨0, by unfold width; omega⟩⟩
  exact Draws.of_equiv (trade bal) (match_reply bal)

theorem rankedLaw :
    pushforward (rankedReport bal) (flat (Decision q n)) =
      fun y : Fin n => (p y : ℝ≥0∞) / ↑(∑ i ∈ Finset.range n, p i) := by
  have h := congrArg (pushforward Prod.snd) (rankedProof bal).sound
  rw [pushforward_pushforward, pushforward_pushforward] at h
  exact h.symm.trans (law bal)

end Kuno.Speculative

/-!
## Comparing recovery strategies

The caller supplies a uniformly sampled rank in the entire draft, not
a fixed public proposal. Equal histograms use a singleton recovery range.
-/

namespace Kuno.Speculative
open RelOL RelOL.Prob Logic
noncomputable section

abbrev total (q : ℕ → ℕ) (n : ℕ) := excess q (fun _ => 0) n

variable {q p : ℕ → ℕ} {n : ℕ}
variable (bal : ∑ i ∈ Finset.range n, q i = ∑ i ∈ Finset.range n, p i)

def packedRank (q p : ℕ → ℕ) (n : ℕ) :
    Fin (total q n * width q p n) ≃ Ticket q p n :=
  finProdFinEquiv.symm.trans ((Equiv.prodCongr (draftRanks q n) (Equiv.refl _)).trans
    (asPair q p n).symm)

def delayedStep (d : Decision q n) : Weight (Bool × Fin n) :=
  if d.2.val < p d.1 then Weight.pure (true, d.1) else
    pushforward (fun v => independent bal ⟨d.1, d.2, v⟩) (flat (Fin (width q p n)))

private theorem split (d : Decision q n) :
    pushforward (fun v => independent bal ⟨d.1, d.2, v⟩) (flat (Fin (width q p n))) =
      delayedStep bal d := by
  by_cases accept : d.2.val < p d.1
  · have : Nonempty (Fin (width q p n)) := ⟨⟨0, by unfold width; omega⟩⟩
    have keep (v : Fin (width q p n)) : independent bal ⟨d.1, d.2, v⟩ = (true, d.1) := by
      simp [independent, report, token, accept]
    simp only [delayedStep, accept, ite_true, pushforward, keep]
    exact Weight.bind_const_of_isProbability _ flat_prob _
  · simp [delayedStep, accept]

/-- Independent recovery may be delayed past the acceptance check. -/
theorem delay :
    Weight.bind (flat (Fin (total q n))) (fun r => delayedStep bal (draftRanks q n r)) =
      pushforward (independent bal) (flat (Ticket q p n)) := by
  rw [reindex (draftRanks q n) (delayedStep bal), pushforward,
    ← reindex (asPair q p n).symm (fun t => Weight.pure (independent bal t)), flat_product]
  exact congrArg (Weight.bind _) (funext fun d => (split bal d).symm)

/-- Both one-draw transforms preserve the joint law of acceptance and token.
A 64-bit implementation must additionally check the product before packing. -/
theorem recovery :
    let delayed := Weight.bind (flat (Fin (total q n)))
      (fun r => delayedStep bal (draftRanks q n r))
    let packed := pushforward (independent bal ∘ packedRank q p n) (flat _)
    let reuse := pushforward (ranked bal ∘ draftRanks q n) (flat _)
    delayed = packed ∧ delayed = reuse := by
  have pack := reindex (packedRank q p n) (fun t => Weight.pure (independent bal t))
  have reuse := reindex (draftRanks q n) (fun d => Weight.pure (ranked bal d))
  exact ⟨(delay bal).trans pack.symm,
    (delay bal).trans ((rankedProof bal).sound.trans reuse.symm)⟩

end
end Kuno.Speculative

/-!
## Reference implementation

The caller supplies the two integer tables, a proposal and two tickets.
The loop invariant accounts for the positive surplus skipped so far.
-/

namespace Kuno.Speculative

open Lang Lang.Programs Lang.Programs.Speculative Compiler

open scoped Kuno.Lang.Slots

private abbrev ReferenceState := State 64 speculativeSig
/-- Read-only draft and target arrays in the generated entry. -/
abbrev Buffers := Vector (Array (Word 64)) speculativeSig.buffers.length

/-- Two aligned tables representing the draft and target masses. -/
structure Tables (m : Buffers) (n : ℕ) (q p : ℕ → ℕ) : Prop where
  size : m[0].size = n
  aligned : m[1].size = n
  fits : n < 2 ^ 64
  draft : ∀ i, i < n → (m[0][i]?.map BitVec.toNat) = some (q i)
  target : ∀ i, i < n → (m[1][i]?.map BitVec.toNat) = some (p i)

variable {m : Buffers} {q p : ℕ → ℕ} {n i x y u v : ℕ} {s : ReferenceState}

private structure Ready (m : Buffers) (s : ReferenceState) : Prop where
  live : s.store.control = .running
  mem : s.store.mem = m
  cursor : s.cursor = 0

private def load (j : Slot speculativeSig) (s : ReferenceState) : ReferenceState :=
  (s.perform (.load i%4 i%0 (.slot j))).perform (.load i%5 i%1 (.slot j))

private theorem loaded (tables : Tables m n q p) (h : Ready m s)
    (j : Fin 4) (hj : s.store.slot[j.val].toNat = i) (hi : i < n) :
    let t := load (j.castLE (by decide)) s
    Ready m t ∧ (∀ k : Fin 4, t.store.slot[k.val] = s.store.slot[k.val]) ∧
    t.store.slot[4].toNat = q i ∧ t.store.slot[5].toNat = p i := by
  obtain ⟨a, ha, ea⟩ := Option.map_eq_some_iff.mp (tables.draft i hi)
  obtain ⟨b, hb, eb⟩ := Option.map_eq_some_iff.mp (tables.target i hi)
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  all_goals
    simp (disch := omega) [load, Vector.getElem_set_ne, State.perform, State.active,
      Op.eval, Expr.eval, Store.put, h.live, h.mem, h.cursor, hj, ha, hb, ea, eb]

private def step : Stmt 64 speculativeSig :=
  .seq take (.op (.set i%3 (.add v%3 (.lit 1))))

private structure AtRow (m : Buffers) (s : ReferenceState) (q p : ℕ → ℕ) (i v : ℕ)
    : Prop extends Ready m s where
  index : s.store.slot[3].toNat = i
  ticket : s.store.slot[2].toNat + excess p q i = v

private theorem delta {a b : Word 64} {u w : ℕ}
    (ha : a.toNat = u) (hb : b.toNat = w) (h : u < w) :
    (b - a).toNat = w - u := by
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, ha, hb]; omega), ha, hb]

private theorem miss (r : AtRow m s q p i v) (a : s.store.slot[4].toNat = q i)
    (b : s.store.slot[5].toNat = p i) (fit : i + 1 < 2 ^ 64) (skip : excess p q (i + 1) ≤ v) :
    ∃ t, Exec step s t ∧ AtRow m t q p (i + 1) v := by
  rw [excess_succ] at skip
  have ticket := r.ticket
  by_cases pos : q i < p i
  · have d := delta a b pos
    have le : s.store.slot[5] - s.store.slot[4] ≤ s.store.slot[2] := by
      rw [BitVec.le_def, d]
      omega
    refine ⟨_, .seq (.yes ?_ (.no ?_ (.op ..))) (.op ..), ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩⟩
    · simp [Test.holds, State.active, r.live, Test.eval, Expr.eval, BitVec.ult_iff_lt,
        BitVec.lt_def, a, b, pos]
    · apply Bool.eq_false_iff.mpr
      simp [Test.holds, State.active, r.live, Test.eval, Expr.eval, BitVec.ult_iff_lt, le]
    all_goals simp [State.perform, State.active, Op.eval, Expr.eval, Store.put, r.live,
      r.mem, r.cursor, r.index, BitVec.toNat_sub_of_le le, d, excess_succ]
    all_goals omega
  · refine ⟨_, .seq (.no ?_ (.op ..)) (.op ..), ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩⟩
    · apply Bool.eq_false_iff.mpr
      simp [Test.holds, State.active, r.live, Test.eval, Expr.eval, BitVec.ult_iff_lt,
        BitVec.lt_def, a, b, pos]
    all_goals simp [State.perform, State.active, Op.eval, Expr.eval, Store.put, r.live,
      r.mem, r.cursor, r.index, excess_succ]
    all_goals omega

private theorem hit (r : AtRow m s q p i v) (a : s.store.slot[4].toNat = q i)
    (b : s.store.slot[5].toNat = p i) (hi : v < excess p q (i + 1)) :
    ∃ t, Exec step s t ∧ t.result = ⟨.done "Recovered" [.ofNat 64 i], m.toArray, 0⟩ := by
  rw [excess_succ] at hi
  have ticket := r.ticket
  have pos : q i < p i := by omega
  have d := delta a b pos
  refine ⟨_, .seq (.yes ?_ (.yes ?_ (.op ..))) (.op ..), ?_⟩
  · simp [Test.holds, State.active, r.live, Test.eval, Expr.eval, BitVec.ult_iff_lt,
      BitVec.lt_def, a, b, pos]
  · simp [Test.holds, State.active, r.live, Test.eval, Expr.eval, BitVec.ult_iff_lt,
      BitVec.lt_def, d]
    omega
  · simp [State.perform, State.active, State.result, Op.eval, Expr.eval, r.live, r.mem,
      r.cursor, ← r.index]

private theorem scan_to (tables : Tables m n q p) (hy : y < n)
    (lo : excess p q y ≤ v) (hi : v < excess p q (y + 1)) {i : ℕ} {s : ReferenceState} (le : i ≤ y)
    (r : AtRow m s q p i v) :
    ∃ t, Exec Programs.Speculative.scan s t ∧
      t.result = ⟨.done "Recovered" [.ofNat 64 y], m.toArray, 0⟩ := by
  have lt := le.trans_lt hy
  have test : Test.holds (.lt v%3 (.len i%0)) s = true := by
    have small : i < n % 2 ^ 64 := (Nat.mod_eq_of_lt tables.fits).symm ▸ lt
    simpa [Test.holds, State.active, Test.eval, Expr.eval, r.live, r.mem, r.index,
      BitVec.ult_iff_lt, BitVec.lt_def, tables.size] using small
  obtain ⟨h, same, a, b⟩ := loaded tables r.toReady i%3 r.index lt
  have atNext : AtRow m (load i%3 s) q p i v :=
    ⟨h, (congrArg BitVec.toNat (same i%3)).trans r.index,
      (congrArg (fun w : Word 64 => w.toNat + excess p q i) (same i%2)).trans r.ticket⟩
  by_cases eq : i = y
  · subst i
    obtain ⟨t, hstep, out⟩ := hit atNext a b hi
    refine ⟨t, .step test (.seq (.op ..) (.seq (.op ..) hstep)) (.stop ?_), out⟩
    have hc := congrArg Result.control out
    simp only [State.result] at hc
    simp [Test.holds, State.active, hc]
  · have next : i + 1 ≤ y := by omega
    obtain ⟨t, hstep, ht⟩ := miss atNext a b ((next.trans_lt hy).trans tables.fits)
      ((excess_mono p q next).trans lo)
    obtain ⟨z, tail, hz⟩ := scan_to tables hy lo hi next ht
    exact ⟨z, .step test (.seq (.op ..) (.seq (.op ..) hstep)) tail, hz⟩
termination_by y - i

private theorem recover_exec (tables : Tables m n q p) (h : Ready m s)
    (ticket : s.store.slot[2].toNat = v) (hv : v < excess p q n) :
    ∃ t, Exec Programs.Speculative.recover s t ∧
      t.result = ⟨.done "Recovered" [.ofNat 64 (select p q n v)], m.toArray, 0⟩ := by
  obtain ⟨hy, lo, hi⟩ := select_interval hv
  have r : AtRow m (s.perform (.set i%3 (.lit 0))) q p 0 v := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;>
      simp [State.perform, State.active, Op.eval, Expr.eval, Store.put, h.live, h.mem,
        h.cursor, ticket, excess]
  obtain ⟨t, run, out⟩ := scan_to tables hy lo hi (Nat.zero_le _) r
  refine ⟨_, .seq (.op ..) (.seq run (.op ..)), ?_⟩
  have hc := congrArg Result.control out
  simp only [State.result] at hc
  simpa [State.perform, State.active, hc] using out

/-- Full result, including acceptance status, unchanged tables and cursor zero. -/
def answer (m : Buffers) (q p : ℕ → ℕ) (n x u v : ℕ) : Result 64 :=
  ⟨.done (if u < p x then "Accepted" else "Recovered") [.ofNat 64 (token q p n x u v)],
    m.toArray, 0⟩

private theorem execute (tables : Tables m n q p) (h : Ready m s)
    (same : ∑ i ∈ Finset.range n, q i = ∑ i ∈ Finset.range n, p i)
    (id : s.store.slot[0].toNat = x) (decision : s.store.slot[1].toNat = u)
    (ticket : s.store.slot[2].toNat = v) (hx : x < n) (hu : u < q x)
    (hv : v < width q p n) :
    ∃ t, Exec speculative.body s t ∧ t.result = answer m q p n x u v := by
  obtain ⟨ht, slots, a, b⟩ := loaded tables h i%0 id hx
  let t := load i%0 s
  change Ready m t at ht
  have tx : t.store.slot[0].toNat = x := (congrArg BitVec.toNat (slots i%0)).trans id
  have tu : t.store.slot[1].toNat = u := (congrArg BitVec.toNat (slots i%1)).trans decision
  have tv : t.store.slot[2].toNat = v := (congrArg BitVec.toNat (slots i%2)).trans ticket
  have valid : Test.holds (.lt v%1 v%4) t = true := by
    change t.store.slot[4].toNat = q x at a
    simp [Test.holds, State.active, ht.live, Test.eval, Expr.eval, BitVec.ult_iff_lt,
      BitVec.lt_def, tu, a, hu]
  have accept : Test.holds (.lt v%1 v%5) t = true ↔ u < p x := by
    change t.store.slot[5].toNat = p x at b
    simp [Test.holds, State.active, ht.live, Test.eval, Expr.eval, BitVec.ult_iff_lt,
      BitVec.lt_def, tu, b]
  by_cases ok : u < p x
  · refine ⟨_, .seq (.op ..) (.seq (.op ..) (.yes valid (.yes (accept.mpr ok) (.op ..)))), ?_⟩
    change (t.perform (.ret "Accepted" [v%0])).result = _
    have word : BitVec.ofNat 64 x = t.store.slot[0] := by simp [← tx]
    simp [State.perform, State.active, ht.live, State.result, Op.eval, Expr.eval, ht.mem,
      ht.cursor, answer, token, ok, word]
  · rw [rejected same hx hu ok] at hv
    obtain ⟨last, recov, out⟩ := recover_exec tables ht tv hv
    refine ⟨last, .seq (.op ..) (.seq (.op ..)
      (.yes valid (.no (Bool.eq_false_iff.mpr (mt accept.mp ok)) recov))), ?_⟩
    simpa [answer, token, ok] using out

/-- The caller passes a token, a decision ticket and a recovery ticket in the
first three slots. No tape word is read by this kernel. -/
def input (m : Buffers) (x u v : ℕ) : State 64 speculativeSig :=
  { store := { mem := m, slot := #v[.ofNat 64 x, .ofNat 64 u, .ofNat 64 v, 0, 0, 0] } }

/-- Every ticket triple counted in `token_count` yields the specified token
under Kraken's call semantics when the recovery ticket range fits one word. -/
theorem compiled (tables : Tables m n q p)
    (same : ∑ i ∈ Finset.range n, q i = ∑ i ∈ Finset.range n, p i)
    (fits : width q p n ≤ 2 ^ 64) (hx : x < n) (hu : u < q x) (hv : v < width q p n) :
    Implements speculative (input m x u v) (answer m q p n x u v) := by
  obtain ⟨a, _, ha⟩ := Option.map_eq_some_iff.mp (tables.draft x hx)
  have xFits := hx.trans tables.fits
  have uFits := hu.trans (ha ▸ a.isLt : q x < 2 ^ 64)
  have vFits := hv.trans_le fits
  have init : Ready m (input m x u v) := ⟨rfl, rfl, rfl⟩
  obtain ⟨last, run, out⟩ := execute tables init same
    (Nat.mod_eq_of_lt xFits) (Nat.mod_eq_of_lt uFits) (Nat.mod_eq_of_lt vFits) hx hu hv
  rw [← out]
  exact implements_of_exec speculative (by unfold TagsFit; decide) run

open RelOL RelOL.Prob
open scoped ENNReal

/-- On uniform triples the token returned by the compiled procedure follows
the target law. The decision tag is visible to the caller but projected out
when comparing distributions. -/
theorem compiled_law (tables : Tables m n q p)
    (same : ∑ i ∈ Finset.range n, q i = ∑ i ∈ Finset.range n, p i)
    (fits : width q p n ≤ 2 ^ 64) :
    ∃ out : Ticket q p n → Fin n,
      (∀ t, Implements speculative (input m t.1 t.2.1 t.2.2)
        ⟨.done (if t.2.1.val < p t.1 then "Accepted" else "Recovered")
          [.ofNat 64 (out t)], m.toArray, 0⟩) ∧
      pushforward out (fun _ => (Fintype.card (Ticket q p n) : ℝ≥0∞)⁻¹) =
        fun y : Fin n => (p y : ℝ≥0∞) / ↑(∑ i ∈ Finset.range n, p i) := by
  exact ⟨report same, fun t => compiled tables same fits t.1.isLt t.2.1.isLt t.2.2.isLt, law same⟩

end Kuno.Speculative

/-!
## Ranked implementation

The two added arrays are fixed before sampling. The caller observes the
acceptance bit and token. Each implementation also leaves its own read-only
tables unchanged and returns a zero cursor.
-/

namespace Kuno.Speculative
open Lang Lang.Programs Lang.Programs.Tuned Compiler Logic RelOL RelOL.Prob
open scoped ENNReal

open scoped Kuno.Lang.Slots

private abbrev RankedState := State 64 rankedSig
variable {m : Buffers} {q p : ℕ → ℕ} {n x u v : ℕ}

/-- An inclusive CDF for recovery and the starting rank of each rejected row. -/
def rankedTables (m : Buffers) (q p : ℕ → ℕ) (n : ℕ) :
    Vector (Array (Word 64)) rankedSig.buffers.length :=
  #v[m[0], m[1], Array.ofFn fun i : Fin n => BitVec.ofNat 64 (excess p q (i.val + 1)),
    Array.ofFn fun i : Fin n => BitVec.ofNat 64 (excess q p i.val)]

def rankedInput (m : Buffers) (q p : ℕ → ℕ) (n x u : ℕ) : State 64 rankedSig :=
  { store := { mem := rankedTables m q p n, slot := #v[.ofNat 64 x, .ofNat 64 u, 0, 0, 0, 0, 0] } }

private theorem cdf : (rankedTables m q p n)[2] =
    Array.ofFn (fun i : Fin n => BitVec.ofNat 64 (excess p q (i.val + 1))) := rfl

private theorem starts : (rankedTables m q p n)[3] =
    Array.ofFn (fun i : Fin n => BitVec.ofNat 64 (excess q p i.val)) := rfl

theorem rankedCut (size : n < 2 ^ 64) (fit : excess p q n < 2 ^ 64)
    (hv : v < excess p q n) :
    Cut (rankedTables m q p n)[2] v (select p q n v) := by
  obtain ⟨hy, lo, hi⟩ := select_interval hv
  have length : (rankedTables m q p n)[2].size = n := by simp [cdf]
  refine ⟨length.trans_lt size, hy.le.trans_eq length.symm, ?_⟩
  intro i lt
  rw [length] at lt
  have small := (excess_mono p q (show i + 1 ≤ n from lt)).trans_lt fit
  refine ⟨.ofNat 64 (excess p q (i + 1)), by simp [cdf, lt], ?_⟩
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  constructor
  · intro test
    exact le_of_not_gt fun h => test.not_ge ((excess_mono p q h).trans lo)
  · intro h
    exact hi.trans_le (excess_mono p q (Nat.succ_le_succ h))

private def loadRanked (s : RankedState) :=
  (s.perform (.load i%4 i%0 v%0)).perform (.load i%5 i%1 v%0)

private structure RankedReady (m : Buffers) (q p : ℕ → ℕ) (n x u : ℕ) (s : RankedState) : Prop where
  live : s.store.control = .running
  mem : s.store.mem = rankedTables m q p n
  cursor : s.cursor = 0
  proposal : s.store.slot[0].toNat = x
  decision : s.store.slot[1].toNat = u
  draft : s.store.slot[4].toNat = q x
  target : s.store.slot[5].toNat = p x

private theorem load_tables (tables : Tables m n q p) (hx : x < n) (hu : u < q x) :
    RankedReady m q p n x u (loadRanked (rankedInput m q p n x u)) := by
  obtain ⟨a, ha, ea⟩ := Option.map_eq_some_iff.mp (tables.draft x hx)
  obtain ⟨b, hb, eb⟩ := Option.map_eq_some_iff.mp (tables.target x hx)
  have ul := hu.trans (ea ▸ a.isLt : q x < 2 ^ 64)
  have qrow : (rankedTables m q p n)[0] = m[0] := rfl
  have prow : (rankedTables m q p n)[1] = m[1] := rfl
  have xi : (rankedInput m q p n x u).store.slot[0].toNat = x :=
    Nat.mod_eq_of_lt (hx.trans tables.fits)
  have ui : (rankedInput m q p n x u).store.slot[1].toNat = u := Nat.mod_eq_of_lt ul
  have live : (rankedInput m q p n x u).store.control = .running := rfl
  have mem : (rankedInput m q p n x u).store.mem = rankedTables m q p n := rfl
  have zero : (rankedInput m q p n x u).cursor = 0 := rfl
  constructor <;> simp [loadRanked, State.perform, State.active, Op.eval, Expr.eval, Store.put,
    qrow, prow, xi, ui, live, mem, zero, ha, hb, ea, eb]

private theorem recover_ranked {s : RankedState} (ready : RankedReady m q p n x u s)
    (size : n < 2 ^ 64) (fit : excess p q n < 2 ^ 64) (hx : x < n) (no : ¬u < p x)
    (valid : position q p x u < excess p q n) :
    ∃ t, Exec rankedRecovery s t ∧
      t.result = ⟨.done "Recovered" [.ofNat 64 (select p q n (position q p x u))],
        (rankedTables m q p n).toArray, 0⟩ := by
  let t := (s.perform (.load i%2 i%3 v%0)).perform
    (.set i%2 (.add v%2 (.sub v%1 v%5)))
  have ge : s.store.slot[5] ≤ s.store.slot[1] := by
    rw [BitVec.le_def, ready.decision, ready.target]
    omega
  have setup : t.store.control = .running ∧ t.store.mem = rankedTables m q p n ∧
      t.cursor = 0 ∧ t.store.slot[2].toNat = position q p x u := by
    have small := valid.trans fit
    unfold position at small
    simpa [t, State.perform, State.active, ready.live, ready.mem, ready.cursor,
      Op.eval, Expr.eval, Store.put, starts, ready.proposal, hx, BitVec.toNat_sub_of_le ge,
      ready.decision, ready.target, position] using small
  obtain ⟨live, mem, cursor, ticket⟩ := setup
  have spec : Cut t.store.mem[2] (position q p x u) (select p q n (position q p x u)) := by
    rw [mem]
    exact rankedCut size fit valid
  obtain ⟨z, run, running, same, used, out⟩ :=
    Cut.execute (g := rankedSig) (a := i%2) (s := t) spec live ticket
  have lt : Test.holds (.lt v%3 (.len i%2)) z = true := by
    simpa [Test.holds, State.active, running, Test.eval, Expr.eval, BitVec.ult_iff_lt,
      BitVec.lt_def, out, same, mem, cdf] using
      (select_interval valid).1.trans_eq (Nat.mod_eq_of_lt size).symm
  refine ⟨_, .seq (.op ..) (.seq (.op ..) (.seq run (.yes lt (.op ..)))), ?_⟩
  have word := congrArg (BitVec.ofNat 64) out
  simp [State.perform, State.active, running, State.result, Op.eval, Expr.eval, same, mem,
    used, cursor, ← word]
  rfl

/-- Every legal decision terminates with the specified answer. -/
theorem ranked_exec (tables : Tables m n q p)
    (bal : ∑ i ∈ Finset.range n, q i = ∑ i ∈ Finset.range n, p i)
    (fit : excess p q n < 2 ^ 64) (d : Decision q n) :
    ∃ t, Exec rankedSpec.body (rankedInput m q p n d.1 d.2) t ∧
      t.result = ⟨.done (if d.2.val < p d.1 then "Accepted" else "Recovered")
        [.ofNat 64 (rankedReport bal d)], (rankedTables m q p n).toArray, 0⟩ := by
  let s := loadRanked (rankedInput m q p n d.1 d.2)
  have h : RankedReady m q p n d.1 d.2 s := load_tables tables d.1.isLt d.2.isLt
  have valid : Test.holds (.lt v%1 v%4) s = true := by
    simp [Test.holds, State.active, h.live, Test.eval, Expr.eval, BitVec.ult_iff_lt,
      BitVec.lt_def, h.decision, h.draft]
  have ok : Test.holds (.lt v%1 v%5) s = true ↔ d.2.val < p d.1 := by
    simp [Test.holds, State.active, h.live, Test.eval, Expr.eval, BitVec.ult_iff_lt,
      BitVec.lt_def, h.decision, h.target]
  by_cases accept : d.2.val < p d.1
  · refine ⟨_, .seq (.op ..) (.seq (.op ..) (.yes valid (.yes (ok.mpr accept) (.op ..)))), ?_⟩
    change (s.perform (.ret "Accepted" [v%0])).result = _
    have word : BitVec.ofNat 64 d.1 = s.store.slot[0] := by simp [← h.proposal]
    simp [State.perform, State.active, h.live, h.mem, h.cursor, State.result, Op.eval, Expr.eval,
      rankedReport, token, accept, word]
  · obtain ⟨last, run, out⟩ := recover_ranked h tables.fits fit d.1.isLt accept
      ((position_lt d.1.isLt d.2.isLt accept).trans_eq (balance bal))
    refine ⟨last, .seq (.op ..) (.seq (.op ..)
      (.yes valid (.no (Bool.eq_false_iff.mpr (mt ok.mp accept)) run))), ?_⟩
    simpa [rankedReport, token, accept] using out

/-- Convert a public decision and token to their machine representation. -/
def reply (memory : Array (Array (Word 64))) (r : Bool × Fin n) : Result 64 :=
  ⟨.done (if r.1 then "Accepted" else "Recovered") [.ofNat 64 r.2], memory, 0⟩

/-- Exact per-input machine results, independent of the ticket distribution. -/
theorem ranked_implementations (tables : Tables m n q p)
    (bal : ∑ i ∈ Finset.range n, q i = ∑ i ∈ Finset.range n, p i)
    (fit : excess p q n < 2 ^ 64) :
    (∀ t : Ticket q p n, Implements speculative (input m t.1 t.2.1 t.2.2)
      (reply m.toArray (independent bal t))) ∧
    (∀ d : Decision q n, Implements rankedSpec (rankedInput m q p n d.1 d.2)
      (reply (rankedTables m q p n).toArray (ranked bal d))) := by
  constructor
  · intro t
    have fits : width q p n ≤ 2 ^ 64 := by unfold width; omega
    simpa [independent, reply, report, answer] using
      compiled tables bal fits t.1.isLt t.2.1.isLt t.2.2.isLt
  · intro d
    obtain ⟨t, run, out⟩ := ranked_exec tables bal fit d
    have machine := implements_of_exec rankedSpec (by unfold TagsFit; decide) run
    rw [out] at machine
    simpa [ranked, reply] using machine

/-- Two compiled implementations with different ticket interfaces. The
prepared tables and rejected proposals are private. The public results agree
jointly, and the optimized token alone follows the target histogram. -/
theorem ranked_compiled (tables : Tables m n q p)
    (bal : ∑ i ∈ Finset.range n, q i = ∑ i ∈ Finset.range n, p i)
    (fit : excess p q n < 2 ^ 64) :
    (∀ t : Ticket q p n, Implements speculative (input m t.1 t.2.1 t.2.2)
      (reply m.toArray (independent bal t))) ∧
    (∀ d : Decision q n, Implements rankedSpec (rankedInput m q p n d.1 d.2)
      (reply (rankedTables m q p n).toArray (ranked bal d))) ∧
    pushforward (independent bal) (flat (Ticket q p n)) =
      pushforward (ranked bal) (flat (Decision q n)) ∧
    pushforward (rankedReport bal) (flat (Decision q n)) =
      fun y : Fin n => (p y : ℝ≥0∞) / ↑(∑ i ∈ Finset.range n, p i) := by
  obtain ⟨src, dst⟩ := ranked_implementations tables bal fit
  exact ⟨src, dst, (rankedProof bal).sound, rankedLaw bal⟩

end Kuno.Speculative

/-!
## Compiling the alternatives

The two independent recovery strategies use the same compiled CDF lookup.
On acceptance the caller can put zero in the unused recovery slot.
-/

namespace Kuno.Speculative
open Lang Lang.Programs Lang.Programs.Tuned Compiler Logic RelOL RelOL.Prob
open scoped Kuno.Lang.Slots

variable {m : Buffers} {q p : ℕ → ℕ} {n x u v : ℕ}
private abbrev CdfState := State 64 (preparedSig false)

def cdfTables (m : Buffers) (q p : ℕ → ℕ) (n : ℕ) :
    Vector (Array (Word 64)) (preparedSig false).buffers.length :=
  #v[m[0], m[1], (rankedTables m q p n)[2]]

def cdfInput (m : Buffers) (q p : ℕ → ℕ) (n x u v : ℕ) : CdfState :=
  { store := {
      mem := cdfTables m q p n
      slot := #v[.ofNat 64 x, .ofNat 64 u, .ofNat 64 v, 0, 0, 0, 0] } }

private def loadCdf (s : CdfState) :=
  (s.perform (.load i%4 i%0 v%0)).perform (.load i%5 i%1 v%0)

private theorem loadCdf_spec (tables : Tables m n q p) (hx : x < n) (hu : u < q x)
    (hv : v < 2 ^ 64) :
    let s := loadCdf (cdfInput m q p n x u v)
    s.store.control = .running ∧ s.store.mem = cdfTables m q p n ∧
    s.cursor = 0 ∧ s.store.slot[0].toNat = x ∧ s.store.slot[1].toNat = u ∧
    s.store.slot[2].toNat = v ∧ s.store.slot[4].toNat = q x ∧ s.store.slot[5].toNat = p x := by
  obtain ⟨a, ha, ea⟩ := Option.map_eq_some_iff.mp (tables.draft x hx)
  obtain ⟨b, hb, eb⟩ := Option.map_eq_some_iff.mp (tables.target x hx)
  have ul := hu.trans (ea ▸ a.isLt : q x < 2 ^ 64)
  have qrow : (cdfTables m q p n)[0] = m[0] := rfl
  have prow : (cdfTables m q p n)[1] = m[1] := rfl
  let s := cdfInput m q p n x u v
  have xi : s.store.slot[0].toNat = x := Nat.mod_eq_of_lt (hx.trans tables.fits)
  have ui : s.store.slot[1].toNat = u := Nat.mod_eq_of_lt ul
  have vi : s.store.slot[2].toNat = v := Nat.mod_eq_of_lt hv
  have live : s.store.control = .running := rfl
  have mem : s.store.mem = cdfTables m q p n := rfl
  have zero : s.cursor = 0 := rfl
  change (loadCdf s).store.control = _ ∧ _
  simp only [← show s = cdfInput m q p n x u v from rfl]
  simp [loadCdf, State.perform, State.active, Op.eval, Expr.eval, Store.put,
    qrow, prow, xi, ui, vi, live, mem, zero, ha, hb, ea, eb]

theorem cdf_exec (tables : Tables m n q p)
    (bal : ∑ i ∈ Finset.range n, q i = ∑ i ∈ Finset.range n, p i)
    (fit : excess p q n < 2 ^ 64) (t : Ticket q p n) :
    ∃ z, Exec (prepared false).body (cdfInput m q p n t.1 t.2.1 t.2.2) z ∧
      z.result = reply (cdfTables m q p n).toArray (independent bal t) := by
  have hv : t.2.2.val < 2 ^ 64 := t.2.2.isLt.trans_le (by unfold width; omega)
  let s := loadCdf (cdfInput m q p n t.1 t.2.1 t.2.2)
  obtain ⟨live, mem, used, x, u, v, a, b⟩ := loadCdf_spec tables t.1.isLt t.2.1.isLt hv
  change s.store.control = _ at live
  change s.store.mem = _ at mem
  change s.cursor = _ at used
  change s.store.slot[0].toNat = _ at x
  change s.store.slot[1].toNat = _ at u
  change s.store.slot[2].toNat = _ at v
  change s.store.slot[4].toNat = _ at a
  change s.store.slot[5].toNat = _ at b
  have valid : Test.holds (.lt v%1 v%4) s = true := by
    simp [Test.holds, State.active, live, Test.eval, Expr.eval, BitVec.ult_iff_lt,
      BitVec.lt_def, u, a]
  have ok : Test.holds (.lt v%1 v%5) s = true ↔ t.2.1.val < p t.1 := by
    simp [Test.holds, State.active, live, Test.eval, Expr.eval, BitVec.ult_iff_lt,
      BitVec.lt_def, u, b]
  by_cases accept : t.2.1.val < p t.1
  · refine ⟨_, .seq (.op ..) (.seq (.op ..) (.yes valid (.yes (ok.mpr accept) (.op ..)))), ?_⟩
    change (s.perform (.ret "Accepted" [v%0])).result = _
    have word : BitVec.ofNat 64 t.1 = s.store.slot[0] := by simp [← x]
    simp [State.perform, State.active, live, mem, used, State.result, Op.eval, Expr.eval,
      reply, independent, report, token, accept, word]
  · have inRange : t.2.2.val < excess p q n := by
      rw [← rejected bal t.1.isLt t.2.1.isLt accept]
      exact t.2.2.isLt
    have spec : Cut s.store.mem[2] t.2.2 (select p q n t.2.2) := by
      rw [mem]
      exact rankedCut (m := m) tables.fits fit inRange
    obtain ⟨z, run, running, same, cursor, out⟩ :=
      Cut.execute (g := preparedSig false) (a := i%2) (s := s) spec live v
    have len : (cdfTables m q p n)[2].size = n := by
      change (Array.ofFn (fun i : Fin n => BitVec.ofNat 64 (excess p q (i.val + 1)))).size = _
      simp
    have lt : Test.holds (.lt v%3 (.len i%2)) z = true := by
      simpa [Test.holds, State.active, running, Test.eval, Expr.eval, BitVec.ult_iff_lt,
        BitVec.lt_def, out, same, mem, len] using
        (select_interval inRange).1.trans_eq (Nat.mod_eq_of_lt tables.fits).symm
    refine ⟨_, .seq (.op ..) (.seq (.op ..) (.yes valid
      (.no (Bool.eq_false_iff.mpr (mt ok.mp accept)) (.seq run (.yes lt (.op ..)))))), ?_⟩
    have word := congrArg (BitVec.ofNat 64) out
    simp [State.perform, State.active, running, State.result, Op.eval, Expr.eval, same, mem,
      cursor, used, ← word, reply, independent, report, token, accept]
    rfl

theorem recovery_compiled (tables : Tables m n q p)
    (bal : ∑ i ∈ Finset.range n, q i = ∑ i ∈ Finset.range n, p i)
    (fit : excess p q n < 2 ^ 64) :
    (∀ t : Ticket q p n, Implements (prepared false) (cdfInput m q p n t.1 t.2.1 t.2.2)
      (reply (cdfTables m q p n).toArray (independent bal t))) ∧
    (∀ d : Decision q n, Implements rankedSpec (rankedInput m q p n d.1 d.2)
      (reply (rankedTables m q p n).toArray (ranked bal d))) ∧
    let delayed := Weight.bind (flat (Fin (total q n)))
      (fun r => delayedStep bal (draftRanks q n r))
    delayed = pushforward (independent bal ∘ packedRank q p n) (flat _) ∧
    delayed = pushforward (ranked bal ∘ draftRanks q n) (flat _) := by
  refine ⟨fun t => ?_, (ranked_compiled tables bal fit).2.1, recovery bal⟩
  obtain ⟨z, run, out⟩ := cdf_exec tables bal fit t
  rw [← out]
  exact implements_of_exec (prepared false) (by unfold TagsFit; decide) run

end Kuno.Speculative
