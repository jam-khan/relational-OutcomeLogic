import Kuno.Logic.Compression
import Kuno.Speculative

/-!
# Speculative recovery by ranking rejected decisions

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
