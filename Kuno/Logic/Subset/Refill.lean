import Kuno.Logic.Subset.Rows
import Kuno.Logic.Bounded

/-! Lift the set laws to unbounded independent 64-bit refill. The
observation retains status and projects only the order of the array away. -/

namespace Kuno.Subset
open RelOL RelOL.Prob Logic Lang
noncomputable section

abbrev Exit := Control 64 × Finset ℕ

def observe (r : Result 64) : Exit :=
  (r.control, ((r.memory[0]?.getD #[]).toList.map BitVec.toNat).toFinset)

def complete (n : ℕ) (a : Finset ℕ) : Exit := (.done "Sample" [word n], a)

def delivered (y : Exit) : Weight Exit :=
  if y.1.needs then 0 else Weight.pure y

private def completed (n : ℕ) (b : Data) (s : Stage) : Weight Exit :=
  if s.i < n then 0 else Weight.pure (observe (reply n b s 0))

def segment (f : Bool) (n : ℕ) (b : Data) (s : Stage) (k : ℕ) : Weight Exit :=
  Weight.bind (iid (uniform M) k) fun xs => completed n b (feed f n s xs).1

def finish (f : Bool) (n : ℕ) (b : Data) (s : Stage) := ⨆ k, segment f n b s k

variable {s : Stage} {f : Bool} {n : ℕ} {b : Data}

private theorem closed (done : n ≤ s.i) (k : ℕ) :
    segment f n b s k = completed n b s := by
  simp only [segment, stopped f n s _ done]
  exact Weight.bind_const_of_isProbability _ (iid_probability (uniform_prob (by decide)) _) _

private theorem next (lt : s.i < n) (k : ℕ) :
    segment f n b s (k+1) = Weight.bind (uniform M) fun x => segment f n b (step f s x) k := by
  rw [segment, iid, Weight.bind_assoc]
  simp only [bind_pushforward, feed, ite_eq_left lt, segment]

private theorem mono (f : Bool) (n : ℕ) (b : Data) (s : Stage) : Monotone (segment f n b s) := by
  apply monotone_nat_of_le_succ
  intro k
  induction k generalizing s with
  | zero =>
    by_cases h : s.i < n
    · simp [segment, iid, feed, completed, h]
    · rw [closed (not_lt.mp h), closed (not_lt.mp h)]
  | succ k ih =>
    by_cases h : s.i < n
    · rw [next h, next h]
      exact Weight.bind_mono le_rfl (fun x => ih _)
    · rw [closed (not_lt.mp h), closed (not_lt.mp h)]

private theorem draw (fit : n < M) (lt : s.i < n) :
    finish f n b s = Weight.bind (flat (Fin (s.i + 1))) fun j =>
      finish f n b (update f s j) := by
  let go := fun x : Option ℕ => x.elim s (update f s)
  apply retry_limit (Nat.succ_pos s.i) (lt.trans fit) (segment f n b) (mono f n b) go
  · intro k
    apply (iid_probability (uniform_prob (by decide : 0 < M)) k).isSubprob.bind
    intro xs
    unfold completed
    split
    · exact Weight.isSubprob_zero
    · exact (Weight.isProbability_pure _).isSubprob
  · intro k
    change segment f n b s (k+1) = _
    rw [next (s := s) lt, first, bind_pushforward]
    congr 1
    funext x
    simp only [step, go]
    split <;> rename_i h <;> rw [h] <;> rfl

private theorem final (fit : n < M) (ok : Valid s) (sz : Sized f n b.length s) (eq : s.i = n) :
    finish f n b s = Weight.pure (complete n s.a.toFinset) := by
  have len : s.a.length = b.length := by simpa [eq] using sz.quota
  have same : (s.a.map word).map BitVec.toNat = s.a := by
    rw [List.map_map]
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro x hx
    exact Nat.mod_eq_of_lt ((ok.small x hx).trans (eq ▸ fit : s.i < M))
  simp [finish, closed (le_of_eq eq.symm), completed, eq, complete, observe, reply, pack,
    len, same]

private theorem realize (laws : Laws) {s : Stage} (fit : n < M) (ok : Valid s)
    (sz : Sized f n b.length s) :
    finish f n b s = pushforward (complete n) (ideal f s.i (n-s.i) s.a.toFinset) := by
  by_cases lt : s.i < n
  · have rem : n - s.i = n - (s.i+1) + 1 := by omega
    rw [draw fit lt, rem, ideal, pushforward_bind]
    let h := fun a => pushforward (complete n) (ideal f (s.i+1) (n-(s.i+1)) a)
    have matchRow := congrArg (fun μ => Weight.bind μ h) (laws.rows ok f)
    simp only [bind_pushforward] at matchRow
    refine Eq.trans ?_ matchRow
    apply congrArg (Weight.bind _)
    funext j
    exact realize laws fit (ok.next f j.isLt) (sz.next lt j)
  · have eq := le_antisymm sz.le (not_lt.mp lt)
    rw [final fit ok sz eq, eq, Nat.sub_self, ideal, pushforward_pure]
termination_by n - s.i
decreasing_by simp [update]; omega

/-- Average the exact finite answers, discarding requests only at the
limit. There is no conditioning on success on a short tape. -/
theorem Laws.limit (laws : Laws) (f : Bool) (fit : n < M) (le : b.length ≤ n) :
    (⨆ k, Weight.bind (pushforward (answer f n b) (iid (uniform M) k))
      (fun r => delivered (observe r))) = pushforward (complete n) (uniformSet n b.length) := by
  have law := realize laws fit (init_valid f n b.length) (init_sized f le) (b := b)
  rw [← laws.ideal_uniform f le, ← law, finish]
  apply iSup_congr
  intro k
  rw [bind_pushforward, segment]
  apply congrArg (Weight.bind _)
  funext xs
  simp only [answer, delivered, observe, reply, completed]
  split <;> simp [Control.needs]

/-- The completed set is uniform under independent refill. -/
theorem limit (f : Bool) (fit : n < M) (le : b.length ≤ n) :
    (⨆ k, Weight.bind (pushforward (answer f n b) (iid (uniform M) k))
      (fun r => delivered (observe r))) = pushforward (complete n) (uniformSet n b.length) :=
  ticketLaws.limit f fit le

end
end Kuno.Subset
