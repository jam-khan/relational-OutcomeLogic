import Kuno.Lang.Subset.BitmapLoop
import Kuno.Logic.Subset.Refill
import Kuno.Schedule.Law

/-! Known-size sampling without replacement. Only order and consumption
are hidden by the unlimited-refill observation. Each individual call still
specifies the exact partial array and cursor. -/

namespace Kuno.Subset
open Lang RelOL RelOL.Prob Compiler Schedule

variable {n : ℕ} {b : Data}

private theorem tags : TagsFit sig := by unfold TagsFit; decide

private theorem projected {e : Entry 64 sig} {buf : Data} (f : Bool)
    (fit : n < M) (le : b.length ≤ n) (view : Result 64 → Result 64)
    (live : ∀ r, (view r).control = r.control)
    (run : ∀ xs, ∃ t, Exec e.body { store := input n buf, tape := xs } t ∧
      view t.result = answer f n b xs) :
    pushforward (fun r => observe (view r)) (freshLaw e.body (input n buf)) =
      pushforward (complete n) (uniformSet n b.length) := by
  rw [fresh_observed _ rfl _ (fun y => y.1.needs) (fun r => by simp [observe, live]) 0,
    ← limit f fit le]
  apply iSup_congr
  intro k
  rw [max_eq_right (Nat.zero_le k), bind_pushforward, finiteLaw, Weight.bind_assoc,
    bind_pushforward]
  apply congrArg (Weight.bind _)
  funext xs
  obtain ⟨t, h, eq⟩ := run xs
  rw [h.tape_sem, pushforward_pure, Weight.pure_bind, eq]
  rfl

theorem fresh (f : Bool) (fit : n < M) (le : b.length ≤ n) :
    pushforward observe (freshLaw (kernel f).body (input n b)) =
      pushforward (complete n) (uniformSet n b.length) :=
  projected (e := kernel f) f fit le id (fun _ => rfl) (execute f fit le)

/-- Substitution for a client observing the final unordered sample. -/
theorem replacement (fit : n < M) (le : b.length ≤ n) :
    pushforward observe (freshLaw Lang.Programs.Transfer.reservoir.body (input n b)) =
      pushforward observe (freshLaw floyd.body (input n b)) :=
  (fresh false fit le).trans (fresh true fit le).symm

/-- A scratch schedule must return the exact status, array and cursor
on each finite tape, including after partial writes. -/
def Returns {entry : Entry 64 sig} (artifact : Artifact entry) (n : ℕ) (b : Data)
    (xs : Tape 64) (r : Result 64) : Prop :=
  ∃ t, Exec entry.body { store := input n b, tape := xs } t ∧ t.result = r ∧
    ∀ (name : String) [Kraken.WellFormedLayout (artifact.scratchCode name)]
      (e : Env sig), Input e entry { store := input n b, tape := xs } →
      CallSpec (artifact.scratchCode name) (some name) e.ra (fun m => m = e.entry)
        (fun _ m => Final e t m true ∧ decode e m = some r)
        (by simp [Artifact.scratchCode, compileWith, Kraken.Program.labels, mark])

/-- Lift an exact source execution to its scheduled, decoded return on this tape. -/
theorem machine {entry : Entry 64 sig} (a : Artifact entry) {xs : Tape 64} {r : Result 64}
    (h : ∃ t, Exec entry.body { store := input n b, tape := xs } t ∧ t.result = r) :
    Returns a n b xs r := by
  obtain ⟨t,run,eq⟩ := h
  refine ⟨t,run,eq,?_⟩
  rw [← eq]
  exact fun name _ _ init => a.scratch_correct name tags init run

theorem compiled {f : Bool} (a : Artifact (kernel f)) (fit : n < M) (le : b.length ≤ n) :
    (∀ xs, Returns a n b xs (answer f n b xs)) ∧
    (⨆ k, Weight.bind (pushforward (answer f n b) (iid (uniform M) k))
      (fun r => delivered (observe r))) = pushforward (complete n) (uniformSet n b.length) :=
  ⟨fun xs => machine a (execute f fit le xs), limit f fit le⟩

theorem invalid_compiled {f : Bool} (a : Artifact (kernel f)) (fit : n < M)
    (len : b.length < M) (lt : n < b.length) (xs : Tape 64) :
    Returns a n b xs ⟨.done "Invalid" [], #[b.toArray], 0⟩ :=
  machine a (invalid f fit len lt xs)

/-- To sample nearly all positions, sample the omissions and complement.
The client may enumerate the result in sorted order. -/
theorem complement (fit : n < M) (le : b.length ≤ n) :
    pushforward (fun r => excluded n (observe r).2)
      (freshLaw floyd.body (input n b)) = uniformSet n (n-b.length) := by
  have eq := congrArg (pushforward (fun e : Exit => excluded n e.2)) (fresh true fit le)
  rw [pushforward_pushforward, pushforward_pushforward] at eq
  exact eq.trans (complementLaw le)

namespace Bits

/-- Any client that computes its result from the final set, including
an integer count of correct predictions, can use bitmap Floyd. -/
theorem client {α : Type} (p : Params n b) (use : Finset ℕ → α) :
    pushforward (fun r => use (observe r).2)
      (freshLaw Lang.Programs.Transfer.reservoir.body (input n b)) =
    pushforward (fun r => use (observe (visible b.length r)).2)
      (freshLaw floydBits.body (input n (buffer n b))) := by
  have law := projected (e := floydBits) true p.fit p.le (visible b.length)
    (fun _ => rfl) (execute p)
  have eq := congrArg (pushforward (fun x : Exit => use x.2))
    ((fresh false p.fit p.le).trans law.symm)
  rw [pushforward_pushforward, pushforward_pushforward] at eq
  exact eq

theorem invalid_compiled (a : Artifact floydBits) (fit : n < M)
    (room : b.length + (64 + (n / 64 + 1)) < M) (lt : n < b.length) (xs : Tape 64) :
    Returns a n (buffer n b) xs ⟨.done "Invalid" [], #[(buffer n b).toArray], 0⟩ :=
  machine a (reject fit room lt xs)

/-- An independent choice of scratch schedule is allowed for the bitmap.
The decoded result retains the same public prefix, tag, fields and cursor
as linear Floyd, even when the tape ends part way through. -/
theorem compiled (a : Artifact floydBits) (p : Params n b) :
    (∀ xs, ∃ r, Returns a n (buffer n b) xs r ∧ visible b.length r = answer true n b xs) ∧
    (⨆ k, Weight.bind (pushforward (answer true n b) (iid (uniform M) k))
      (fun r => delivered (observe r))) = pushforward (complete n) (uniformSet n b.length) := by
  refine ⟨?_, limit true p.fit p.le⟩
  intro xs
  obtain ⟨t,run,eq⟩ := execute p xs
  exact ⟨t.result, machine a ⟨t,run,rfl⟩, eq⟩

end Bits
end Kuno.Subset
