import Kuno.Lang.ShuffleLoop
import Kuno.Logic.Shuffle
import Kuno.Schedule.Law

/-! The permutation law and the finite checkpoint contract of the same
decoded machine answers. Scratch schedules may overwrite private cells. -/

namespace Kuno.Shuffle
open Lang Lang.Programs RelOL RelOL.Prob Compiler Schedule

variable {s : Stage} {a : Rows}

private theorem tags : TagsFit gccShuffleSig := by unfold TagsFit; decide

/-- Division and paired multiplication agree even on exhausted calls and
arbitrary resume positions. The two compiled layouts can be chosen independently. -/
theorem replay (fit : s.a.size < M) (idx : s.i < M) (xs : Tape 64) :
    Implements gccShuffle { store := input s, tape := xs } (answer s xs) ∧
    Implements Tuned.mulShuffle { store := input s, tape := xs } (answer s xs) := by
  have impl (fast : Bool) :=
    (finite_correct (entry fast) tags (input s) (answer s) (execute fast fit idx)).2 xs
  exact ⟨impl false, impl true⟩

/-- Observe the exit tag and array. The fresh client does not see cursor
values or requests between chunks. -/
def observe (r : Result 64) := (r.control, r.memory)

def complete (a : Rows) : Control 64 × Array Rows := (.done "Complete" [], #[a])

/-- The actual pRelOL interpretation with independent refill has no residual
mass on faults or requests. -/
theorem fresh (duo fast : Bool) (fit : a.size < M) :
    pushforward observe (freshLaw (kernel duo fast).body (input ⟨1,a⟩)) =
      pushforward complete (uniformRows a) := by
  rw [fresh_observed _ rfl observe (fun y => y.1.needs) (fun _ => rfl) 0,
    ← uniform_finish duo a fit, finish, pushforward_iSup _ _ (segment_mono _ _)]
  apply iSup_congr
  intro k
  rw [max_eq_right (Nat.zero_le k), finiteLaw_of_exec _ _ k _
    (runs duo fast (s := ⟨1,a⟩) fit (by change 1 < M; decide)), pushforward_pushforward,
    bind_pushforward, segment, pushforward_bind]
  apply congrArg (Weight.bind _)
  funext xs
  simp only [observe, outcome, reply, completed]
  split <;> simp [Control.needs, complete]

/-- Supply actual decoded returns to the caller. Only the unlimited-refill
limit discards suspended calls, never an individual machine specification. -/
noncomputable def delivered (r : Result 64) : Weight Rows :=
  if r.control.needs then 0 else Weight.pure (r.memory[0]?.getD #[])

/-- The caller sees the exact checkpoint, cursor and memory even on a
partial call. The schedule can change between calls. -/
def Returns {duo fast : Bool} (artifact : Artifact (kernel duo fast)) (s : Stage)
    (xs : Tape 64) : Prop :=
  ∃ t, Exec (kernel duo fast).body { store := input s, tape := xs } t ∧
      t.result = outcome duo s xs ∧
      ∀ (name : String) [Kraken.WellFormedLayout (artifact.scratchCode name)]
        (e : Env gccShuffleSig), Input e (kernel duo fast) { store := input s, tape := xs } →
        CallSpec (artifact.scratchCode name) (some name) e.ra (fun m => m = e.entry)
          (fun _ m => Final e t m true ∧ decode e m = some (outcome duo s xs))
          (by simp [Artifact.scratchCode, compileWith, Kraken.Program.labels, mark])

theorem machine {duo fast : Bool} (artifact : Artifact (kernel duo fast)) (fit : s.a.size < M)
    (idx : s.i < M) (xs : Tape 64) : Returns artifact s xs := by
  obtain ⟨t,run,eq⟩ := runs duo fast fit idx xs
  refine ⟨t,run,eq,?_⟩
  rw [← eq]
  exact fun name _ _ init => artifact.scratch_correct name tags init run

/-- Connecting decoded checkpoints to the refill process is independent
of the argument for the final permutation distribution. -/
theorem limit (duo : Bool) (a : Rows) :
    (⨆ k, Weight.bind (pushforward (outcome duo ⟨1,a⟩) (iid (uniform M) k)) delivered) =
      finish duo ⟨1,a⟩ := by
  apply iSup_congr
  intro k
  rw [bind_pushforward, segment]
  apply congrArg (Weight.bind _)
  funext xs
  simp only [outcome, delivered, reply, completed]
  split <;> simp [Control.needs]

/-- Each decoded return implements the finite-tape specification. The
completed answers on increasingly long independent tapes give a uniform
permutation of the original positions. -/
theorem compiled {duo fast : Bool} (artifact : Artifact (kernel duo fast)) (fit : a.size < M) :
    (∀ xs, Returns artifact ⟨1,a⟩ xs) ∧
    (⨆ k, Weight.bind (pushforward (outcome duo ⟨1,a⟩) (iid (uniform M) k)) delivered) =
      uniformRows a := by
  refine ⟨machine artifact fit (by change 1 < M; decide), ?_⟩
  exact (limit duo a).trans (uniform_finish duo a fit)

end Kuno.Shuffle
