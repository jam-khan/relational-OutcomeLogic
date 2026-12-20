import Kuno.Schedule.Program
import Kuno.Compiler.Law
import Kuno.Logic.ModMul

/-! A law rewrite is allowed only at an entry boundary with a declared
observation. Exact schedules can follow it without changing the observation. -/

namespace Kuno.Schedule
open Lang Lang.Programs RelOL RelOL.Prob
open scoped ENNReal

variable {g : Shape} {f : Entry 64 g} {β : Type}

theorem Same.tape {a b : Code g} (eq : Same a b) (s : State 64 g) :
    sem (interpret .tape a) s = sem (interpret .tape b) s := by
  by_cases run : ∃ t, Exec a s t
  · obtain ⟨t, r⟩ := run
    rw [r.tape_sem, ((eq s t).mp r).tape_sem]
  · rw [tape_diverges run, tape_diverges (c := b) (s := s)]
    exact fun ⟨t, r⟩ => run ⟨t, (eq s t).mpr r⟩

theorem Same.finite {a b : Code g} (eq : Same a b) (s : Store 64 g) (k : ℕ) :
    finiteLaw a s k = finiteLaw b s k := by
  unfold finiteLaw
  exact Weight.bind_congr_on_support _ fun _ _ => congrArg (pushforward State.result) (eq.tape _)

/-- Exact schedules also preserve fresh draws and all cursor costs. -/
theorem Same.supply {a b : Code g} (eq : Same a b) (s : Store 64 g) (u : Supply 64) :
    u.law a s = u.law b s := by
  have replay (xs : Tape 64) :
      Supply.law a s (.replay xs) = Supply.law b s (.replay xs) :=
    congrArg (pushforward State.result) (eq.tape { store := s, tape := xs })
  by_cases live : s.control.needs = false
  · exact u.eq_of_replay live replay
  cases u with
  | replay xs => exact replay xs
  | finite k => exact eq.finite s k
  | fresh =>
    have stop : ({ store := s } : State 64 g).active = false := by
      cases h : s.control <;> simp [h, Control.needs, State.active] at live ⊢
    simp only [Supply.law, freshLaw, sem_stopped .fresh _ _ stop]

/-- After a probabilistic change, scheduling preserves its expected savings. -/
theorem Artifact.preserves {I : Contract 64 g β} {src : Code g} {n : ℝ≥0∞}
    (a : Artifact f) (proof : Logic.Improves I src f.body n) :
    Logic.Improves I src a.entry.body n where
  same s u ok := by rw [← a.same.supply]; exact proof.same s u ok
  total := proof.total
  finite := proof.finite
  bound s u ok := by rw [← a.same.supply]; exact proof.bound s u ok

/-- A scheduled implementation preserves the public law and the expected
word saving. The charge is the cursor decoded from the machine answer. -/
theorem Artifact.compiledImprovement {I : Contract 64 g β} {src : Code g} {n : ℝ≥0∞}
    (a : Artifact f) (proof : Logic.Improves I src f.body n)
    (s : Store 64 g) (k : ℕ) (ok : I.allowed s (.finite k))
    (fit : Compiler.TagsFit g) (out : Tape 64 → Result 64)
    (total : ∀ xs, ∃ t, Exec f.body { store := s, tape := xs } t ∧ t.result = out xs) :
    let answers := pushforward out (iid (uniform (2 ^ 64)) k)
    pushforward I.observe (finiteLaw src s k) = pushforward I.observe answers ∧
    exitWords answers + n ≤ exitWords (finiteLaw src s k) ∧
    ∀ xs, Compiler.Implements a.entry { store := s, tape := xs } (out xs) := by
  obtain ⟨laws, runs⟩ := Compiler.finite_correct a.entry fit s out fun xs => by
    obtain ⟨t, run, eq⟩ := total xs
    exact ⟨t, (a.same _ _).mp run, eq⟩
  have kept := a.preserves proof
  dsimp only
  rw [← laws k]
  exact ⟨kept.same s (.finite k) ok, kept.bound s (.finite k) ok, runs⟩

/-- The caller chooses what is public and the admissible input distribution.
The optimized entry can have a different cursor or private store. -/
structure Rule (source : Entry 64 g) (observe : Result 64 → β)
    (allowed : Store 64 g → ℕ → Prop) where
  target : Entry 64 g
  law : ∀ s k, allowed s k → pushforward observe (finiteLaw source.body s k) =
    pushforward observe (finiteLaw target.body s k)

variable {obs : Result 64 → β} {allowed : Store 64 g → ℕ → Prop}

/-- Export the finite part of an observation contract with its input conditions. -/
def Rule.ofEquivalent (source target : Entry 64 g) {I : Contract 64 g β}
    (law : I.Equivalent source.body target.body) :
    Rule source I.observe (fun s k => I.allowed s (.finite k)) where
  target := target
  law s k ok := law s (.finite k) ok

/-- A pRelOL derivation supplies the same input to the scheduler. -/
def Rule.ofProof (source target : Entry 64 g) {I : Contract 64 g β}
    (proof : Logic.Proves I source.body target.body) :
    Rule source I.observe (fun s k => I.allowed s (.finite k)) :=
  Rule.ofEquivalent source target proof.sound

/-- View the result through a further public projection. -/
def Rule.map {γ : Type} (r : Rule f obs allowed) (view : β → γ) :
    Rule f (view ∘ obs) allowed where
  target := r.target
  law s k ok := by
    have e := congrArg (pushforward view) (r.law s k ok)
    rw [pushforward_pushforward, pushforward_pushforward] at e
    exact e

/-- Extend a finite-buffer rewrite to a contract for adaptive callers.
Detecting requests allows passage to the fresh-input limit. -/
theorem Rule.equivalent (r : Rule f obs allowed) (needs : β → Bool)
    (detect : ∀ x, needs (obs x) = x.control.needs) :
    (Contract.buffered obs allowed).Equivalent f.body r.target.body := by
  intro s u ok
  cases u with
  | replay => exact False.elim ok
  | finite k => exact r.law s k ok
  | fresh =>
    obtain ⟨live, start, valid⟩ := ok
    exact fresh_of_finite live obs needs detect start fun k hk => r.law s k (valid k hk)

/-- Chain two law rewrites only under the same observation and input contract. -/
def Rule.follow (r : Rule f obs allowed) (next : Rule r.target obs allowed) :
    Rule f obs allowed where
  target := next.target
  law s k ok := (r.law s k ok).trans (next.law s k ok)

/-- Exact compilation choices can be made after sampling decisions. -/
def Rule.schedule (r : Rule f obs allowed) (a : Artifact r.target) : Rule f obs allowed where
  target := a.entry
  law := fun s k ok => by rw [r.law s k ok, a.same.finite]

/-- At every representable tape, the selected code implements the optimized
answer. The law of those answers agrees after the authorized projection. -/
theorem Rule.compiled (r : Rule f obs allowed) (s : Store 64 g) (k : ℕ) (ok : allowed s k)
    (fit : Compiler.TagsFit g) (out : Tape 64 → Result 64)
    (total : ∀ xs, ∃ t, Exec r.target.body { store := s, tape := xs } t ∧ t.result = out xs) :
    pushforward obs (finiteLaw f.body s k) =
      pushforward (obs ∘ out) (iid (uniform (2 ^ 64)) k) ∧
    ∀ xs, Compiler.Implements r.target { store := s, tape := xs } (out xs) := by
  obtain ⟨laws, runs⟩ := Compiler.finite_correct r.target fit s out total
  refine ⟨?_, runs⟩
  rw [r.law _ _ ok, laws, pushforward_pushforward]
  rfl

open Compiler in
/-- Combine a sampling rule with a scheduled scratch-frame implementation.
The projected law is the source law. The machine returns the entire optimized
answer on each tape, including the optimized cursor and checkpoint fields. -/
theorem Rule.compiledScratch (r : Rule f obs allowed) (a : Artifact r.target)
    (s : Store 64 g) (k : ℕ) (ok : allowed s k) (fit : TagsFit g) (out : Tape 64 → Result 64)
    (total : ∀ xs, ∃ t, Exec r.target.body { store := s, tape := xs } t ∧ t.result = out xs) :
    pushforward obs (finiteLaw f.body s k) =
      pushforward (obs ∘ out) (iid (uniform (2 ^ 64)) k) ∧
    ∀ xs, ∃ t, Exec r.target.body { store := s, tape := xs } t ∧ t.result = out xs ∧
      ∀ (name : String) [Kraken.WellFormedLayout (a.scratchCode name)]
        (e : Env g), Input e r.target { store := s, tape := xs } →
        CallSpec (a.scratchCode name) (some name) e.ra (fun m => m = e.entry)
          (fun _ m => Final e t m true ∧ decode e m = some (out xs))
          (by simp [Artifact.scratchCode, compileWith, Kraken.Program.labels, mark]) := by
  refine ⟨(r.compiled s k ok fit out total).1, fun xs => ?_⟩
  obtain ⟨t, run, eq⟩ := total xs
  refine ⟨t, run, eq, ?_⟩
  rw [← eq]
  exact fun name _ _ init => a.scratch_correct name fit init run

/-- Swap the bounded-integer trial under iid input at any capacity. -/
def modMultiply : Rule (Programs.mod 64) id (fun s _ => Logic.ModMul.Valid s) :=
  Rule.ofProof (Programs.mod 64) (Programs.mul 64) Logic.ModMul.proof

/-- For every scheduled multiply-high entry, its exact machine answers
have the original modulo entry's joint law at every iid tape length. -/
theorem modMultiply_compiled (a : Artifact (Programs.mul 64))
    (s : Store 64 drawSig) (h : Logic.ModMul.Valid s) :
    ∃ out : Tape 64 → Result 64,
      (∀ k, finiteLaw (Programs.mod 64).body s k =
        pushforward out (iid (uniform (2 ^ 64)) k)) ∧
      ∀ xs, Compiler.Implements a.entry { store := s, tape := xs } (out xs) := by
  choose t run using fun xs => Logic.ModMul.target_total (w := 64) { store := s, tape := xs }
  let out := fun xs => (t xs).result
  have fit : Compiler.TagsFit drawSig := by unfold Compiler.TagsFit; decide
  have cert (k : ℕ) := (modMultiply.schedule a).compiled s k h fit out
    (fun xs => ⟨_, (a.same _ _).mp (run xs), rfl⟩)
  refine ⟨out, fun k => ?_, (cert 0).2⟩
  simpa only [pushforward, id_eq, Function.comp_apply, Weight.bind_pure] using (cert k).1

/-- This particular division elimination even preserves the observable cursor. -/
def rankDivision : Rule (rank 64) id (fun s _ => Pair.Valid s) :=
  Rule.ofEquivalent (rank 64) (fused 64) (I := ⟨fun s _ => Pair.Valid s, id⟩)
    fun s u ok => congrArg (pushforward id) (Pair.law_rank_fused s ok u)

end Kuno.Schedule
