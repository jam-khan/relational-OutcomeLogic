import Kuno.Sampling.Schedule
import Kuno.Schedule

/-!
# Compiling a sampler with two checked schedules

The sampling script preserves the joint law of control and memory on fresh
input. The word script preserves each execution of the resulting entry.
A caller chooses the exhaustion policy and whether private cells are scratch.
The machine theorem uses the selected code, including any scratch pruning.
-/

namespace Kuno.Sampling
open Lang RelOL
open RelOL.Prob hiding Cmd
open Lowering
open Kraken (WellFormedLayout)

variable {g : Shape} {p : Program 64 g} {extra : Option String} {scratch : Bool}

/-- Options shared by automatic recipes and manually completed source plans. -/
structure Backend where
  fallback : Option String := none
  machine : Kuno.Schedule.Script := []
  scratch : Bool := false

/-- The two scripts have separate cursor namespaces. Machine selectors
refer to the lowered, already optimized program. -/
structure Recipe (g : Shape) extends Backend where
  sampling : Schedule.Script g := []

/-- The chosen sampler and the exact word schedule are linked by a checked
lowering. The original workspace for the word schedule is this lowered entry. -/
structure Artifact (p : Program 64 g) (extra : Option String) (scratch : Bool) where
  sampling : Schedule.Plan p
  lowered : Entry 64 (frame g extra)
  emitted : sampling.target.lower? extra = some lowered
  backend : Kuno.Schedule.Artifact lowered
  tags : Compiler.TagsFit (frame g extra)

/-- Compile a source plan after discharging its side conditions. -/
def Schedule.Plan.build (plan : Schedule.Plan p) (opts : Backend) :
    Except String (Artifact p opts.fallback opts.scratch) := do
  match h : plan.target.lower? opts.fallback with
  | none =>
    if (Lowering.emit opts.fallback plan.target.body).isNone then
      throw "lowering: an open draw needs a fallback exit"
    throw "lowering: generated entry failed validation, check the fallback tag"
  | some entry =>
    let ⟨tags⟩ ← Schedule.Rule.check
      (5 + g.results.length + (frame g opts.fallback).requests.length ≤ 2^64)
      "lowering: too many exit tags for the ABI"
    unless opts.scratch do
      for cmd in opts.machine, i in [:opts.machine.length] do
        match cmd with
        | .color _ | .trim => throw s!"machine step {i}: {repr cmd} requires the scratch contract"
        | _ => pure ()
    let backend ← (Kuno.Schedule.run entry opts.machine).mapError fun msg => s!"machine: {msg}"
    return ⟨plan, entry, h, backend, tags⟩

private def diagnose (p : Program 64 g) (script : Schedule.Script g) (msg : String) : String :=
  Id.run do
    let mut s := Schedule.Session.start p
    for cmd in script, i in [:script.length] do
      match s.step cmd with
      | .error e => return s!"sampling step {i}: {e}"
      | .ok next =>
        if !next.goals.isEmpty then
          return s!"sampling step {i}: {next.goals.length} open goal(s), use prepare and finish"
        s := next
    return s!"sampling: {msg}"

/-- Run both schedules, reporting the failing stage and step. An unresolved
mathematical obligation stops the build before any code can be exported. -/
def Recipe.run (r : Recipe g) (p : Program 64 g) :
    Except String (Artifact p r.fallback r.scratch) := do
  let plan ← (Schedule.checked p r.sampling).mapError (diagnose p r.sampling)
  plan.build r.toBackend

/-! ## Data-only recipes

A tool may choose scripts and parameters. The host supplies the sampler,
its typed names and any additional proved rules. No proof text is parsed.
-/

namespace Recipe
open Lean (Json)

private def index (s : String) : Except String Nat := do
  let some n := s.toNat? | throw s!"expected a natural number, got '{s}'"
  return n

private def resolve {n : Nat} (table : List (String × Fin n)) (s : String) :
    Except String (Fin n) := do
  if let some i := table.lookup s then return i
  if let some i := s.toNat? then
    if h : i < n then return ⟨i, h⟩
  throw s!"unknown slot or buffer '{s}'"

private def find (names : Names g) (key : String) (args : List String) :
    Except String (Schedule.Command g) := do
  let atIndex := fun (sel : Schedule.Selector g) (rest : List String) => do
    match rest with
    | [] => return Schedule.Command.find key sel
    | [n] => return Schedule.Command.find key sel (some (← index n))
    | _ => throw "expected at most one occurrence"
  match args with
  | "draw" :: x :: tail => atIndex (.draw (← resolve names.slots x)) tail
  | "assign" :: x :: tail => atIndex (.assign (← resolve names.slots x)) tail
  | "store" :: x :: tail => atIndex (.store (← resolve names.buffers x)) tail
  | "exit" :: tag :: tail => atIndex (.exit tag) tail
  | "branch" :: tail => atIndex .branch tail
  | "loop" :: tail => atIndex .loop tail
  | _ => throw s!"unknown selector or missing argument {args}"

private def parse (names : Names g) (custom : List (String × Schedule.Rule g)) :
    List String → Except String (Schedule.Command g)
  | "find" :: key :: args => find names key args
  | ["pack", key] => pure (.pack key)
  | ["group", key] => pure (.group key)
  | ["batch", key] => pure (.batch key)
  | ["drop", key] => pure (.drop key)
  | ["delay", key] => pure (.delay key)
  | ["swap", key] => pure (.swap key)
  | ["shift", key] => pure (.shift key)
  | ["fuse", key, k] => do return .fuse key (← index k)
  | ["recycle", key, k] => do return .recycle key (← index k)
  | ["compress", key, k] => do return .compress key (← index k)
  | ["apply", key, name] => do
    let [(_, rule)] := custom.filter (·.1 == name)
      | throw s!"unknown or ambiguous sampling rule '{name}'"
    return .applyRule key rule
  | args => throw s!"unknown command or incorrect arity {args}"

private def steps {α : Type} (json : Json) (field : String)
    (read : List String → Except String α) : Except String (List α) := do
  let rows ← json.getObjValAs? (List (List String)) field
  let mut result := []
  for row in rows, i in [:rows.length] do
    let cmd ← (read row).mapError (fun e => s!"{field} step {i}: {e}")
    result := cmd :: result
  return result.reverse

/-- Read a pair of scripts. Named fields are resolved before scheduling.
Only explicitly supplied, proof-carrying extensions can be invoked. -/
def ofJson (names : Names g) (json : Json) (custom : List (String × Schedule.Rule g) := []) :
    Except String (Recipe g) := do
  let fields ← json.getObj?
  for (key, _) in fields.toList do
    unless ["sampling", "machine", "fallback", "scratch"].contains key do
      throw s!"unknown recipe field '{key}'"
  let sampling ← steps json "sampling" (parse names custom)
  let machine ← steps json "machine" Kuno.Schedule.parseCommand
  let fallback ← if fields.contains "fallback" then
    some <$> json.getObjValAs? String "fallback" else pure none
  let scratch ← if fields.contains "scratch" then json.getObjValAs? Bool "scratch" else pure false
  return { sampling, machine, fallback, scratch }

end Recipe

/-- A concrete recipe checked by kernel reduction. Use `Recipe.run` on
untrusted input or to inspect a failed build. -/
def Program.compile (p : Program 64 g) (r : Recipe g)
    (ok : (r.run p).toOption.isSome := by decide +kernel) : Artifact p r.fallback r.scratch :=
  (r.run p).toOption.get ok

namespace Artifact

variable (a : Artifact p extra scratch)

/-- The exact inputs to the compiler, also available to executors and printers. -/
def selected : Compiler.Plan × Entry 64 (frame g extra) :=
  if scratch then (a.backend.scratch.1, a.backend.scratch.2.entry)
  else (a.backend.plan, a.backend.entry)

/-- The selected x86-64 procedure under Kraken's semantics. -/
abbrev code (name : String) := Compiler.compileWith a.selected.1 name a.selected.2 scratch

/-- An execution of the lowered sampler and its decoded machine answer.
The caller supplies the workspace of the lowered sampler even if scheduling
or scratch pruning reduces the required capacity. -/
def Implements (s : State 64 (frame g extra)) (r : Result 64) : Prop :=
  ∃ t, Exec a.lowered.body s t ∧ t.result = r ∧
    ∀ (name : String) [WellFormedLayout (a.code name)] (e : Compiler.Env (frame g extra)),
      Compiler.Input e a.lowered s →
      CallSpec (a.code name) (some name) e.ra (fun m => m = e.entry)
        (fun _ m => Compiler.Final e t m scratch ∧ Compiler.decode e m = some r)
        (by simp [code, Compiler.compileWith, Kraken.Program.labels, Compiler.mark])

/-- The per-tape guarantee for the selected code needs only the particular
terminating execution. It includes faults, checkpoints and the exact cursor. -/
theorem implements {s t : State 64 (frame g extra)} (run : Exec a.lowered.body s t) :
    a.Implements s t.result := by
  refine ⟨t, run, rfl, ?_⟩
  cases scratch with
  | false =>
    intro name layout e init
    let _ : WellFormedLayout (a.backend.code name) := layout
    exact a.backend.correct name a.tags init run
  | true =>
    intro name layout e init
    let _ : WellFormedLayout (a.backend.scratchCode name) := layout
    exact a.backend.scratch_correct name a.tags init run

/-- The same output function describes the selected procedure on every
finite tape and the public law of the original sampler after fresh refill.
Word costs count the final machine cursor whenever the reference has mass one. -/
structure Correct (s : Store 64 (frame g extra)) (out : Tape 64 → Result 64) : Prop where
  machine : ∀ xs, a.Implements { store := s, tape := xs } (out xs)
  law : pushforward Result.closed (completedLaw out) =
    pushforward Result.closed (p.law (trim s))
  words : Weight.IsProbability (p.law (trim s)) →
    exitWords (completedLaw out) = a.sampling.target.words (trim s)

variable {a} {s : Store 64 (frame g extra)} {out : Tape 64 → Result 64}

/-- A finite tape implements the optimized sampler's checkpoint policy.
The original sampler enters the theorem only after fresh refill. -/
theorem Correct.finite (h : a.Correct s out) (k : Nat) :
    finiteLaw a.lowered.body s k = pushforward out (iid (Kuno.uniform (2 ^ 64)) k) :=
  finiteLaw_of_exec _ _ k _ fun xs => by
    obtain ⟨t, run, eq, _⟩ := h.machine xs
    exact ⟨t, run, eq⟩

/-- Transfer a source plan's optional expected saving to decoded replies. -/
theorem Correct.saves {ok : Store 64 g → Prop} {n : ENNReal}
    (h : a.Correct s out) (cost : a.sampling.Saves ok n) (allowed : ok (trim s)) :
    exitWords (completedLaw out) + n ≤ p.words (trim s) := by
  rw [h.words (cost.total _ allowed)]
  exact cost.bound _ allowed

variable (a)

/-- Use a custom finite-tape termination proof for loops that can progress
without reading, for example a deterministic search through a table. -/
theorem correctOfTotal (s : Store 64 (frame g extra)) (live : s.control = .running)
    (total : ∀ xs, ∃ t, Exec a.lowered.body { store := s, tape := xs } t) :
    ∃ out, a.Correct s out := by
  choose last exec using total
  let out := fun xs => (last xs).result
  have fresh : freshLaw a.lowered.body s = completedLaw out :=
    freshLaw_of_exec _ _ (by rw [live]; rfl) _ fun xs => ⟨_, exec xs, rfl⟩
  have law := a.sampling.correct (trim s) trivial
  refine ⟨out, fun xs => a.implements (exec xs), ?_, ?_⟩
  · rw [← fresh, Program.lower_closed a.emitted]
    exact law.symm
  · intro prob
    rw [← fresh]
    apply Program.lower_words a.emitted
    have mass := congrArg Weight.mass law
    rw [mass_pushforward, mass_pushforward, prob] at mass
    exact mass.symm

/-- End-to-end correctness for an automatically checked recipe. Every
continuing loop visit must consume input, including nested rejection scans. -/
theorem correct (s : Store 64 (frame g extra)) (live : s.control = .running)
    (ready : responsive a.lowered.body := by decide +kernel) :
    ∃ out, a.Correct s out :=
  a.correctOfTotal s live fun _ => responsive_total ready _

/-- Reuse a cost proof about a separately named sampler. Kernel equality
checks that the recipe actually generated its body, regardless of the
chosen machine schedule. -/
theorem correctWithCost (s : Store 64 (frame g extra)) (live : s.control = .running)
    (q : Program 64 g) (total : Weight.IsProbability (p.law (trim s)))
    (P : ENNReal → Prop) (bound : P (q.words (trim s)))
    (same : a.sampling.target.body = q.body := by decide +kernel)
    (ready : responsive a.lowered.body := by decide +kernel) :
    ∃ out, a.Correct s out ∧ P (exitWords (completedLaw out)) := by
  obtain ⟨out, spec⟩ := a.correct s live ready
  refine ⟨out, spec, ?_⟩
  rw [spec.words total, Program.words, same]
  exact bound

end Artifact

end Kuno.Sampling
