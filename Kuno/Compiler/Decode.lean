import Kuno.Compiler.Correct

/-!
# Decoding an entire x86-64 call

The caller knows the entry signature, the workspace pointer and its own
array descriptors. Only the return registers and final memory are observed.
The decoder is used under the frame and address preconditions of `Input`.
-/

namespace Kuno.Compiler

open Lang
open Kraken (WellFormedLayout)

variable {g : Shape} {e : Env g} {st last : State 64 g} {s : MachineData}

/-- Every declared status number fits without wraparound. -/
def TagsFit (g : Shape) := 5 + g.results.length + g.requests.length ≤ 2 ^ 64

def readWord (m : DataMem) (addr : W) : W := .ofInt 64 ((Mem.loadInt m addr 8).getD 0)

def readFields (e : Env g) (m : DataMem) (n : Nat) :=
  List.ofFn fun i : Fin n => readWord m (e.addr (.out i.val))

def readArrays (e : Env g) (m : DataMem) :=
  Array.ofFn fun a : Buffer g => Array.ofFn fun i : Fin (e.size a) =>
    readWord m (e.addr (.elt a i.val))

def readControl (e : Env g) (m : DataMem) (id : Nat) : Option (Control 64) :=
  if id < 5 then
    [none, some (.fault .divideZero), some (.fault .zeroCtz),
      some (.fault .bounds), some (.fault .readOnly)][id]?.join
  else if id < 5 + g.results.length then
    g.results[id-5]?.map fun (k, n) => .done k (readFields e m n)
  else
    g.requests[id-(5+g.results.length)]?.map fun (k, n) => .need k (readFields e m n)

def decode (e : Env g) (t : MachineData) : Option (Result 64) := do
  let c ← readControl e t.dmem (val t .rax).toNat
  return ⟨c, readArrays e t.dmem, (val t .rdx).toNat⟩

private theorem read_ok {m : DataMem} {a v : W} (h : Has m a v) : readWord m a = v := by
  unfold Has at h
  simp only [readWord, h, Option.getD_some, BitVec.ofInt_ofBytes_toBytes 64 8 rfl]

private theorem read_fields {m : DataMem} {xs : List W} (h : Outputs e m 0 xs) :
    readFields e m xs.length = xs := by
  refine Eq.trans ?_ (List.ofFn_getElem (xs := xs))
  apply congrArg List.ofFn
  funext i
  have hx := h i.val _ (List.getElem?_eq_getElem i.isLt)
  rw [Nat.zero_add] at hx
  exact read_ok hx

private theorem read_arrays {m : DataMem} {pending : Slot g → Prop} (h : Image e st m pending) :
    readArrays e m = st.store.mem.toArray := by
  unfold readArrays
  apply Array.ext
  · simp
  intro i hi hj
  rw [Array.getElem_ofFn, Vector.getElem_toArray]
  apply Array.ext
  · rw [Array.size_ofFn]
    exact (h.size ⟨i, by simpa using hj⟩).symm
  intro j hj' hj''
  rw [Array.getElem_ofFn]
  exact read_ok (h.data ⟨i, by simpa using hj⟩ j _ (Array.getElem?_eq_getElem hj''))

private theorem lookup_index {xs : List (String × Nat)} {k : String} {n : Nat}
    (h : xs.lookup k = some n) :
    let i := (xs.map Prod.fst).idxOf k
    i < xs.length ∧ xs[i]? = some (k, n) := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨a, b⟩ := x
    by_cases he : k = a
    · subst a
      simp only [List.lookup_cons_self, Option.some.injEq] at h
      simp [h]
    · simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr he] at h
      simpa [List.idxOf_cons, Ne.symm he] using ih h

private theorem read_control {c : Control 64} {m : DataMem} (fit : TagsFit g)
    (ok : c.declared g true) (fields : Outputs e m 0 (payload c)) :
    readControl e m (status g c).toNat = some c := by
  unfold TagsFit at fit
  cases c with
  | running => contradiction
  | fault f => cases f <;> rfl
  | done k xs =>
    obtain ⟨lt, atIndex⟩ := lookup_index (show g.results.lookup k = some xs.length from ok)
    let i := (g.results.map Prod.fst).idxOf k
    change i < g.results.length at lt
    change readControl e m (BitVec.ofNat 64 (5+i)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), readControl,
      ite_eq_right (by omega), ite_eq_left (by omega), show 5+i-5 = i by omega, atIndex]
    simp only [payload] at fields
    simp [read_fields fields]
  | need k xs =>
    obtain ⟨lt, atIndex⟩ := lookup_index (show g.requests.lookup k = some xs.length from ok)
    let i := (g.requests.map Prod.fst).idxOf k
    change i < g.requests.length at lt
    change readControl e m (BitVec.ofNat 64 (5+g.results.length+i)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), readControl,
      ite_eq_right (by omega), ite_eq_right (by omega),
      show 5+g.results.length+i-(5+g.results.length) = i by omega, atIndex]
    simp only [payload] at fields
    simp [read_fields fields]

theorem Final.decode {scratch : Bool} (h : Final e last s scratch) (fit : TagsFit g)
    (ok : last.store.control.declared g true) : Compiler.decode e s = some last.result := by
  unfold Compiler.decode
  rw [h.code, h.cursor, read_control fit ok h.fields, read_arrays h.memory]
  simp only [num, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h.memory.cursor_lt]
  rfl

/-- The caller owns scratch slots but does not inspect their contents after
a call. Checkpoint fields, faults, tape position and array effects are exact. -/
theorem compileScratch_decode (plan : Plan) (name : String) (f : Entry 64 g)
    [WellFormedLayout (compileWith plan name f true)]
    (fit : TagsFit g) (init : Input e f st) (run : Exec f.body st last) :
    CallSpec (compileWith plan name f true) (some name) e.ra (fun t => t = e.entry)
      (fun _ t => Final e last t true ∧ decode e t = some last.result)
      (by simp [compileWith, Kraken.Program.labels, mark]) :=
  compileMode_spec true plan name f init run (fun _ ht =>
    ⟨ht, ht.decode fit (f.exit_declared init.1 run)⟩)

/-- A caller can recover the source `Result` from the registers and memory.
The same call also obeys the preservation and framing clauses of `Final`. -/
theorem compileWith_decode (plan : Plan) (name : String) (f : Entry 64 g)
    [WellFormedLayout (compileWith plan name f)]
    (fit : TagsFit g) (init : Input e f st) (run : Exec f.body st last) :
    CallSpec (compileWith plan name f) (some name) e.ra (fun t => t = e.entry)
      (fun _ t => Final e last t ∧ decode e t = some last.result)
      (by simp [compileWith, Kraken.Program.labels, mark]) := by
  exact compileWith_spec plan name f init run (fun _ ht =>
    ⟨ht, ht.decode fit (f.exit_declared init.1 run)⟩)

/-- The standard lowering specializes the plan-independent decoding theorem. -/
theorem compile_decode (name : String) (f : Entry 64 g) [WellFormedLayout (compile name f)]
    (fit : TagsFit g) (init : Input e f st) (run : Exec f.body st last) :
    CallSpec (compile name f) (some name) e.ra (fun t => t = e.entry)
      (fun _ t => Final e last t ∧ decode e t = some last.result)
      (by simp [compile, compileWith, Kraken.Program.labels, mark]) :=
  compileWith_decode .fast name f fit init run

/-- All lowering plans implement the same observable answer. Each caller may
choose different addresses, workspace capacity and valid instruction layout. -/
def Implements (f : Entry 64 g) (st : State 64 g) (r : Result 64) : Prop :=
  ∀ (plan : Plan) (name : String) [WellFormedLayout (compileWith plan name f)]
    (e : Env g), Input e f st →
    CallSpec (compileWith plan name f) (some name) e.ra (fun t => t = e.entry)
      (fun _ t => decode e t = some r)
      (by simp [compileWith, Kraken.Program.labels, mark])

theorem implements_of_exec (f : Entry 64 g) (fit : TagsFit g) (run : Exec f.body st last) :
    Implements f st last.result := by
  intro plan name layout e init
  exact compileWith_spec plan name f init run (fun _ ht => ht.decode fit (f.exit_declared init.1 run))

theorem implements_of_run {args : List W} {xs : Tape 64} {mem : Array (Array W)}
    {fuel : Nat} {r : Result 64} (f : Entry 64 g) (fit : TagsFit g)
    (run : f.run fuel args xs mem = some r) :
    ∃ init, start g args mem xs = some init ∧ Implements f init r := by
  simp only [Entry.run, Option.bind_eq_bind, Option.bind_eq_some_iff] at run
  obtain ⟨init, hs, last, hr, he⟩ := run
  change some last.result = some r at he
  exact ⟨init, hs, Option.some.inj he ▸ implements_of_exec f fit (runSteps_sound hr)⟩

end Kuno.Compiler
