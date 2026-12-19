import Kuno.Compiler.Select

/-! Preservation of terminating executions on the same input tape. -/

namespace Kuno.Compiler

open Lang
open Kraken (WellFormedLayout)
set_option maxHeartbeats 300000
set_option maxRecDepth 800

variable {g : Shape} {e : Env g} {st : State 64 g} {s : MachineData} {i j k : Nat}
  {p : Program} [WellFormedLayout p] {P : MachineState → Prop} {l : String}

private theorem inactive {c : Stmt 64 g} {last : State 64 g}
    (run : Exec c st last) (h : terminal c = true) : last.active = false := by
  induction run with
  | op a s =>
    cases a <;> try contradiction
    cases hs : s.active
    · simp only [State.perform, hs, Bool.false_eq_true, ↓reduceIte]
    · rw [State.perform, ite_eq_left hs]
      rfl
  | seq _ _ _ ih => exact ih h
  | yes _ _ ih => exact ih (Bool.and_eq_true_iff.mp h).1
  | no _ _ ih => exact ih (Bool.and_eq_true_iff.mp h).2
  | read | stop | step => contradiction

theorem Span.joinJump {opt : Passes} {a : Stmt 64 g} {last : State 64 g} {pin : Pins g}
    (h : Span p i j (Compiler.joinJump opt a l)) (dest : Target p l k)
    (run : Exec a st last) (next : Boundary pin e last p k P) : Boundary pin e last p i P := by
  unfold Compiler.joinJump at h
  split at h
  · rename_i ht
    simpa [Boundary, inactive run (Bool.and_eq_true_iff.mp ht).2] using next
  · exact next.move (fun _ _ h' => h.jmp dest h')

theorem Span.repin {src dst : Pins g} (h : Span p i j (Compiler.repin src dst))
    (mode : dst.scratch = src.scratch) (next : Boundary dst e st p j P) : Boundary src e st p i P := by
  unfold Compiler.repin at h
  split at h
  · subst_vars
    rwa [h.empty]
  cases hs : st.active with
  | false => simpa [Boundary, hs, mode] using next
  | true =>
    rw [Boundary, ite_eq_left hs]
    intro t iv
    obtain ⟨_, flush, pre⟩ := h.cut
    apply flush.flush iv
    intro u rs mem _
    exact pre.preload rs mem (next.resume hs)

theorem Span.region {src dst : Pins g} {code : Program} {last : State 64 g}
    (h : Span p i j (Compiler.region src dst code))
    (body : ∀ {m n}, Span p m n code → Boundary dst e last p n P → Boundary dst e st p m P)
    (next : Boundary src e last p j P) (mode : dst.scratch = src.scratch := by rfl) : Boundary src e st p i P := by
  obtain ⟨_, h, leave⟩ := h.cut
  obtain ⟨_, enter, mid⟩ := h.cut
  exact enter.repin mode (body mid (leave.repin mode.symm next))

/-- Backwards simulation across the continuation at the end of a fragment.
The induction follows the finite derivation, including each loop back edge. -/
theorem simulate {pin : Pins g} {opt : Passes} {policy : Policy g} {fact : Guard g}
    {c : Stmt 64 g} {last : State 64 g}
    (run : Exec c st last) (h : Span p i j (stmt pin opt policy fact l c))
    (safe : st.active = true → ValidGuard fact st)
    (hd : budget c ≤ e.cap) (next : Boundary pin e last p j P) : Boundary pin e st p i P := by
  induction run generalizing i j l opt pin fact with
  | op a s =>
    cases ha : s.active with
    | false =>
      simpa only [Boundary, State.perform, ha, Bool.false_eq_true, ↓reduceIte] using next
    | true =>
      simp only [State.perform, ha, ↓reduceIte] at next
      rw [Boundary, ite_eq_left ha]
      exact fun _ iv => h.op (safe ha) iv ha hd next
  | read x tag es s =>
    cases ha : s.active with
    | false =>
      simpa only [Boundary, State.read, ha, Bool.false_eq_true, ↓reduceIte] using next
    | true =>
      rw [Boundary, ite_eq_left ha]
      exact fun _ iv => h.read iv ha hd next
  | seq ra rb ia ib =>
    refine Span.indexedLoad h (.seq ra rb) hd next ?_
    intro h
    obtain ⟨_, ha, hb⟩ := h.cut
    rw [budget, maxBound] at hd
    exact ha.region (fun frag => ia frag safe hd.1)
      (hb.region (fun frag => ib frag (guardAfter safe ra) hd.2) next)
  | @yes q a b s t hp ra ia =>
    refine Span.select h (.yes hp ra) next ?_
    intro h
    obtain ⟨_, h, hend⟩ := h.cut
    obtain ⟨_, h, _⟩ := h.cut
    obtain ⟨_, h, hn⟩ := h.cut
    obtain ⟨_, h, hjmp⟩ := h.cut
    obtain ⟨_, h, ha⟩ := h.cut
    obtain ⟨_, ht, hy⟩ := h.cut
    simp only [budget, maxBound] at hd
    obtain ⟨hs, hq⟩ := Bool.and_eq_true_iff.mp hp
    rw [Boundary, ite_eq_left hs]
    intro m iv
    apply ht.test iv hd.1 hy.target hn.target (fun _ => rfl)
    rw [ite_eq_left hq]
    have atEnd := next.move (i := _) (fun _ _ h' => hend.label h')
    have atJump := hjmp.joinJump hend.target ra atEnd
    have run := (ha.region (fun frag => ia frag (fun live => (guardTrue hp).append (safe live).inherited) hd.2.1) atJump).resume hs
    exact fun _ ht' => hy.label (run _ ht')
  | @no q a b s t hp rb ib =>
    refine Span.select h (.no hp rb) next ?_
    intro h
    obtain ⟨_, h, hend⟩ := h.cut
    obtain ⟨_, h, hb⟩ := h.cut
    obtain ⟨_, h, hn⟩ := h.cut
    obtain ⟨_, h, _⟩ := h.cut
    obtain ⟨_, h, _⟩ := h.cut
    obtain ⟨_, ht, hy⟩ := h.cut
    simp only [budget, maxBound] at hd
    have atEnd := next.move (i := _) (fun _ _ h' => hend.label h')
    have run := hb.region (st := s) (fun frag => ib frag (fun live => (safe live).inherited) hd.2.2) atEnd
    cases hs : s.active with
    | false => simpa [Boundary, hs] using run
    | true =>
      simp only [Test.holds, hs, Bool.true_and] at hp
      rw [Boundary, ite_eq_left hs]
      intro m iv
      apply ht.test iv hd.1 hy.target hn.target (fun _ => rfl)
      rw [hp]
      exact fun _ ht' => hn.label (run.resume hs _ ht')
  | @stop q c s hp =>
    obtain ⟨_, h, hend⟩ := h.cut
    obtain ⟨_, h, _⟩ := h.cut
    obtain ⟨_, h, _⟩ := h.cut
    obtain ⟨_, h, hy⟩ := h.cut
    obtain ⟨_, hh, ht⟩ := h.cut
    rw [budget, maxBound] at hd
    cases hs : s.active with
    | false => simpa [Boundary, hs] using next
    | true =>
      simp only [Test.holds, hs, Bool.true_and] at hp
      rw [Boundary, ite_eq_left hs]
      intro m iv
      apply hh.label
      apply ht.test iv hd.1 hy.target hend.target (fun _ => rfl)
      rw [hp]
      exact fun _ ht' => hend.label (next.resume hs _ ht')
  | @step q c s t u hp _ _ body loop =>
    have again := loop (opt := opt) (fact := []) h noGuard hd next
    obtain ⟨_, h, hend⟩ := h.cut
    obtain ⟨_, h, hjmp⟩ := h.cut
    obtain ⟨_, h, hb⟩ := h.cut
    obtain ⟨_, h, hy⟩ := h.cut
    obtain ⟨_, hh, ht⟩ := h.cut
    rw [budget, maxBound] at hd
    obtain ⟨hs, hq⟩ := Bool.and_eq_true_iff.mp hp
    rw [Boundary, ite_eq_left hs]
    intro m iv
    apply hh.label
    apply ht.test iv hd.1 hy.target hend.target (fun _ => rfl)
    rw [ite_eq_left hq]
    have atJump := again.move (i := _) (fun _ _ h' => hjmp.jmp hh.target h')
    exact fun _ ht' => hy.label ((hb.region
      (fun frag => body frag (fun _ => guardTrue hp) hd.2) atJump).resume hs _ ht')

/-- All input slots, buffers and tape words are represented in Kraken
memory. The caller also provides the uninitialized work cells. -/
def Input (e : Env g) (f : Entry 64 g) (st : State 64 g) :=
  st.active = true ∧ st.cursor = 0 ∧ budget f.body ≤ e.cap ∧ Image e st e.entry.dmem

theorem Span.procedure {scratch : Bool} {plan : Plan} {name : String} {f : Entry 64 g} {last : State 64 g}
    (h : Span p i j (compileWith plan name f scratch)) (init : Input e f st) (run : Exec f.body st last)
    (next : Return e last P scratch) : Go p i e.entry P := by
  obtain ⟨hs, hz, hd, mem⟩ := init
  obtain ⟨k, h, _⟩ := h.cut
  obtain ⟨_, h, hbody⟩ := h.cut
  obtain ⟨_, hl, he⟩ := h.cut
  obtain ⟨_, he, pre⟩ := he.cut
  obtain ⟨_, hm, hz'⟩ := he.cut
  apply hl.label
  apply hm.mov
  apply hz'.zero
  have fall : Boundary { plan.allocate g with scratch } e last p k P := by
    have declared := f.exit_declared hs run
    have stopped : last.active = false := by
      cases hc : last.store.control <;> simp [State.active, hc, Control.declared] at declared ⊢
    simpa only [Boundary, stopped, Bool.false_eq_true, ↓reduceIte] using next
  refine pre.preload ?_ mem ((simulate run hbody noGuard hd fall).resume hs)
  exact ⟨rfl, rfl, rfl, by rw [hz]; rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem compileMode_spec (scratch : Bool) (plan : Plan) (name : String) (f : Entry 64 g)
    [WellFormedLayout (compileWith plan name f scratch)]
    {last : State 64 g} (init : Input e f st) (run : Exec f.body st last)
    {post : MachineData → Prop} (sufficesFor : ∀ t, Final e last t scratch → post t) :
    CallSpec (compileWith plan name f scratch) (some name) e.ra (fun t => t = e.entry)
      (fun _ => post)
      (by simp [compileWith, Kraken.Program.labels, mark]) := by
  have entry : (compileWith plan name f scratch).findIdx? (·.isLabel name) = some 0 := by
    simp [compileWith, mark, List.findIdx?_cons, Kraken.Directive.isLabel]
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? entry]
  rintro t rfl
  have loc : Span (compileWith plan name f scratch) 0 (compileWith plan name f scratch).length
      (compileWith plan name f scratch) := ⟨[], [], by simp, rfl, by simp⟩
  exact loc.procedure init run (fun t ht => ⟨rfl, sufficesFor t ht⟩)

theorem compileWith_spec (plan : Plan) (name : String) (f : Entry 64 g)
    [WellFormedLayout (compileWith plan name f)]
    {last : State 64 g} (init : Input e f st) (run : Exec f.body st last)
    {post : MachineData → Prop} (sufficesFor : ∀ t, Final e last t → post t) :
    CallSpec (compileWith plan name f) (some name) e.ra (fun t => t = e.entry)
      (fun _ => post)
      (by simp [compileWith, Kraken.Program.labels, mark]) :=
  compileMode_spec false plan name f init run sufficesFor

theorem compile_spec (name : String) (f : Entry 64 g) [WellFormedLayout (compile name f)]
    {last : State 64 g} (init : Input e f st) (run : Exec f.body st last)
    {post : MachineData → Prop} (sufficesFor : ∀ t, Final e last t → post t) :
    CallSpec (compile name f) (some name) e.ra (fun t => t = e.entry)
      (fun _ => post)
      (by simp [compile, compileWith, Kraken.Program.labels, mark]) :=
  compileWith_spec .fast name f init run sufficesFor

/-- Per-tape compiler correctness under Kraken's omnisemantics. This is
uniform over layouts, all choices for undefined flags, and all terminating
source executions. No evaluator or machine fuel occurs in the theorem. -/
theorem compile_correct (name : String) (f : Entry 64 g) [WellFormedLayout (compile name f)]
    {last : State 64 g} (init : Input e f st) (run : Exec f.body st last) :
    CallSpec (compile name f) (some name) e.ra (fun t => t = e.entry)
      (fun _ => Final e last)
      (by simp [compile, compileWith, Kraken.Program.labels, mark]) :=
  compile_spec name f init run (fun _ ht => ht)

end Kuno.Compiler
