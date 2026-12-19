import Kuno.Compiler.Operations

/-! Preservation of terminating executions on the same input tape. -/

namespace Kuno.Compiler

open Lang
open Kraken (WellFormedLayout)
set_option maxHeartbeats 300000
set_option maxRecDepth 800

variable {g : Shape} {e : Env g} {st : State 64 g} {s : MachineData} {i j k : Nat}
  {p : Program} [WellFormedLayout p] {P : MachineState → Prop} {l : String}

/-- Backwards simulation across the continuation at the end of a fragment.
The induction follows the finite derivation, including each loop back edge. -/
theorem simulate {c : Stmt 64 g} {last : State 64 g} (run : Exec c st last)
    (h : Span p i j (stmt l c)) (hd : budget c ≤ e.cap)
    (next : Boundary e last p j P) : Boundary e st p i P := by
  induction run generalizing i j l with
  | op a s =>
    cases ha : s.active with
    | false =>
      simpa only [Boundary, State.perform, ha, Bool.false_eq_true, ↓reduceIte] using next
    | true =>
      simp only [State.perform, ha, ↓reduceIte] at next
      rw [Boundary, ite_eq_left ha]
      exact fun _ iv => h.op iv ha hd next
  | read x tag es s =>
    cases ha : s.active with
    | false =>
      simpa only [Boundary, State.read, ha, Bool.false_eq_true, ↓reduceIte] using next
    | true =>
      rw [Boundary, ite_eq_left ha]
      exact fun _ iv => h.read iv ha hd next
  | seq _ _ ia ib =>
    obtain ⟨_, ha, hb⟩ := h.cut
    rw [budget, maxBound] at hd
    exact ia ha hd.1 (ib hb hd.2 next)
  | @yes q a b s t hp _ ia =>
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
    apply ht.test iv hd.1 hy.target hn.target
    rw [ite_eq_left hq]
    have atEnd := next.move (i := _) (fun _ _ h' => hend.label h')
    have atJump := atEnd.move (i := _) (fun _ _ h' => hjmp.jmp hend.target h')
    have run := (ia ha hd.2.1 atJump).resume hs
    exact fun _ ht' => hy.label (run _ ht')
  | @no q a b s t hp _ ib =>
    obtain ⟨_, h, hend⟩ := h.cut
    obtain ⟨_, h, hb⟩ := h.cut
    obtain ⟨_, h, hn⟩ := h.cut
    obtain ⟨_, h, _⟩ := h.cut
    obtain ⟨_, h, _⟩ := h.cut
    obtain ⟨_, ht, hy⟩ := h.cut
    simp only [budget, maxBound] at hd
    have atEnd := next.move (i := _) (fun _ _ h' => hend.label h')
    have run := ib hb hd.2.2 atEnd
    cases hs : s.active with
    | false => simpa [Boundary, hs] using run
    | true =>
      simp only [Test.holds, hs, Bool.true_and] at hp
      rw [Boundary, ite_eq_left hs]
      intro m iv
      apply ht.test iv hd.1 hy.target hn.target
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
      apply ht.test iv hd.1 hy.target hend.target
      rw [hp]
      exact fun _ ht' => hend.label (next.resume hs _ ht')
  | @step q c s t u hp _ _ body loop =>
    have again := loop h hd next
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
    apply ht.test iv hd.1 hy.target hend.target
    rw [ite_eq_left hq]
    have atJump := again.move (i := _) (fun _ _ h' => hjmp.jmp hh.target h')
    exact fun _ ht' => hy.label ((body hb hd.2 atJump).resume hs _ ht')

/-- All input slots, buffers and tape words are represented in Kraken
memory. The caller also provides the uninitialized work cells. -/
def Input (e : Env g) (f : Entry 64 g) (st : State 64 g) :=
  st.active = true ∧ st.cursor = 0 ∧ budget f.body ≤ e.cap ∧ Image e st e.entry.dmem

theorem Span.procedure {name : String} {f : Entry 64 g} {last : State 64 g}
    (h : Span p i j (compile name f)) (init : Input e f st) (run : Exec f.body st last)
    (next : Return e last P) : Go p i e.entry P := by
  obtain ⟨hs, hz, hd, mem⟩ := init
  obtain ⟨k, h, hret⟩ := h.cut
  obtain ⟨_, h, hbody⟩ := h.cut
  obtain ⟨_, hl, he⟩ := h.cut
  obtain ⟨_, hm, hz'⟩ := he.cut
  apply hl.label
  apply hm.mov
  apply hz'.zero
  have fall : Boundary e last p k P := by
    unfold Boundary
    split
    · rename_i active
      intro t ht
      have control : last.store.control = .running := by
        cases hc : last.store.control <;> first | rfl | simp [State.active, hc] at active
      refine hret.leave ht ?_ ?_ next
      · rw [control]; rfl
      · simp [control, payload, Outputs]
    · exact next
  apply (simulate run hbody hd fall).resume hs
  exact ⟨⟨rfl, rfl, rfl, by rw [hz]; rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, mem⟩

theorem compile_spec (name : String) (f : Entry 64 g) [WellFormedLayout (compile name f)]
    {last : State 64 g} (init : Input e f st) (run : Exec f.body st last)
    {post : MachineData → Prop} (sufficesFor : ∀ t, Final e last t → post t) :
    CallSpec (compile name f) (some name) e.ra (fun t => t = e.entry)
      (fun _ => post)
      (by simp [compile, Kraken.Program.labels, mark]) := by
  have entry : (compile name f).findIdx? (·.isLabel name) = some 0 := by
    simp [compile, mark, List.findIdx?_cons, Kraken.Directive.isLabel]
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? entry]
  rintro t rfl
  have loc : Span (compile name f) 0 (compile name f).length (compile name f) :=
    ⟨[],[], by simp, rfl, by simp⟩
  exact loc.procedure init run (fun t ht => ⟨rfl, sufficesFor t ht⟩)

/-- Per-tape compiler correctness under Kraken's omnisemantics. This is
uniform over layouts, all choices for undefined flags, and all terminating
source executions. No evaluator or machine fuel occurs in the theorem. -/
theorem compile_correct (name : String) (f : Entry 64 g) [WellFormedLayout (compile name f)]
    {last : State 64 g} (init : Input e f st) (run : Exec f.body st last) :
    CallSpec (compile name f) (some name) e.ra (fun t => t = e.entry)
      (fun _ => Final e last)
      (by simp [compile, Kraken.Program.labels, mark]) :=
  compile_spec name f init run (fun _ ht => ht)

end Kuno.Compiler
