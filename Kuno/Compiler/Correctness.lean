import Kuno.Compiler.Instructions

/-! # Compiler correctness on each tape -/

/-! ## Control-flow simplifications -/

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

variable {pin : Pins g} {opt : Passes} {fact : Guard g} {q : Test 64 g}
  {n : String} {a : Stmt 64 g} {other : Program} {last : State 64 g}

private theorem known_true (iv : Inv pin e st s) (safe : ValidGuard fact st)
    (hit : known fact q = true) : q.eval st.store = true := by
  unfold known at hit
  split at hit <;> try contradiction
  · exact (BitVec.ult_eq_decide ..).trans (decide_eq_true (safe _ (of_decide_eq_true hit)))
  · rename_i x a
    simp only [Test.eval, Expr.eval, BitVec.ult_eq_decide, BitVec.toNat_ofNat,
      iv.2.1.size, Nat.mod_eq_of_lt (iv.2.1.valid.fit a), decide_eq_true_eq]
    rw [← iv.2.1.size]
    exact safe _ (of_decide_eq_true hit)
  · simp only [Test.eval, Expr.eval, BitVec.ult_eq_decide, Bool.not_eq_true',
      decide_eq_false_iff_not, Nat.not_lt]
    exact safe _ (of_decide_eq_true hit)

private theorem Span.fallTest {code : Program}
    (h : Span p i j code) (eq : Compiler.fallTest pin opt n q = some code)
    (iv : Inv pin e st s) (hd : testDepth q ≤ e.cap) (hn : Target p n k)
    (next : Continue pin e st p (if q.eval st.store then j else k) P) : Go p i s P := by
  unfold Compiler.fallTest at eq
  split at eq <;> try contradiction
  all_goals
    cases eq
    obtain ⟨_, cmp, branch⟩ := h.cut
    apply cmp.comparison iv hd
    intro t ht zf cf
    apply branch.jcc hn
    have post := next t ht
    cases hc : t.status.cf <;> cases hz : t.status.zf <;>
      simpa only [CondCode.interp, Test.eval, ← cf, ← zf, hc, hz, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, ↓reduceIte] using post

private theorem highClear (safe : ValidGuard fact st) (hit : noOverflow fact q = true) :
    q.eval st.store = true := by
  unfold noOverflow at hit
  split at hit <;> try contradiction
  obtain ⟨clear, holds⟩ := Bool.and_eq_true_iff.mp hit
  exact beq_iff_eq.mpr ((show _ = _ from safe _ (List.contains_iff_mem.mp holds)).trans
    (beq_iff_eq.mp clear).symm)

theorem Span.decision (h : Span p i j (Compiler.decision pin opt fact l n q))
    (iv : Inv pin e st s) (safe : ValidGuard fact st) (hd : testDepth q ≤ e.cap) (hn : Target p n k)
    (next : Continue pin e st p (if q.eval st.store then j else k) P) : Go p i s P := by
  have normal (body : Span p i j (Compiler.test pin opt opt.fallthrough (l ++ "t") (l ++ "yes") n q ++
      mark (l ++ "yes"))) : Go p i s P := by
    obtain ⟨_, ht, yes⟩ := body.cut
    apply ht.test iv hd yes.target hn (fun _ => rfl)
    cases eq : q.eval st.store <;> simp only [eq, Bool.false_eq_true, ↓reduceIte] at next ⊢
    · exact next
    · exact fun _ ht => yes.label (next _ ht)
  unfold Compiler.decision at h
  dsimp only at h
  split at h
  · rename_i hit
    rw [h.empty]
    rw [ite_eq_left (highClear safe (Bool.and_eq_true_iff.mp hit).2)] at next
    exact next _ iv
  split at h
  · split at h
    · rename_i hit
      rw [h.empty]
      rw [ite_eq_left (known_true iv safe hit)] at next
      exact next _ iv
    · cases eq : Compiler.fallTest pin opt n q <;> rw [eq] at h
      · exact normal h
      · exact h.fallTest eq iv hd hn next
  · exact normal h

theorem Span.trueTail (h : Span p i j (branchTail opt a l other)) (run : Exec a st last)
    (next : Boundary pin e last p j P) :
    ∃ k, Target p (l ++ "no") k ∧ Boundary pin e last p i P := by
  unfold branchTail at h
  split at h
  · exact ⟨_, h.target, next.move (fun _ _ go => h.label go)⟩
  obtain ⟨_, h, endLabel⟩ := h.cut
  obtain ⟨_, h, _⟩ := h.cut
  obtain ⟨_, jump, no⟩ := h.cut
  exact ⟨_, no.target, jump.joinJump endLabel.target run
    (next.move (fun _ _ go => endLabel.label go))⟩

theorem Span.falseTail (h : Span p i j (branchTail opt a l other))
    (run : ∀ {u v}, Span p u v other → Boundary pin e last p v P → Boundary pin e st p u P)
    (next : Boundary pin e last p j P) :
    ∃ k, Target p (l ++ "no") k ∧ Boundary pin e st p k P := by
  unfold branchTail at h
  split at h
  · rename_i empty
    have eq : other = [] := by simpa using (Bool.and_eq_true_iff.mp empty).2
    have body : Span p j j other := by
      rw [eq]
      obtain ⟨a,b,rfl,_,rfl⟩ := h
      exact ⟨a ++ mark (l ++ "no"), b, by simp, by simp, by simp⟩
    exact ⟨_, h.target, (run body next).move (fun _ _ go => h.label go)⟩
  obtain ⟨_, h, endLabel⟩ := h.cut
  obtain ⟨_, h, code⟩ := h.cut
  obtain ⟨_, _, no⟩ := h.cut
  exact ⟨_, no.target, (run code (next.move (fun _ _ go => endLabel.label go))).move
    (fun _ _ go => no.label go)⟩

/-- A repeated pure threshold is live in RAX at the subtraction. The taken
return uses the original fields and the original scratch convention. -/
theorem Span.reuse {b : Stmt 64 g} {normal : Program}
    (h : Span p i j ((reuseCode pin opt l q a b).getD normal))
    (run : Exec (.branch q a b) st last) (hd : budget (.branch q a b) ≤ e.cap)
    (next : Boundary pin e last p j P)
    (fallback : Span p i j normal → Boundary pin e st p i P) : Boundary pin e st p i P := by
  cases eq : reuseCode pin opt l q a b <;> rw [eq] at h
  · exact fallback h
  unfold reuseCode at eq
  split at eq <;> try contradiction
  rename_i x threshold tag es y z other
  split at eq <;> try contradiction
  rename_i ok
  obtain ⟨_, rfl, rfl, rfl⟩ := ok
  obtain ⟨r, live, rfl⟩ := Option.map_eq_some_iff.mp eq
  simp only [Option.getD_some] at h
  obtain ⟨_, h, sub⟩ := h.cut
  obtain ⟨no, h, label⟩ := h.cut
  obtain ⟨yes, h, ret⟩ := h.cut
  obtain ⟨_, h, branch⟩ := h.cut
  obtain ⟨_, eval, cmp⟩ := h.cut
  simp only [budget, maxBound, testDepth, pairDepth] at hd
  let lt := st.store.slot[x.val].ult (threshold.eval st.store)
  have decidePath (m : MachineData) (iv : Inv pin e st m)
      (post : ∀ t, Inv pin e st t → val t .rax = threshold.eval st.store →
        Go p (if lt then yes else no) t P) : Go p i m P := by
    apply evalExpr opt threshold st (by simpa using hd.1.2) eval iv
    intro t ht _ ax _
    apply cmp.cmp
    intro f _ cf
    rw [(ht.counter live).1, ax] at cf
    apply branch.jcc label.target
    have after := post {t with status := f} ht ax
    change f.cf = lt at cf
    cases hl : lt <;> simpa [CondCode.interp, cf, hl] using after
  cases run with
  | yes hp run =>
    cases run
    obtain ⟨active, yes⟩ := Bool.and_eq_true_iff.mp hp
    rw [Boundary, ite_eq_left active]
    rw [State.perform, ite_eq_left active] at next
    intro s iv
    apply decidePath s iv
    rw [ite_eq_left (show lt = true from yes)]
    exact fun t ht _ => ret.op (noGuard active) ht active hd.2.1 next
  | no hp run =>
    cases run
    cases active : st.active with
    | false => simpa [State.perform, active, Boundary] using next
    | true =>
      rw [Boundary, ite_eq_left active]
      rw [State.perform, ite_eq_left active] at next
      simp only [Test.holds, active, Bool.true_and] at hp
      intro s iv
      apply decidePath s iv
      rw [show lt = false from hp, ite_eq_right (by decide : ¬ false = true)]
      intro t ht ax
      apply label.label
      apply sub.sub (.reg .rax rfl ax)
      intro flags
      rw [(ht.counter live).1]
      exact next.resume active _ ((ht.counter live).2 _)

/-! ## Simulation of terminating executions -/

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
    refine Span.retryCode h (.seq ra rb) hd next ?_
    intro h
    refine Span.drawCode h (.seq ra rb) hd next ?_
    intro h
    refine Span.productChain h (.seq ra rb) hd next ?_
    intro h
    refine Span.common h (.seq ra rb) hd next ?_
    intro h
    refine Span.indexedLoad h safe (.seq ra rb) hd next ?_
    intro h
    obtain ⟨_, ha, hb⟩ := h.cut
    rw [budget, maxBound] at hd
    exact ha.region (fun frag => ia frag safe hd.1)
      (hb.region (fun frag => ib frag (guardAfter safe ra) hd.2) next)
  | @yes q a b s t hp ra ia =>
    refine Span.reuse h (.yes hp ra) hd next ?_
    intro h
    refine Span.select h (.yes hp ra) next ?_
    intro h
    obtain ⟨_, h, tail⟩ := h.cut
    obtain ⟨_, ht, ha⟩ := h.cut
    simp only [budget, maxBound] at hd
    obtain ⟨hs, hq⟩ := Bool.and_eq_true_iff.mp hp
    obtain ⟨_, target, atJump⟩ := tail.trueTail ra next
    rw [Boundary, ite_eq_left hs]
    intro m iv
    apply ht.decision iv (safe hs) hd.1 target
    rw [ite_eq_left hq]
    exact (ha.region (fun frag => ia frag (fun live =>
      (branchSafe hp).append (safe live).inherited) hd.2.1) atJump).resume hs
  | @no q a b s t hp rb ib =>
    refine Span.reuse h (.no hp rb) hd next ?_
    intro h
    refine Span.select h (.no hp rb) next ?_
    intro h
    obtain ⟨_, h, tail⟩ := h.cut
    obtain ⟨_, ht, _⟩ := h.cut
    simp only [budget, maxBound] at hd
    obtain ⟨_, target, run⟩ := tail.falseTail (st := s)
      (fun code => code.region (fun frag => ib frag (fun live => (safe live).inherited) hd.2.2)) next
    cases hs : s.active with
    | false => simpa [Boundary, hs] using run
    | true =>
      simp only [Test.holds, hs, Bool.true_and] at hp
      rw [Boundary, ite_eq_left hs]
      intro m iv
      apply ht.decision iv (safe hs) hd.1 target
      rw [hp]
      exact run.resume hs
  | @stop q c s hp =>
    obtain ⟨_, h, hend⟩ := h.cut
    obtain ⟨_, h, _⟩ := h.cut
    obtain ⟨_, h, _⟩ := h.cut
    obtain ⟨_, hh, ht⟩ := h.cut
    rw [budget, maxBound] at hd
    cases hs : s.active with
    | false => simpa [Boundary, hs] using next
    | true =>
      simp only [Test.holds, hs, Bool.true_and] at hp
      rw [Boundary, ite_eq_left hs]
      intro m iv
      apply hh.label
      apply ht.decision iv (noGuard hs) hd.1 hend.target
      rw [hp]
      exact fun _ ht' => hend.label (next.resume hs _ ht')
  | @step q c s t u hp iter _ body loop =>
    have inv := safe (Bool.and_eq_true_iff.mp hp).1
    have back : Span p i j (stmt pin opt policy (header policy.analysis policy.ranges q c fact) l (.loop q c)) := by
      rw [stmt] at h ⊢
      rw [bodyFacts_header]
      exact h
    have again := loop (opt := opt) back (backEdge inv hp iter) hd next
    obtain ⟨_, h, hend⟩ := h.cut
    obtain ⟨_, h, hjmp⟩ := h.cut
    obtain ⟨_, h, hb⟩ := h.cut
    obtain ⟨_, hh, ht⟩ := h.cut
    rw [budget, maxBound] at hd
    obtain ⟨hs, hq⟩ := Bool.and_eq_true_iff.mp hp
    rw [Boundary, ite_eq_left hs]
    intro m iv
    apply hh.label
    apply ht.decision iv (noGuard hs) hd.1 hend.target
    rw [ite_eq_left hq]
    have atJump := again.move (i := _) (fun _ _ h' => hjmp.jmp hh.target h')
    exact (hb.region
      (fun frag => body frag (fun _ => loopSafe inv hp) hd.2) atJump).resume hs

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
  have fall : Boundary { plan.entryPins g with scratch } e last p k P := by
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

/-!
## Decoding the machine result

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
