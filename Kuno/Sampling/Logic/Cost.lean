import Kuno.Sampling.Logic.Loops
import Kuno.Core.Retry

/-!
# Expected work of sampling programs

Work is charged as it occurs. A loop takes a limit of stopped costs, so
divergence cannot erase earlier reads. A quantitative refinement shares
the boundary and transition of its distributional proof.
-/

open RelOL RelOL.Prob
open scoped ENNReal
noncomputable section

namespace RelOL.Prob.CostedKernel

variable {α β : Type}

def branch (g : α → Prop) [DecidablePred g] (p q : CostedKernel α β) : CostedKernel α β :=
  ⟨fun s => if g s then p.run s else q.run s, fun s => if g s then p.cost s else q.cost s⟩

def loop (g : α → Prop) (p : CostedKernel α α) : CostedKernel α α :=
  ⟨loopSem g p.run, costSem g p.run p.cost (fun _ => 0)⟩

end RelOL.Prob.CostedKernel

namespace Kuno.Sampling
open Lang

variable {A B C α β γ δ ε ζ : Type} {w : Nat} {g : Shape}

/-- A live positive request pays for all rejected words. A zero bound
faults before reading. The bound is the evaluated machine word. -/
def drawWords (w n : Nat) : ℝ≥0∞ :=
  if n = 0 then 0 else (2 ^ w : Nat) / ((2 ^ w - 2 ^ w % n : Nat) : ℝ≥0∞)

/-- Expected incremental word consumption after bounded draws are lowered.
Only the drawn value can affect later control flow, never the retry count. -/
def Cmd.work : Cmd w g → State w g → ℝ≥0∞
  | .op _, _ => 0
  | .word .., s => if s.active then 1 else 0
  | .uniform _ e _, s => if s.active then drawWords w (e.eval s.store).toNat else 0
  | .seq a b, s => a.work s + Weight.expectation (a.run s) b.work
  | .branch p a b, s => if p.holds s then a.work s else b.work s
  | .loop p a, s => costSem p.guard a.run a.work (fun _ => 0) s

def Cmd.costed (a : Cmd w g) : CostedKernel (State w g) (State w g) := ⟨a.run, a.work⟩

def Program.words (p : Program w g) (s : Store w g) : ℝ≥0∞ := p.body.work { store := s }

theorem Cmd.costed_seq (a b : Cmd w g) : (a.seq b).costed = a.costed.seq b.costed := rfl

theorem Cmd.costed_loop (p : Test w g) (a : Cmd w g) :
    (loop p a).costed = a.costed.loop p.guard := rfl

theorem Cmd.costed_branch (p : Test w g) [DecidablePred p.guard] (a b : Cmd w g) :
    (branch p a b).costed = CostedKernel.branch p.guard a.costed b.costed := by
  simp only [costed, CostedKernel.branch]
  congr 1 <;> funext s <;> by_cases run : p.guard s
  · rw [ite_eq_left run, Cmd.run, interpret, sem_ite_pos run]
    rfl
  · rw [ite_eq_right run, Cmd.run, interpret, sem_ite_neg run]
    rfl
  · rw [work, ite_eq_left run, ite_eq_left (show p.holds s = true from run)]
  · rw [work, ite_eq_right run, ite_eq_right (show p.holds s ≠ true from run)]

theorem Cmd.work_append (a b : Cmd w g) (s : State w g) :
    (a.append b).work s = a.work s + Weight.expectation (a.run s) b.work := by
  induction a generalizing b s with
  | seq a c ha hc =>
    rw [append, ha, work, add_assoc, show (a.seq c).run s = Weight.bind (a.run s) c.run from rfl,
      Weight.expectation_bind, ← Weight.expectation_add_cost]
    exact congrArg (fun f => a.work s + Weight.expectation (a.run s) f) (funext (hc b))
  | _ => rfl

/-- A grouped body pays for the second iteration only if its guard
still holds. This includes the cost of unfinished runs. -/
theorem Cmd.work_group (p : Test w g) (a : Cmd w g) :
    (loop p a).work = (loop p (a.group p)).work := by
  let extra : Cmd w g := .branch p a (.op .skip)
  let steps (b : Cmd w g) := costIter p.guard b.run b.work (fun _ => 0)
  have pair (n : Nat) : steps a (2 * n) = steps (a.group p) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      funext s
      unfold steps
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
      by_cases run : p.guard s
      · rw [costIter_succ_pos run, costIter_succ_pos run]
        change _ = (a.append extra).work s +
          Weight.expectation ((a.append extra).run s) (steps (a.group p) n)
        rw [← ih, work_append, run_append, Weight.expectation_bind, add_assoc,
          ← Weight.expectation_add_cost]
        apply congrArg (a.work s + ·)
        apply congrArg (Weight.expectation _)
        funext t
        by_cases more : p.guard t
        · unfold extra
          rw [costIter_succ_pos more, work, ite_eq_left (show p.holds t = true from more),
            show (branch p a (.op .skip)).run t = a.run t from sem_ite_pos more _ _]
        · have stop : steps a (2 * n) t = 0 := by
            unfold steps
            cases 2 * n with
            | zero => rfl
            | succ k => exact costIter_succ_neg more ..
          rw [costIter_succ_neg more]
          unfold extra
          rw [work, ite_eq_right (show p.holds t ≠ true from more), work, Cmd.run, interpret,
            sem_ite_neg more, interpret, sem_assign, Weight.expectation_pure]
          simp [State.perform, Op.eval, stop]
      · rw [costIter_succ_neg run, costIter_succ_neg run]
  funext s
  change (⨆ n, steps a n s) = ⨆ n, steps (a.group p) n s
  simp only [← pair]
  exact le_antisymm (iSup_le (fun n => le_iSup_of_le n
    (costIter_monotone _ _ _ _ (by omega : n ≤ 2 * n) s)))
    (iSup_le fun n => le_iSup (fun k => steps a k s) (2 * n))

/-- A potential is an explicit budget. A positive entry budget must be
paid by the caller. Exit credit is available to the next fragment. -/
structure Amortized (I : Boundary A α β) (p : CostedKernel α γ) (q : CostedKernel β δ)
    (O : Boundary B γ δ) (k : A → Weight B) (pre : A → ℝ≥0∞) (post : B → ℝ≥0∞)
    (save : A → ℝ≥0∞) : Prop where
  law : Refines I p.run q.run O k
  bound : ∀ a, Weight.expectation (I.right a) q.cost + save a + Weight.expectation (k a) post ≤
    Weight.expectation (I.left a) p.cost + pre a

namespace Amortized

variable {I : Boundary A α β} {O : Boundary B γ δ} {T : Boundary C ε ζ}
  {p : CostedKernel α γ} {q : CostedKernel β δ} {k : A → Weight B}
  {pre save : A → ℝ≥0∞} {post : B → ℝ≥0∞}

/-- No initial credit gives a genuine saving. An infinite reference cost
would make this claim vacuous, so require finiteness at the chosen row. -/
theorem close (h : Amortized I p q O k pre post save) (a : A) (zero : pre a = 0)
    (fin : Weight.expectation (I.left a) p.cost ≠ ∞) :
    Weight.expectation (I.right a) q.cost ≠ ∞ ∧
    Weight.expectation (I.right a) q.cost + save a ≤ Weight.expectation (I.left a) p.cost := by
  have b := h.bound a
  rw [zero, add_zero] at b
  exact ⟨ne_top_of_le_ne_top fin (le_self_add.trans (le_self_add.trans b)), le_self_add.trans b⟩

/-- Average a family of conditional cases with their actual probabilities. -/
theorem cases (h : Amortized I p q O k pre post save) (d : C → Weight A)
    (prob : ∀ c, Weight.IsProbability (d c)) :
    Amortized (I.mix d prob) p q O (fun c => Weight.bind (d c) k)
      (fun c => Weight.expectation (d c) pre) post (fun c => Weight.expectation (d c) save) := by
  refine ⟨h.law.cases d prob, fun c => ?_⟩
  simp only [Boundary.mix, Weight.expectation_bind, ← Weight.expectation_add_cost]
  exact Weight.expectation_mono_on_support _ (fun a _ => h.bound a)

private theorem cancel {x y a b u v z : ℝ≥0∞}
    (first : x + a + z ≤ y + u) (second : b ≤ v + z) (fin : z ≠ ∞) :
    x + a + b ≤ y + v + u := by
  apply (ENNReal.add_le_add_iff_right fin).mp
  calc
    _ = x + a + z + b := by ac_rfl
    _ ≤ y + u + (v + z) := add_le_add first second
    _ = _ := by ac_rfl

/-- Add the expected saving of the continuation. Only the intermediate
credit actually being cancelled has to be integrable. -/
theorem seq {r : CostedKernel γ ε} {s : CostedKernel δ ζ} {l : B → Weight C}
    {out : C → ℝ≥0∞} {more : B → ℝ≥0∞}
    (first : Amortized I p q O k pre post save) (second : Amortized O r s T l post out more)
    (fin : ∀ a, Weight.expectation (k a) post ≠ ∞) :
    Amortized I (p.seq r) (q.seq s) T (fun a => Weight.bind (k a) l) pre out
      (fun a => save a + Weight.expectation (k a) more) := by
  refine ⟨first.law.seq second.law, fun a => ?_⟩
  simp only [CostedKernel.seq, Weight.expectation_add_cost, ← Weight.expectation_bind _ p.run,
    ← Weight.expectation_bind _ q.run, first.law.left, first.law.right, Weight.expectation_bind]
  have next := Weight.expectation_mono_on_support (k a) (fun b _ => second.bound b)
  simp only [Weight.expectation_add_cost] at next
  exact le_trans (le_of_eq (by ac_rfl)) (cancel (first.bound a) next (fin a))

private theorem choose {X Y : Type} (μ : Weight X) (g : X → Prop) [DecidablePred g]
    (t : Prop) [Decidable t] (agree : ∀ x ∈ Weight.support μ, t ↔ g x)
    (x y : CostedKernel X Y) :
    Weight.bind μ (CostedKernel.branch g x y).run = (if t then Weight.bind μ x.run
      else Weight.bind μ y.run) ∧
    Weight.expectation μ (CostedKernel.branch g x y).cost =
      (if t then Weight.expectation μ x.cost else Weight.expectation μ y.cost) := by
  by_cases ht : t <;> simp only [ht, ↓reduceIte] <;> constructor
  all_goals
    first
    | apply Weight.bind_congr_on_support
    | apply le_antisymm <;> apply Weight.expectation_mono_on_support
    all_goals intro u hu; simp only [CostedKernel.branch, ← agree u hu, ht, ↓reduceIte, le_refl]

/-- Switch on any test determined by the common index. The branches may
have different transitions and save different amounts. -/
theorem branch {r : CostedKernel α γ} {s : CostedKernel β δ} {l : A → Weight B}
    {more : A → ℝ≥0∞} {gl : α → Prop} {gr : β → Prop} {test : A → Prop}
    [DecidablePred gl] [DecidablePred gr] [DecidablePred test]
    (yes : Amortized I p q O k pre post save) (no : Amortized I r s O l pre post more)
    (left : ∀ a x, x ∈ Weight.support (I.left a) → (test a ↔ gl x))
    (right : ∀ a y, y ∈ Weight.support (I.right a) → (test a ↔ gr y)) :
    Amortized I (CostedKernel.branch gl p r) (CostedKernel.branch gr q s) O
      (fun a => if test a then k a else l a) pre post
      (fun a => if test a then save a else more a) := by
  refine ⟨⟨fun a => ?_, fun a => ?_, fun a => ?_⟩, fun a => ?_⟩
  · split
    · exact yes.law.subprob a
    · exact no.law.subprob a
  · rw [(choose _ _ _ (left a) p r).1]
    split
    · exact yes.law.left a
    · exact no.law.left a
  · rw [(choose _ _ _ (right a) q s).1]
    split
    · exact yes.law.right a
    · exact no.law.right a
  · rw [(choose _ _ _ (left a) p r).2, (choose _ _ _ (right a) q s).2]
    split
    · exact yes.bound a
    · exact no.bound a

private def partialRun {X : Type} (g : X → Prop) (b : CostedKernel X X) (n : Nat) :
    CostedKernel X X :=
  ⟨loopIter g b.run n, costIter g b.run b.cost (fun _ => 0) n⟩

private def stop (X : Type) : CostedKernel X X := ⟨Weight.pure, fun _ => 0⟩

private theorem partialRun_succ {X : Type} (g : X → Prop) [DecidablePred g] (b : CostedKernel X X)
    (n : Nat) : partialRun g b (n + 1) =
      CostedKernel.branch g (b.seq (partialRun g b n)) (stop X) := by
  simp only [partialRun, CostedKernel.branch, CostedKernel.seq, stop]
  congr 1 <;> funext x <;> by_cases on : g x <;>
    simp only [on, ↓reduceIte]
  · rw [loopIter_succ_pos on]
  · rw [loopIter_succ_neg on]
  · rw [costIter_succ_pos on]
  · rw [costIter_succ_neg on]

/-- Accumulate savings on every visited header, even if a run never
returns. Each finite unfolding retains credit on exits and discards
unused credit on unfinished paths. -/
theorem loop {l : CostedKernel α α} {r : CostedKernel β β} {step : A → Weight A}
    {gl : α → Prop} {gr : β → Prop} {test : A → Prop}
    (body : Amortized I l r I step pre pre save)
    (left : ∀ a x, x ∈ Weight.support (I.left a) → (test a ↔ gl x))
    (right : ∀ a y, y ∈ Weight.support (I.right a) → (test a ↔ gr y))
    (fin : ∀ a, Weight.expectation (step a) pre ≠ ∞) :
    Amortized I (l.loop gl) (r.loop gr) I (loopSem test step) pre pre
      (costSem test step save (fun _ => 0)) := by
  classical
  have skip : Amortized I (stop α) (stop β) I Weight.pure pre pre (fun _ => 0) := by
    refine ⟨⟨Weight.isSubprob_pure, ?_, ?_⟩, ?_⟩ <;> simp [stop]
  have finite (n : Nat) : Amortized I (partialRun gl l n) (partialRun gr r n) I
      (loopIter test step n) pre pre (costIter test step save (fun _ => 0) n) := by
    induction n with
    | zero =>
      refine ⟨⟨fun a => ?_, fun a => ?_, fun a => ?_⟩, ?_⟩
      · exact le_of_eq Weight.mass_zero |>.trans zero_le
      · exact (Weight.bind_zero _).trans (Weight.zero_bind _).symm
      · exact (Weight.bind_zero _).trans (Weight.zero_bind _).symm
      · simp [partialRun, costIter, Weight.expectation]
    | succ n ih =>
      rw [partialRun_succ, partialRun_succ]
      have h := (body.seq ih fin).branch skip left right
      have advance : loopIter test step (n + 1) = fun a =>
          if test a then Weight.bind (step a) (loopIter test step n) else Weight.pure a := by
        funext a
        split
        next on => rw [loopIter_succ_pos on]
        next off => rw [loopIter_succ_neg off]
      rw [advance]
      exact h
  refine ⟨Refines.loop body.law.subprob left right (fun a _ => body.law.left a)
    (fun a _ => body.law.right a), fun a => ?_⟩
  have ml := costIter_monotone gl l.run l.cost (fun _ => 0)
  have mr := costIter_monotone gr r.run r.cost (fun _ => 0)
  have ms := costIter_monotone test step save (fun _ => 0)
  have mo : Monotone (fun n => loopIter test step n a) :=
    fun _ _ h => loopIter_monotone test step h a
  simp only [CostedKernel.loop, costSem, loopSem, Weight.expectation_iSup _ mo]
  erw [expectation_iSup_cost (I.left a) _ ml, expectation_iSup_cost (I.right a) _ mr]
  have mono : Monotone (fun n => Weight.expectation (I.right a)
      (costIter gr r.run r.cost (fun _ => 0) n)) :=
    fun _ _ h => Weight.expectation_mono_on_support _ (fun x _ => mr h x)
  erw [Algebra.OmegaSummationSemiring.add_iSup.{0} _ _ mono (fun _ _ h => ms h a),
    Algebra.OmegaSummationSemiring.add_iSup.{0} _ _
      (fun _ _ h => add_le_add (mono h) (ms h a))
      (fun _ _ h => tsum_le_tsum (fun x => mul_le_mul_left (mo h x) (pre x))),
    ENNReal.iSup_add]
  exact iSup_mono fun n => (finite n).bound a

end Amortized
namespace Resolve

variable {S X : Type} {ρ : A → Weight S} {g : S → Prop} [DecidablePred g]
  {body : S → Weight S} {out : S → Weight X} {B : A → Weight X} {T : A → Weight A}

/-- Accumulated charges while a phase remains pending. Missing mass in
the retry transition means that no further round is charged. -/
def work (T : A → Weight A) (charge : A → ℝ≥0∞) : A → ℝ≥0∞ :=
  costSem (fun _ => True) T charge (fun _ => 0)

private theorem next_charge (r : Round ρ g body out B T) (x : X)
    (fin : ∀ a, B a x ≠ ∞) (f : S → ℝ≥0∞) (off : ∀ s, ¬g s → f s = 0) (a : A) :
    Weight.expectation (ρ a) (fun s => Weight.expectation (body s) f) =
      Weight.expectation (T a) (fun b => Weight.expectation (ρ b) f) := by
  let base := fun t => if g t then (0 : Weight X) else out t
  have split : (fun t => if g t then (fun _ : X => f t) else out t) =
      fun t => base t + (fun _ => f t) := by
    funext t y
    by_cases h : g t
    · simp [base, h]
    · simp [base, h, off t h]
  have zero := r.step a (fun _ => 0)
  rw [show (fun b => Weight.bind (ρ b) (fun _ => (0 : Weight X))) = fun _ => 0 from
    funext fun _ => Weight.bind_zero _, Weight.bind_zero, add_zero] at zero
  have step := r.step a (fun t _ => f t)
  rw [split, show (fun s => Weight.bind (body s) (fun t => base t + fun _ => f t)) =
      (fun s => Weight.bind (body s) base + Weight.bind (body s) (fun t _ => f t)) from
    funext fun s => Weight.bind_add _ _ _, Weight.bind_add, zero] at step
  exact (ENNReal.add_right_inj (fin a)).mp (congrFun step x)

/-- Transport expected work through the same round equation used for
the exit law. Only the mean charge conditional on each phase is needed.
There is no termination premise. -/
theorem Round.work (r : Round ρ g body out B T) (x : X) (fin : ∀ a, B a x ≠ ∞)
    (cost : S → ℝ≥0∞) (charge : A → ℝ≥0∞)
    (mean : ∀ a, Weight.expectation (ρ a) cost = charge a) (a : A) :
    Weight.expectation (ρ a) (costSem g body cost (fun _ => 0)) = Resolve.work T charge a := by
  erw [expectation_iSup_cost (ρ a) _ (costIter_monotone g body cost (fun _ => 0))]
  unfold Resolve.work costSem
  apply iSup_congr
  intro n
  induction n generalizing a with
  | zero => exact Weight.expectation_const_zero _
  | succ n ih =>
    let f := costIter g body cost (fun _ => 0) n
    have off (s) (h : ¬g s) : f s = 0 := by
      cases n with
      | zero => rfl
      | succ n => exact costIter_succ_neg h ..
    have same := fun s hs => costIter_succ_pos (r.live a s hs) body cost (fun _ => 0) n
    have eq : Weight.expectation (ρ a) (costIter g body cost (fun _ => 0) (n+1)) =
        Weight.expectation (ρ a) (fun s => cost s + Weight.expectation (body s) f) :=
      le_antisymm (Weight.expectation_mono_on_support _ (fun s hs => (same s hs).le))
        (Weight.expectation_mono_on_support _ (fun s hs => (same s hs).ge))
    rw [eq, Weight.expectation_add_cost, mean, next_charge r x fin f off,
      costIter_succ_pos (show (fun _ : A => True) a from trivial)]
    exact congrArg (fun h => charge a + Weight.expectation (T a) h) (funext ih)

/-- A bounded solution of the work recurrence is exact when pending
mass vanishes. The error after n unfoldings is at most cap times that mass. -/
theorem Progress.work_eq (progress : Progress T) (charge V : A → ℝ≥0∞)
    (cap : ℝ≥0∞) (fin : cap ≠ ∞) (bound : ∀ a, V a ≤ cap)
    (step : ∀ a, charge a + Weight.expectation (T a) V = V a) (a : A) :
    work T charge a = V a := by
  refine le_antisymm (costSem_le_of_potential _ _ _ _ _ (fun b _ => (step b).le)
    (fun _ _ => zero_le) a) ?_
  have approx (n : Nat) (b : A) : V b ≤ work T charge b + cap * pending T n b := by
    induction n generalizing b with
    | zero => rw [pending, mul_one]; exact (bound _).trans le_add_self
    | succ n ih =>
      have le := Weight.expectation_mono_on_support (T b) (fun c _ => ih c)
      rw [Weight.expectation_add_cost, expectation_const_mul_cost] at le
      rw [← step b, pending, work, costSem_pos (show (fun _ : A => True) b from trivial), add_assoc]
      exact add_le_add le_rfl le
  have limit : V a ≤ work T charge a + cap * (⨅ n, pending T n a) := by
    rw [ENNReal.mul_iInf (fun h => (fin h).elim), ENNReal.add_iInf]
    exact le_iInf fun n => approx n a
  simpa only [progress a, mul_zero, add_zero] using limit

/-- For one word per live round, expected work is the sum of all tail
probabilities. The term at depth zero pays for the first word. -/
theorem work_unit (T : A → Weight A) (a : A) :
    work T (fun _ => 1) a = ∑' n, pending T n a := by
  rw [work, costSem, ENNReal.tsum_eq_iSup_nat]
  apply iSup_congr
  intro n
  induction n generalizing a with
  | zero => simp [costIter]
  | succ n ih =>
    rw [costIter_succ_pos (show (fun _ : A => True) a from trivial), Finset.sum_range_succ',
      pending, add_comm _ 1]
    congr 1
    rw [show costIter (fun _ : A => True) T (fun _ => 1) (fun _ => 0) n =
      (fun b => ∑ i ∈ Finset.range n, pending T i b) from funext ih]
    simp only [pending, Weight.expectation, Finset.mul_sum]
    exact Summable.tsum_finsetSum (f := fun i b => T a b * pending T i b)
      (fun _ _ => CompleteLattice.summable)

end Resolve

end Kuno.Sampling
end

/-! ## Certificates for complete programs -/

namespace Kuno.Sampling.Schedule
open Lang RelOL
variable {w : Nat} {g : Shape}

/-- A plan is for fresh input with the cursor hidden. It cannot be used as
a counting, finite-buffer or fixed-tape certificate. -/
structure Plan (source : Program w g) where
  target : Program w g
  correct : (Contract.closed (fun _ => True)).Equivalent source target

variable {p : Program w g}

/-- Restrict an unconditional schedule to the caller's input domain. -/
theorem Plan.on (plan : Plan p) (ok : Store w g → Prop) :
    (Contract.closed ok).Equivalent p plan.target :=
  fun s _ => plan.correct s trivial

/-- Compose independently checked schedules without exposing the intermediate law. -/
def Plan.follow (first : Plan p) (second : Plan first.target) : Plan p :=
  ⟨second.target, first.correct.trans second.correct⟩

open scoped ENNReal

/-- Optional word accounting for a plan. The law requires no performance
claim. A saving needs finite expected work and a terminating reference. -/
structure Plan.Saves (plan : Plan p) (ok : Store w g → Prop) (n : ℝ≥0∞) : Prop where
  total : ∀ s, ok s → Weight.IsProbability (p.law s)
  finite : ∀ s, ok s → p.words s ≠ ∞
  bound : ∀ s, ok s → plan.target.words s + n ≤ p.words s

variable {plan : Plan p} {ok : Store w g → Prop} {n m : ℝ≥0∞}

/-- Sum guaranteed savings when both stages have a cost certificate. -/
theorem Plan.Saves.follow {next : Plan plan.target}
    (first : plan.Saves ok n) (second : next.Saves ok m) :
    (plan.follow next).Saves ok (n + m) := by
  refine ⟨first.total, first.finite, fun s hs => ?_⟩
  rw [add_comm n m, ← add_assoc]
  exact (add_le_add (second.bound s hs) le_rfl).trans (first.bound s hs)

end Kuno.Sampling.Schedule
