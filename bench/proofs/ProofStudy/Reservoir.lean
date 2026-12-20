import Kuno.Samplers.Recycling
import ProofStudy.Observations

/-!
A caller observes every request outcome (including rejections) and the residual
width. It may stop, change the next bound or replenish the reservoir. Compare
fresh sampling at each request with retaining the hidden digit across requests.
-/

namespace Kuno.Study.Reservoir
open RelOL RelOL.Prob Logic
open Generic (Derives)
open scoped ENNReal
noncomputable section

structure View where
  history : List (Option ℕ)
  size : ℕ

abbrev State := View × ℕ

/-- A radix of one adds no randomness. The bound is chosen after replenishment. -/
structure Policy where
  live : View → Prop
  radix : View → ℕ
  bound : View → ℕ
  digit : ∀ h, 0 < radix h
  pos : ∀ h, 0 < bound h

def seed (h : View) : Weight State := redraw View.size (h,0)

def expand (p : Policy) (h : View) : View := {h with size := h.size * p.radix h}

def append (p : Policy) (s : State) : Weight State :=
  pushforward (fun x : Fin (p.radix s.1) => (expand p s.1, p.radix s.1 * s.2 + x.val))
    (uniform (p.radix s.1))

def record (p : Policy) (z : View × Option ℕ) : View :=
  ⟨z.2 :: z.1.history, remaining View.size p.bound z⟩

def take (p : Policy) (s : State) : State :=
  let z := reveal View.size p.bound s
  (record p z.1, z.2)

def pick (p : Policy) (h : View) : Weight View :=
  pushforward (fun s => (take p s).1) (seed h)

def slow (p : Policy) : Cmd View :=
  .seq (.act (fun h => Weight.pure (expand p h))) (.act (pick p))

def fast (p : Policy) : Cmd State :=
  .seq (.act (append p)) (.act (fun s => Weight.pure (take p s)))

/-- Both the public transcript and the conditional law needed by a private
continuation. Diverging paths have zero exit mass on each side. -/
def Goal : Prop := ∀ (p : Policy) (h : View),
  Weight.bind (seed h) (loopSem (fun s => p.live s.1) (sem (fast p))) =
    Weight.bind (loopSem p.live (sem (slow p)) h) seed

theorem seed_support (h : View) (s : State) (hs : s ∈ Weight.support (seed h)) :
    s.1 = h ∧ s.2 < h.size := by
  rw [seed, redraw, pushforward, Weight.mem_support_bind_iff] at hs
  obtain ⟨i, _, hit⟩ := hs
  obtain rfl : s = (h, i.val) := Algebra.Weighted.eq_of_mem_support_pure hit
  exact ⟨rfl, i.isLt⟩

theorem guard (p : Policy) (h : View) (s : State) (hs : s ∈ Weight.support (seed h)) :
    p.live h ↔ p.live s.1 := by rw [(seed_support h s hs).1]

private theorem uniform_fin (m : ℕ) : uniform m = flat (Fin m) := by
  funext x
  simp [uniform, flat]

/-- Growing a uniform reservoir by one independent digit is a single
uniform ticket of product width. -/
theorem grow (p : Policy) (h : View) :
    Weight.bind (seed h) (append p) = Weight.bind (Weight.pure (expand p h)) seed := by
  let e : Fin h.size × Fin (p.radix h) ≃ Fin (h.size * p.radix h) := finProdFinEquiv
  have eq : pushforward e (flat _) = flat _ :=
    pushforward_equiv e (fun _ => by simp only [flat, Fintype.card_congr e])
  rw [Weight.pure_bind, seed, seed, redraw, redraw, bind_pushforward]
  simp only [append, uniform_fin]
  unfold expand
  rw [← eq, pushforward_pushforward, pushforward, flat_product]
  simp only [Nat.add_comm]
  rfl

/-- Unlike a pointwise coupling, the invariant retains conditional weights. -/
theorem split (p : Policy) (h : View) :
    Weight.bind (seed h) (fun s => Weight.pure (take p s)) = Weight.bind (pick p h) seed := by
  have init : UniformState View.size (seed h) := by
    have init := (fresh_uniform h.size).forget (fun _ => h) View.size (fun _ => rfl)
    rw [fresh, pushforward_pushforward] at init
    exact init
  have law := (init.step p.bound p.pos).forget (record p) View.size (fun _ => rfl)
  rw [pushforward_pushforward] at law
  have same : Weight.bind (pushforward (take p) (seed h)) (redraw View.size) =
      pushforward (take p) (seed h) := redraw_eq_iff.mpr law
  rw [bind_pushforward] at same
  rw [pick, bind_pushforward]
  exact same.symm

namespace Direct

theorem correct : Goal := by
  intro p h
  refine bind_loopSem_reconstruction seed _ _ _ _ (guard p) ?_ h
  intro a _
  change Weight.bind (seed a) (fun s => Weight.bind (append p s)
    (fun z => Weight.pure (take p z))) =
      Weight.bind (Weight.bind (Weight.pure (expand p a)) (pick p)) seed
  rw [← Weight.bind_assoc, grow, Weight.pure_bind, Weight.pure_bind, split]

end Direct

namespace Relational
open Generic (both onSupport)

/-- Derive the reconstruction loop rule from pRelOL's split and sum rules.
The reference guard partitions its distribution. The same partition works
for the implementation because the private states agree on the guard. -/
theorem while_lifted {A B : Type} {g : A → Prop} {k : B → Prop} {c : Cmd A} {d : Cmd B}
    {R : A → Weight B} (sync : ∀ a b, b ∈ Weight.support (R a) → (g a ↔ k b))
    (body : Derives (lifted R) c d (lifted R)) :
    Derives (lifted R) (.while g c) (.while k d) (lifted R) := by
  let act := both (lifted R) (onSupport g k)
  let done := both (lifted R) (onSupport (fun a => ¬g a) (fun b => ¬k b))
  have : Generic.SumClosed (lifted R) := ⟨Generic.SumConverges.lifted R⟩
  refine Derives.post (Derives.while_closed (A := act) (E := done) ?_
    (fun _ _ h => h.2) (fun _ _ h => h.2) (body.pre (fun _ _ h => h.1))) (fun _ _ h => h.1)
  rintro μ ν rfl
  have part (u : A → Prop) (v : B → Prop)
      (agree : ∀ a b, b ∈ Weight.support (R a) → (u a ↔ v b)) :
      both (lifted R) (onSupport u v) (OutcomeModel.filter u μ)
        (Weight.bind (OutcomeModel.filter u μ) R) := by
    have hu := OutcomeModel.supportedIn_filter u μ
    refine ⟨rfl, hu, (supportedIn_iff _ _).mpr ?_⟩
    intro b hb
    rw [Weight.mem_support_bind_iff] at hb
    obtain ⟨a, ha, hab⟩ := hb
    exact (agree a b hab).mp ((supportedIn_iff _ _).mp hu a ha)
  refine ⟨_, _, _, _, (OutcomeModel.filter_partition g μ).symm, ?_, part g k sync,
    part _ _ (fun a b hb => not_congr (sync a b hb))⟩
  exact (congrArg (fun x => OutcomeModel.bind x R) (OutcomeModel.filter_partition g μ).symm).trans
    (OutcomeModel.add_bind _ _ _)

theorem derivation (p : Policy) :
    Derives (lifted seed) (.while p.live (slow p))
      (.while (fun s => p.live s.1) (fast p)) (lifted seed) :=
  while_lifted (guard p) ((Derives.lifted_act (grow p)).seq (Derives.lifted_act (split p)))

theorem correct : Goal := fun p => quad_lifted_iff.mp (derivation p).sound

end Relational

private theorem slow_step (p : Policy) (h : View) :
    sem (slow p) h = pick p (expand p h) :=
  Weight.pure_bind (expand p h) (pick p)

theorem progress (p : Policy) (h t : View) (ht : t ∈ Weight.support (sem (slow p) h)) :
    0 < t.size ∧ t.history.length = h.history.length + 1 := by
  rw [slow_step, pick, pushforward, Weight.mem_support_bind_iff] at ht
  obtain ⟨s, hs, hit⟩ := ht
  obtain rfl : t = (take p s).1 := Algebra.Weighted.eq_of_mem_support_pure hit
  have within : s.2 < s.1.size := by
    obtain ⟨eq, lt⟩ := seed_support _ _ hs
    rwa [eq]
  have yes := (inverse_step (m := s.1.size) (u := s.2) (p.pos s.1)
    (recycle s.1.size (p.bound s.1) s.2).1).mp ⟨within, rfl⟩
  refine ⟨Nat.zero_lt_of_lt yes.1, ?_⟩
  change s.1.history.length + 1 = _
  rw [(seed_support _ _ hs).1]
  rfl

/-- A public caller sees the exact same transcript, including every rejection.
The seed is normalized at every reachable exit. -/
theorem visible (proof : Goal) (p : Policy) (h : View) (pos : 0 < h.size) :
    pushforward Prod.fst (Weight.bind (seed h) (loopSem (fun s => p.live s.1) (sem (fast p)))) =
      loopSem p.live (sem (slow p)) h := by
  rw [proof p h, pushforward_bind]
  refine Eq.trans ?_ (Weight.bind_pure (loopSem p.live (sem (slow p)) h))
  apply Weight.bind_congr_on_support
  intro t ht
  have n := (loopSem_support_invariant p.live (sem (slow p)) (fun v => 0 < v.size)
    (fun a _ _ b hb => (progress p a b hb).1) h pos t ht).1
  rw [seed, redraw, pushforward_pushforward, pushforward]
  exact Weight.bind_const_of_isProbability (uniform t.size) (uniform_prob n) (Weight.pure t)

/-- The equality cannot be vacuous for a policy with a finite request budget. -/
theorem total (proof : Goal) (p : Policy) (cap : ℕ)
    (limit : ∀ h, p.live h → h.history.length < cap) (h : View) (pos : 0 < h.size) :
    Weight.IsProbability
      (Weight.bind (seed h) (loopSem (fun s => p.live s.1) (sem (fast p)))) := by
  rw [Weight.IsProbability, ← mass_pushforward Prod.fst, visible proof p h pos]
  suffices ∀ k (t : View), 0 < t.size → cap ≤ t.history.length + k →
      Weight.mass (loopSem p.live (sem (slow p)) t) = 1 from this cap h pos (by omega)
  intro k
  induction k with
  | zero =>
    intro t _ le
    rw [loopSem_neg (fun yes => by have := limit t yes; omega), Weight.mass_pure]
  | succ k ih =>
    intro t ht le
    by_cases active : p.live t
    · rw [loopSem_pos active, Weight.mass_bind_of_isProbability]
      · rw [slow_step, pick, mass_pushforward, seed, redraw, mass_pushforward]
        exact uniform_prob (Nat.mul_pos ht (p.digit t))
      · intro u hu
        obtain ⟨pos', len⟩ := progress p t u hu
        exact ih u pos' (by omega)
    · rw [loopSem_neg active, Weight.mass_pure]

namespace Counterexample

-- Two successive bounds of two. A faulty implementation copies the emitted
-- low bit into the next reservoir in place of the independent quotient.
def stream (copy : Bool) (x : Fin 4) :=
  let first := recycle 4 2 x
  (first.1, (recycle 2 2 (if copy then x.val % 2 else first.2)).1)

theorem marginals :
    pushforward (fun x => (stream false x).1) (flat _) =
      pushforward (fun x => (stream true x).1) (flat _) ∧
    pushforward (fun x => (stream false x).2) (flat _) =
      pushforward (fun x => (stream true x).2) (flat _) := by
  refine ⟨rfl, ?_⟩
  let e := Equiv.swap (1 : Fin 4) 2
  have same : ∀ x, (stream false x).2 = (stream true (e x)).2 := by decide
  rw [funext same, ← pushforward_pushforward e (fun x => (stream true x).2),
    pushforward_equiv (μ := flat _) (ν := flat _) e (fun _ => rfl)]

theorem joint : pushforward (stream false) (flat _) ≠ pushforward (stream true) (flat _) :=
  Separates.ne ⟨(some 0, some 1), 2, by decide, by decide⟩

end Counterexample

namespace Demo

/-- Draw from four choices, then use a rejection to request a fresh byte
and try a different bound. The successful branch needs no new digit. -/
def policy : Policy where
  live h := h.history.length < 2
  radix h := if h.history = [none] then 256 else 1
  bound h := if h.history = [] then 4 else if h.history = [none] then 5 else 3
  digit _ := by split <;> decide
  pos _ := by split_ifs <;> decide

def start : View := ⟨[], 14⟩

example : (take policy (start, 13)).1.history = [none] ∧
    (expand policy (take policy (start, 13)).1).size = 512 ∧
    (expand policy (take policy (start, 11)).1).size = 3 := by decide

example : Weight.IsProbability (Weight.bind (seed start)
    (loopSem (fun s => policy.live s.1) (sem (fast policy)))) :=
  total Direct.correct policy 2 (fun _ h => h) start (by decide)

example : pushforward Prod.fst (Weight.bind (seed start)
    (loopSem (fun s => policy.live s.1) (sem (fast policy)))) =
    loopSem policy.live (sem (slow policy)) start :=
  visible Relational.correct policy start (by decide)

end Demo

end
end Kuno.Study.Reservoir
