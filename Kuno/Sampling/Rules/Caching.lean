import Kuno.Sampling.Rules.Fusion

/-!
# Serving fair bits from a private cache

The client changes state after each bit. It may keep the entire history
and use it to decide when to stop. The reference pays one word per bit.
The implementation refills on an empty cache and returns the low bit.
The occupancy is a ghost counter on the reference side.
-/

namespace Kuno.Sampling.Cache
open RelOL RelOL.Prob
open scoped ENNReal

variable {S : Type} {w : Nat} [NeZero w]

abbrev Index (S : Type) (w : Nat) := S × Fin w
abbrev State (S : Type) (w : Nat) := Index S w × Nat

def available (j : Fin w) : Nat := if j.val = 0 then w else j.val

def remaining (j : Fin w) : Fin w :=
  ⟨available j - 1, by have := NeZero.pos w; unfold available; split <;> omega⟩

/-- Split the word by division by two. The quotient is the next cache. -/
def take (client : S → Fin 2 → S) (a : Index S w) (u : Nat) : State S w :=
  ((client a.1 ⟨u % 2, Nat.mod_lt _ (by decide)⟩, remaining a.2), u / 2)

noncomputable section

def row (a : Index S w) : Weight (State S w) :=
  pushforward (fun u : Fin (2 ^ a.2.val) => (a, u.val)) (Kuno.uniform (2 ^ a.2.val))

omit [NeZero w] in
theorem row_prob (a : Index S w) : Weight.IsProbability (row a) := by
  rw [Weight.IsProbability, row, mass_pushforward]
  exact uniform_prob (by positivity)

def boundary (S : Type) (w : Nat) : Boundary (Index S w) (Index S w) (State S w) :=
  Boundary.reconstruct row row_prob

variable (client : S → Fin 2 → S)

def reference (w : Nat) [NeZero w] : CostedKernel (Index S w) (Index S w) where
  run a := pushforward (fun b => (client a.1 b, remaining a.2)) (Kuno.uniform 2)
  cost _ := 1

def cached (w : Nat) [NeZero w] : CostedKernel (State S w) (State S w) where
  run s := if s.1.2.val = 0 then
    pushforward (fun u => take client s.1 u.val) (Kuno.uniform (2 ^ w))
    else Weight.pure (take client s.1 s.2)
  cost s := if s.1.2.val = 0 then 1 else 0

private theorem split (a : Index S w) :
    Weight.bind (row a) (cached client w).run =
      Weight.bind ((reference client w).run a) row := by
  have draw : Weight.bind (row a) (cached client w).run =
      pushforward (fun u => take client a u.val) (Kuno.uniform (2 ^ available a.2)) := by
    rw [row, bind_pushforward]
    by_cases empty : a.2.val = 0
    · rw [show available a.2 = w by simp [available, empty]]
      simp only [cached, empty, ↓reduceIte]
      exact Draw.drop (by positivity : 0 < 2 ^ a.2.val) _
    · rw [show available a.2 = a.2.val by simp [available, empty]]
      simp only [cached, empty, ↓reduceIte]; rfl
  have len : 2 ^ available a.2 = 2 ^ (remaining a.2).val * 2 := by
    have pos : 0 < available a.2 := by
      unfold available
      split
      · exact NeZero.pos w
      · omega
    rw [← pow_succ, show (remaining a.2).val + 1 = available a.2 from Nat.sub_add_cancel pos]
  rw [draw, len, pushforward, Draw.fuse, Draw.move, reference, bind_pushforward]
  apply congrArg (Weight.bind _)
  funext b
  rw [row, pushforward]
  apply congrArg (Weight.bind _)
  funext u
  simp only [take, finProdFinEquiv_apply_val, Nat.add_mul_div_left _ _ (by decide : 0 < 2),
    Nat.div_eq_of_lt b.isLt, zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt]

/-- Credit is measured in words. Starting empty requires (w-1)/w of a
word of credit, so a one-bit caller cannot claim any saving. -/
def credit (j : Fin w) : ℝ≥0∞ := ((w - 1 - j.val : Nat) : ℝ≥0∞) / w

def rate (w : Nat) : ℝ≥0∞ := ((w - 1 : Nat) : ℝ≥0∞) / w

private theorem local_cost (j : Fin w) :
    (if j.val = 0 then (1 : ℝ≥0∞) else 0) + rate w + credit (remaining j) = 1 + credit j := by
  by_cases empty : j.val = 0
  · simp [credit, rate, remaining, available, empty]
  · have eq : (w-1) + (w-1-(remaining j).val) = w + (w-1-j.val) := by
      simp only [remaining, available, empty, ↓reduceIte]
      omega
    have one : (w : ℝ≥0∞) / w = 1 := ENNReal.div_self
      (by exact_mod_cast (NeZero.ne w)) (by simp)
    rw [ite_eq_right empty, zero_add, rate, credit, credit, ← one, ← ENNReal.add_div,
      ← ENNReal.add_div, ← Nat.cast_add, ← Nat.cast_add, eq]

private theorem mean_credit (a : Index S w) :
    Weight.expectation ((reference client w).run a) (fun b => credit b.2) =
      credit (remaining a.2) := by
  rw [reference, Weight.expectation_pushforward]
  change Weight.expectation (Kuno.uniform 2) (fun _ => credit (remaining a.2)) = _
  rw [Weight.expectation_const, show Weight.mass (Kuno.uniform 2) = 1 from
    uniform_prob (by decide), one_mul]

/-- The unused quotient remains uniform conditional on the updated
client state. The same transition pays for one bit of work. -/
theorem step (w : Nat) [NeZero w] :
    Amortized (boundary S w) (reference client w) (cached client w) (boundary S w)
      (reference client w).run (fun a => credit a.2) (fun a => credit a.2) (fun _ => rate w) := by
  refine ⟨⟨fun a => ?_, fun a => ?_, split client⟩, fun a => ?_⟩
  · rw [reference, Weight.IsSubprob, mass_pushforward]
    exact (uniform_prob (by decide : 0 < 2)).isSubprob
  · exact (Weight.pure_bind _ _).trans (Weight.bind_pure _).symm
  · rw [mean_credit]
    simp only [boundary, Boundary.reconstruct, row, Weight.expectation_pushforward, cached,
      Weight.expectation_pure, reference]
    erw [Weight.expectation_const _ (if a.2.val = 0 then 1 else 0),
      show Weight.mass (Kuno.uniform (2 ^ a.2.val)) = 1 from uniform_prob (by positivity), one_mul]
    exact (local_cost a.2).le

variable (go : S → Prop)

/-- The client can stop adaptively, including on an observed answer.
No restriction is imposed on the number of iterations. -/
theorem loop (w : Nat) [NeZero w] :
    Amortized (boundary S w)
      ((reference client w).loop (fun a => go a.1))
      ((cached client w).loop (fun s => go s.1.1))
      (boundary S w) (loopSem (fun a => go a.1) (reference client w).run)
      (fun a => credit a.2) (fun a => credit a.2)
      (costSem (fun a => go a.1) (reference client w).run (fun _ => rate w) (fun _ => 0)) := by
  apply (step client w).loop
  · intro a x h
    rw [Algebra.Weighted.eq_of_mem_support_pure h]
  · intro a s hs
    change s ∈ Weight.support (row a) at hs
    rw [row, pushforward, Weight.mem_support_bind_iff] at hs
    obtain ⟨_, _, eq⟩ := hs
    rw [Algebra.Weighted.eq_of_mem_support_pure eq]
  · intro a
    rw [mean_credit, credit]
    exact ENNReal.div_ne_top (by simp) (by exact_mod_cast NeZero.ne w)

private theorem empty_row (s : S) :
    row ((s, 0) : Index S w) = Weight.pure ((s, 0),0) := by
  funext x
  change pushforward (fun u : Fin 1 => (((s, 0), u.val) : State S w)) (Kuno.uniform 1) x = _
  simp [pushforward, tsum_fintype, Kuno.uniform]

/-- At every stop the client state, including any transcript, has the
same subdistribution. Unused bits remain private. -/
theorem law (w : Nat) [NeZero w] (s : S) :
    pushforward Prod.fst (((reference client w).loop (fun a => go a.1)).run (s, 0)) =
    pushforward (fun t => t.1.1) (((cached client w).loop (fun t => go t.1.1)).run ((s, 0),0)) := by
  apply (loop client go w).law.observe
  · have init := (boundary S w).row (s, 0)
    simpa only [boundary, Boundary.reconstruct, empty_row] using init
  · intro a
    change pushforward Prod.fst (Weight.pure a) = pushforward (fun t => t.1.1) (row a)
    rw [pushforward_pure, row, pushforward_pushforward, pushforward]
    exact Draw.drop (by positivity : 0 < 2 ^ a.2.val) _ |>.symm

private theorem scale_visits {X : Type} (g : X → Prop) (k : X → Weight X) (r : ℝ≥0∞) (x : X) :
    costSem g k (fun _ => r) (fun _ => 0) x =
      r * costSem g k (fun _ => 1) (fun _ => 0) x := by
  rw [costSem, costSem, ENNReal.mul_iSup]
  apply iSup_congr
  intro n
  induction n generalizing x with
  | zero => simp [costIter]
  | succ n ih =>
    by_cases h : g x
    · rw [costIter_succ_pos h, costIter_succ_pos h, mul_add, mul_one, ← expectation_const_mul_cost,
        funext ih]
    · rw [costIter_succ_neg h, costIter_succ_neg h, mul_zero]

/-- An empty cache costs at most E[N]/w + (w-1)/w words. In particular
this bound applies when N depends on earlier bits. -/
theorem adaptive (w : Nat) [NeZero w] (s : S)
    (fin : ((reference client w).loop (fun a => go a.1)).cost (s, 0) ≠ ∞) :
    ((cached client w).loop (fun t => go t.1.1)).cost ((s, 0),0) ≤
      ((reference client w).loop (fun a => go a.1)).cost (s, 0) / w + rate w := by
  let n := ((reference client w).loop (fun a => go a.1)).cost (s, 0)
  have pay := le_self_add.trans ((loop client go w).bound (s, 0))
  simp only [boundary, Boundary.reconstruct, empty_row, Weight.expectation_pure] at pay
  rw [scale_visits] at pay
  have nz : (w : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne w
  have eq : n / w + rate w * n = n := by
    rw [rate, div_eq_mul_inv, div_eq_mul_inv, mul_right_comm _ _ n,
      ← add_mul, ← one_add_mul, ← Nat.cast_one, ← Nat.cast_add,
      Nat.add_sub_cancel' (NeZero.pos w), mul_comm (w : ℝ≥0∞) n, mul_assoc,
      ENNReal.mul_inv_cancel nz (by simp), mul_one]
  apply (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top
    (show rate w ≠ ∞ from ENNReal.div_ne_top (by simp) nz) fin)).mp
  rw [add_right_comm, eq]
  exact pay

/-- Expected cost of serving n requests from a given cached state. -/
def batch (n : Nat) (s : State S w) : ℝ≥0∞ :=
  costIter (fun _ => True) (cached client w).run (cached client w).cost (fun _ => 0) n s

/-- The expected cost is exact for every initial cache content. Only
the occupancy matters for this calculation. -/
theorem batch_words (n : Nat) (s : State S w) :
    batch client n s = (((n + (w - 1 - s.1.2.val)) / w : Nat) : ℝ≥0∞) := by
  have hw := NeZero.pos w
  induction n generalizing s with
  | zero =>
    rw [batch, costIter, zero_add, Nat.div_eq_of_lt (by omega), Nat.cast_zero]
  | succ n ih =>
    have next (u : Nat) :
        batch client n (take client s.1 u) =
          (((n + (w - 1 - (remaining s.1.2).val)) / w : Nat) : ℝ≥0∞) := ih _
    rw [batch, costIter_succ_pos (show (fun _ : State S w => True) s from trivial)]
    change (cached client w).cost s +
      Weight.expectation ((cached client w).run s) (batch client n) = _
    by_cases empty : s.1.2.val = 0
    · simp only [cached, empty, ↓reduceIte, Weight.expectation_pushforward, next,
        Weight.expectation_const, show Weight.mass (Kuno.uniform (2 ^ w)) = 1 from
          uniform_prob (by positivity), one_mul, remaining, available, Nat.sub_zero,
        Nat.sub_self, Nat.add_zero]
      rw [show n + 1 + (w - 1) = n + w by omega, Nat.add_div_right n hw, Nat.cast_add,
        Nat.cast_one, add_comm]
    · simp only [cached, empty, ↓reduceIte, Weight.expectation_pure, next, zero_add,
        remaining, available]
      rw [show n + (w - 1 - (s.1.2.val - 1)) = n + 1 + (w - 1 - s.1.2.val) by omega]

/-- From empty, n bits use ceil(n/w) fresh words, including the first refill. -/
theorem empty_words (w : Nat) [NeZero w] (n : Nat) (s : S) :
    batch client n ((s,(0 : Fin w)),0) = (((n + w - 1) / w : Nat) : ℝ≥0∞) := by
  rw [batch_words, Fin.val_zero, Nat.sub_zero, Nat.add_sub_assoc (NeZero.pos w)]

end
end Kuno.Sampling.Cache

/-! ## A private answer across two loop visits

Draw two tickets at the first header. The first client may mutate memory,
stop on a sampled value, fault or diverge. Only the second visit may read
the cached ticket. A skipped second visit discards it.
-/

namespace Kuno.Sampling.Prefetch
open Lang RelOL
open RelOL.Prob hiding Cmd
open scoped ENNReal

variable {w : Nat} {g : Shape} {p : Test w g} {x r : Slot g} {c : Cmd w g}
  {v : Word w} {I L : Slots g} {s t : State w g}

def visit (x : Slot g) (v : Word w) (c : Cmd w g) : Cmd w g :=
  .seq (.uniform x (.lit v)) c

private def again (p : Test w g) (a : Cmd w g) : Cmd w g :=
  .branch p a (.op .skip)

private def pair (p : Test w g) (x r : Slot g) (v : Word w) (k : Nat)
    (c decode : Cmd w g) : Cmd w g :=
  (Fusion.pack x r v.toNat k).append (.seq c (again p (.seq decode c)))

/-- The guard sees the store after the first client has run. The second
answer is already decoded and requires only a copy. -/
def batch (p : Test w g) (x r : Slot g) (v : Word w) (c : Cmd w g) : Cmd w g :=
  pair p x r v v.toNat c (.op (.set x (.slot r)))

/-- Cache a rank of a different size. Only a second visit that hits the
incomplete block needs a new draw. -/
def recycle (p : Test w g) (x r z : Slot g) (v : Word w) (k : Nat) (c : Cmd w g) : Cmd w g :=
  pair p x r v k c (Fusion.spend x r z k (.lit v))

structure Safe (p : Test w g) (x r : Slot g) (c : Cmd w g) (I : Slots g) : Prop where
  guard : Demand.test p ⊆ I
  reads : (c.liveIn I).erase x ⊆ I
  hidden : r ∉ c.liveIn I
  stable : .slot r ∉ c.writes
  distinct : r ≠ x

private theorem active (on : p.guard s) : s.active = true :=
  (Bool.and_eq_true _ _ |>.mp on).1

-- A decoder may spend another word. Its average over the hidden rank
-- must agree with a fresh visit, conditional on the entire current state.
private structure Decoder (p : Test w g) (x r : Slot g) (v : Word w) (k : Nat)
    (c d : Cmd w g) (I : Slots g) where
  answer : State w g → Fin k → Weight (State w g)
  fresh : ∀ s, p.guard s → (visit x v c).run s = Weight.bind (Kuno.uniform k) (answer s)
  resume : ∀ s t (j : Fin k), LiveEq I s t → p.guard s → t.store.slot[r.val] = .ofNat w j.val →
    Coupled (LiveEq I) (answer s j) ((d.seq c).run t)

variable {k : Nat} {d : Cmd w g}

/-- Move a private uniform draw before an arbitrary client. The frame
theorem transports client behavior and the write check protects the cache. -/
private theorem across (safe : Safe p x r c I) (hk : 0 < k)
    (decoder : Decoder p x r v k c d I) (h : LiveEq (c.liveIn I) s t) :
    Coupled (LiveEq I) (Weight.bind (c.run s) (again p (visit x v c)).run)
      (Weight.bind (Kuno.uniform k) fun j =>
        (c.seq (again p (d.seq c))).run (Fusion.write t r (.ofNat w j.val))) := by
  let use := fun u j => if p.holds u then decoder.answer u j else Weight.pure u
  have later (u : State w g) :
      (again p (visit x v c)).run u = Weight.bind (Kuno.uniform k) (use u) := by
    by_cases on : p.guard u
    · rw [again, Cmd.run, Cmd.interpret, sem_ite_pos on]
      simp only [use, show p.holds u = true from on, ↓reduceIte]
      exact decoder.fresh u on
    · rw [again, Cmd.run, Cmd.interpret, sem_ite_neg on]
      simp only [use, show p.holds u ≠ true from on, Cmd.interpret, sem_assign]
      simp only [State.perform, Op.eval, ite_self]
      exact (Draw.drop hk _).symm
  rw [funext later, Draw.move]
  apply (Coupled.refl _).bind
  rintro j _ rfl
  have frame := (Relates.frame c I).protect (.slot r) safe.stable safe.stable
    (fun _ z => z = .ofNat w j.val)
  have init : (Fusion.write t r (.ofNat w j.val)).store.slot[r.val] = .ofNat w j.val := by
    simp [Fusion.write, Store.put]
  apply (frame s _ ⟨h.hide safe.hidden _, init⟩).bind
  rintro u z ⟨rel, saved⟩
  change Coupled (LiveEq I) (use u j) ((again p (d.seq c)).run z)
  have sync := (rel.mono safe.guard).guard
  by_cases on : p.guard u
  · simp only [use, show p.holds u = true from on, ↓reduceIte]
    conv_rhs => rw [again, Cmd.run, Cmd.interpret, sem_ite_pos (sync.mp on)]
    exact decoder.resume u z j rel on saved
  · simp only [use, show p.holds u ≠ true from on, again, Cmd.run, Cmd.interpret,
      sem_ite_neg (mt sync.mpr on), sem_assign]
    simpa [State.perform, Op.eval] using Coupled.pure rel

private theorem pair_step (safe : Safe p x r c I) (pos : 0 < v.toNat)
    (hk : 0 < k) (fit : v.toNat * k < 2 ^ w) (decoder : Decoder p x r v k c d I) :
    (visit x v c).group p ≃[I] pair p x r v k c d := by
  intro s t h
  cases on : s.active with
  | false =>
    rw [Cmd.run_stopped _ on, Cmd.run_stopped _ (h.active.symm.trans on)]
    exact Coupled.pure h
  | true =>
    have first : (visit x v c).run s = Weight.bind (Kuno.uniform v.toNat)
        (fun i => c.run (accept s x i.val)) :=
      Cmd.after_uniform (x := x) (e := .lit v) (k := .unspecified) c.run on rfl pos
    rw [Cmd.group, Cmd.run_append, first, Weight.bind_assoc, pair, Cmd.run_append]
    change Coupled _ _ ((Fusion.pack x r v.toNat k).after t _)
    rw [Fusion.after_pack _ (h.active.symm.trans on) pos hk fit]
    apply (Coupled.refl _).bind
    rintro i _ rfl
    exact across safe hk decoder ((h.mono safe.reads).accept i.val)

/-- The guarded pair of source visits and the packed iteration restore
the same live header. This also covers zero remaining visits. -/
theorem step (safe : Safe p x r c I) (pos : 0 < v.toNat)
    (fit : v.toNat * v.toNat < 2 ^ w) :
    (visit x v c).group p ≃[I] batch p x r v c := by
  refine pair_step safe pos pos fit ⟨fun s j => c.run (accept s x j.val), ?_, ?_⟩
  · intro s on
    exact Cmd.after_uniform (x := x) (e := .lit v) (k := .unspecified) c.run (active on) rfl pos
  · intro s t j h on saved
    change Coupled _ _ ((Cmd.op (.set x (.slot r))).after t c.run)
    rw [Cmd.after_op]
    apply Relates.frame
    have e := (h.mono safe.reads).put (.ofNat w j.val)
    exact e.transport rfl (by simp [State.perform, h.active.symm.trans (active on),
      Op.eval, Expr.eval, saved])

/-- Recycle a private rank across an entire visit. Rejected ranks are
resolved only after the updated guard permits the second visit. -/
theorem recycle_loop {z : Slot g} (safe : Safe p x r c I) (temp : z ∉ c.liveIn I)
    (ne : r ≠ z) (pos : 0 < v.toNat) (hk : 0 < k) (fit : v.toNat * k < 2 ^ w) :
    Cmd.loop p (visit x v c) ≃[I] Cmd.loop p (recycle p x r z v k c) := by
  refine .groupLeft (.loopEdit safe.guard (pair_step safe pos hk fit
    ⟨fun s j => Weight.bind (Fusion.redeem s x v.toNat j) c.run, ?_, ?_⟩))
  · intro s on
    change (Cmd.uniform x (.lit v)).after s c.run = _
    rw [Cmd.after_uniform (n := v.toNat) _ (active on) rfl pos]
    simp only [Fusion.redeem, apply_ite (fun μ => Weight.bind μ c.run),
      Weight.pure_bind, bind_pushforward]
    exact (Draw.recycle hk pos (fun n => c.run (accept s x n))).symm
  · intro s t j h on saved
    have spend : Fusion.Safe (c.liveIn I) x r z (.lit v) :=
      ⟨safe.hidden, temp, safe.distinct, ne, by simp [inputs]⟩
    have small := (Nat.le_mul_of_pos_left k pos).trans_lt fit
    exact (Fusion.spend_saved spend (h.mono safe.reads) (active on) small j saved pos).bind
      _ _ (Relates.frame c I)

/-- Change the number of draws and loop visits simultaneously. -/
theorem loop (safe : Safe p x r c I) (pos : 0 < v.toNat)
    (fit : v.toNat * v.toNat < 2 ^ w) :
    Cmd.loop p (visit x v c) ≃[I] Cmd.loop p (batch p x r v c) :=
  .groupLeft (.loopEdit safe.guard (step safe pos fit))

/-! ## Charging the final, possibly incomplete batch -/

noncomputable section

private def credit (p : Test w g) (d : ℝ≥0∞) (s : State w g) :=
  if p.holds s then d else 0

private theorem reserve (p : Test w g) (d : ℝ≥0∞) (a : Cmd w g) (s : State w g) :
    Weight.expectation ((again p a).run s) (credit p d) ≤ credit p d s := by
  by_cases on : p.guard s
  · have le := Weight.expectation_mono_on_support ((again p a).run s)
      (f := credit p d) (g := fun _ => d) (fun u _ => by unfold credit; split <;> simp)
    rw [Weight.expectation_const] at le
    rw [show credit p d s = d from ite_eq_left on]
    exact le.trans ((mul_le_mul_left ((again p a).subprob s) d).trans (one_mul d).le)
  · rw [again, Cmd.run, Cmd.interpret, sem_ite_neg on, Cmd.interpret, sem_assign,
      Weight.expectation_pure]
    simp [State.perform, Op.eval]

private theorem charge (free : ∀ s, c.work s = 0) (on : p.guard s) :
    drawWords w v.toNat + Weight.expectation (((visit x v c).group p).run s)
      (credit p (drawWords w v.toNat)) ≤ ((visit x v c).group p).work s := by
  have unit (t : State w g) (live : t.active = true) :
      (visit x v c).work t = drawWords w v.toNat := by
    simp only [visit, Cmd.work, live, ↓reduceIte, Expr.eval, funext free,
      Weight.expectation_const_zero, add_zero]
  have next (t : State w g) :
      (again p (visit x v c)).work t = credit p (drawWords w v.toNat) t := by
    rw [again, Cmd.work, credit]
    split
    · exact unit _ (active (p := p) (by assumption))
    · rfl
  unfold Cmd.group
  rw [Cmd.work_append, Cmd.run_append, Weight.expectation_bind, unit s (active on)]
  apply add_le_add le_rfl
  exact Weight.expectation_mono_on_support _ (fun t _ => (reserve p _ _ t).trans (next t).ge)

private theorem paid {a b : Cmd w g} (h : a ≃[I] b) (test : Demand.test p ⊆ I)
    (d : ℝ≥0∞) (cost : ∀ t, p.guard t → b.work t ≤ d)
    (income : ∀ s, p.guard s → d + Weight.expectation (a.run s) (credit p d) ≤ a.work s)
    (s : State w g) :
    2 * (Cmd.loop p b).work s ≤ (Cmd.loop p a).work s + d := by
  let V := (Cmd.loop p a).work
  let steps := costIter p.guard b.run b.work (fun _ => 0)
  have bound (n : Nat) (u t : State w g) (rel : LiveEq I u t) :
      2 * steps n t ≤ V u + credit p d u := by
    induction n generalizing u t with
    | zero => simp [steps, costIter]
    | succ n ih =>
      by_cases run : p.guard u
      · have go := (rel.mono test).guard.mp run
        have rest := (h u t rel).swap.expectation_le (fun z => 2 * steps n z)
          (fun z => V z + credit p d z) (fun y z e => ih z y e)
        rw [Weight.expectation_add_cost] at rest
        have value : V u = a.work u + Weight.expectation (a.run u) V :=
          costSem_pos run _ _ _
        unfold steps
        rw [costIter_succ_pos go, mul_add, ← expectation_const_mul_cost,
          value, show credit p d u = d from ite_eq_left run]
        refine (add_le_add (mul_le_mul_right (cost t go) 2) rest).trans ?_
        rw [two_mul]
        calc
          _ = d + Weight.expectation (a.run u) (credit p d) +
              Weight.expectation (a.run u) V + d := by ac_rfl
          _ ≤ _ := add_le_add (add_le_add (income u run) le_rfl) le_rfl
      · have off := mt (rel.mono test).guard.mpr run
        unfold steps
        rw [costIter_succ_neg off, mul_zero]
        exact zero_le
  rw [Cmd.work, costSem, ENNReal.mul_iSup]
  exact iSup_le fun n => (bound n s s (.refl I s)).trans
    (add_le_add le_rfl (by unfold credit; split <;> simp))

/-- For a client with no other word cost, each packed visit pays for two
original visits, except possibly the last. The guard may depend on the
draw, the buffer and the entire history. The price premise includes retries. -/
theorem work (safe : Safe p x r c I) (pos : 0 < v.toNat)
    (fit : v.toNat * v.toNat < 2 ^ w) (free : ∀ s, c.work s = 0)
    (price : drawWords w (v.toNat * v.toNat) ≤ drawWords w v.toNat) (s : State w g) :
    2 * (Cmd.loop p (batch p x r v c)).work s ≤
      (Cmd.loop p (visit x v c)).work s + drawWords w v.toNat := by
  rw [Cmd.work_group p (visit x v c)]
  apply paid (step safe pos fit) safe.guard _ _ (fun _ on => charge free on)
  intro t on
  have more : (again p ((Cmd.op (.set x (.slot r))).seq c)).work = fun _ => 0 := by
    funext u
    simp [again, Cmd.work, funext free]
  rw [batch, pair, Cmd.work_append]
  simp only [Fusion.pack, Cmd.work, active on, ↓reduceIte, Expr.eval, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt fit, funext free, more, Weight.expectation_const_zero, add_zero]
  exact price

end
end Kuno.Sampling.Prefetch
