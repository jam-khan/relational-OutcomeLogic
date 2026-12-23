import Kuno.Sampling.Cost
import Kuno.Sampling.Rules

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
