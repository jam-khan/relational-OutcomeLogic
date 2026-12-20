import Kuno.Finite
import RelationalOutcomeLogic.Prob.Observation

/-! The two bounded-integer trials agree on the joint decision to retry or
return a particular integer. A coupling of their original words follows. -/

namespace Kuno.Logic
open RelOL RelOL.Prob
open scoped ENNReal

variable {M n : ℕ}

/-- Reject the incomplete prefix before reducing modulo the bound. -/
def modTrial (M n x : ℕ) : Option ℕ :=
  if x < M % n then none else some (x % n)

private theorem mod_count (hn : 0 < n) (j : Fin n) :
    ((Finset.range M).filter fun x => modTrial M n x = some j.val).card = M / n := by
  let offset := if j.val < M % n then 1 else 0
  have div := Nat.mod_add_div M n
  have eq : ((Finset.range M).filter fun x => modTrial M n x = some j.val) =
      (Finset.Ico offset (M / n + offset)).image (fun i => n * i + j.val) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_Ico,
      modTrial, apply_ite (· = some j.val), reduceCtorEq, Option.some.injEq]
    constructor
    · rintro ⟨hx, h⟩
      split at h
      · contradiction
      have q : x / n ≤ M / n := Nat.div_le_div_right hx.le
      have spec := Nat.mod_add_div x n
      refine ⟨x / n, ?_, by omega⟩
      unfold offset
      split
      · have nz : x / n ≠ 0 := by
          intro z
          rw [z, Nat.mul_zero] at spec
          omega
        exact ⟨Nat.pos_of_ne_zero nz, Nat.lt_succ_of_le q⟩
      · have ne : x / n ≠ M / n := by
          intro e
          rw [e] at spec
          omega
        exact ⟨Nat.zero_le _, Nat.lt_of_le_of_ne q ne⟩
    · rintro ⟨i, ⟨lo, hi⟩, rfl⟩
      have range : M % n ≤ n * i + j.val ∧ n * i + j.val < M := by
        unfold offset at lo hi
        split at lo <;> rename_i h
        · rw [ite_eq_left h] at hi
          have := Nat.mul_le_mul_left n (by omega : i ≤ M / n)
          have := Nat.le_mul_of_pos_right n lo
          have := Nat.mod_lt M hn
          omega
        · rw [ite_eq_right h] at hi
          have bound := Nat.mul_le_mul_left n (by omega : i + 1 ≤ M / n)
          rw [Nat.mul_succ] at bound
          omega
      exact ⟨range.2, by rw [ite_eq_right (not_lt.mpr range.1), Nat.mul_add_mod,
        Nat.mod_eq_of_lt j.isLt]⟩
  have inj : Function.Injective (fun i => n * i + j.val) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left hn (Nat.add_right_cancel h)
  rw [eq, Finset.card_image_of_injective _ inj, Nat.card_Ico, Nat.add_sub_cancel]

private theorem mod_mass (y : Option ℕ) :
    pushforward (fun x : Fin M => modTrial M n x.val) (uniform M) y =
      (((Finset.range M).filter fun x => modTrial M n x = y).card : ℝ≥0∞) / M := by
  rw [pushforward_apply, Weight.mass_eq_tsum, tsum_fintype]
  simp only [Weight.restrict, uniform]
  rw [div_eq_mul_inv, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter,
    ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> rfl

/-- Couple the original words by their shared retry decision or output.
The accepted words themselves need not coincide. -/
theorem trial_pair (hM : 0 < M) (hn : 0 < n) :
    Coupled (fun i j => modTrial M n i.val = trial M n j.val) (uniform M) (uniform M) := by
  apply (coupled_observe_iff (fun i : Fin M => modTrial M n i.val)
    (fun j : Fin M => trial M n j.val)
    (ne_top_of_le_ne_top ENNReal.one_ne_top (uniform_prob hM).isSubprob)).mpr
  change _ = first M n
  funext y
  cases y with
  | none =>
    have rejected : ((Finset.range M).filter fun x => modTrial M n x = none) =
        Finset.range (M % n) := by
      ext x
      rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range, modTrial]
      have := Nat.mod_le M n
      split <;> simp <;> omega
    rw [mod_mass, rejected, Finset.card_range, first_split hM hn, retry_rate hM]
    simp [pushforward, report]
  | some j =>
    by_cases hj : j < n
    · rw [mod_mass, mod_count hn ⟨j, hj⟩, first_some ⟨j, hj⟩, hits_apply hM]
    · have l (x : Fin M) : some j ≠ modTrial M n x.val := by
        unfold modTrial
        split <;> simp
        have := Nat.mod_lt x.val hn
        omega
      have r (x : Fin M) : some j ≠ trial M n x.val := by
        unfold trial
        split <;> simp
        have := high_lt x.isLt hn
        omega
      simp [first, pushforward, l, r]

end Kuno.Logic
