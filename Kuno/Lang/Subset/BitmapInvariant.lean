import Kuno.Lang.Subset.Bitmap
import Kuno.Lang.Subset.Search

/-! The membership table is a private suffix. Its first 64 words are
read-only masks. Every subsequent word records a group of 64 positions. -/

namespace Kuno.Subset.Bits
open Lang Lang.Programs
open Expr (lit)
local macro:max "i%" n:num : term => `(⟨$n, by decide⟩)
local macro:max "v%" n:num : term => `(Expr.slot i%$n)

variable {s : Stage} {t u z : S} {n r j : ℕ} {b w : Data} {v : Word 64}

def one (x : ℕ) := word (2^(x%64))

structure MapOk (n : ℕ) (a : List ℕ) (w : Data) : Prop where
  len : w.length = 64 + (n / 64 + 1)
  mask : ∀ x : ℕ, w[x%64]? = some (one x)
  flag : ∀ x < n, ∃ v, w[64+x/64]? = some v ∧ (v.getLsbD (x%64) = true ↔ x ∈ a)

theorem zero (n : ℕ) : MapOk n [] (masks ++ List.replicate (n / 64+1) 0) := by
  constructor
  · simp [masks]
  · intro x
    have h : x%64 < 64 := by omega
    rw [List.getElem?_append_left (by simpa [masks])]
    simp [masks, one, h]
  · intro x h
    refine ⟨0, ?_, by simp⟩
    rw [List.getElem?_append_right (by simp [masks])]
    simp [masks, show x/64 < n / 64 + 1 by omega]

private theorem one_bit (r j : ℕ) (h : j < 64) :
    (one r).getLsbD j = decide (r%64 = j) := by
  rw [one, word, BitVec.getLsbD_ofNat, Nat.testBit_two_pow, decide_eq_true h, Bool.true_and]

theorem test (v : Word 64) (x : ℕ) :
    v &&& one x = 0 ↔ v.getLsbD (x%64) = false := by
  constructor
  · intro h
    have eq := congrArg (fun z : Word 64 => z.getLsbD (x%64)) h
    rw [BitVec.getLsbD_and, one_bit _ _ (by omega)] at eq
    simpa using eq
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro j lt
    by_cases hj : x%64 = j
    · subst j
      simp [h]
    · rw [BitVec.getLsbD_and, one_bit _ _ lt]
      simp [hj]

variable {a : List ℕ}

theorem MapOk.mark (ok : MapOk n a w) (lt : r < n) (fresh : r ∉ a)
    (read : w[64 + r / 64]? = some v) :
    MapOk n (a ++ [r]) (w.set (64 + r / 64) (v + one r)) := by
  have cap : 64 + r / 64 < w.length := by rw [ok.len]; omega
  obtain ⟨z,hz,hbit⟩ := ok.flag r lt
  rw [read, Option.some.injEq] at hz
  subst z
  have free := (test v r).mpr (Bool.eq_false_iff.mpr (mt hbit.mp fresh))
  constructor
  · simpa using ok.len
  · intro x
    rw [List.getElem?_set, ite_eq_right (by omega : 64 + r / 64 ≠ x%64), ok.mask]
  · intro x hx
    obtain ⟨u,hu,bit⟩ := ok.flag x hx
    by_cases same : 64 + r / 64 = 64+x/64
    · rw [← same, read, Option.some.injEq] at hu
      subst u
      refine ⟨_, by rw [List.getElem?_set, ite_eq_left same, ite_eq_left cap], ?_⟩
      have eq : r%64 = x%64 ↔ x = r := by omega
      rw [BitVec.add_eq_or_of_and_eq_zero _ _ free, BitVec.getLsbD_or,
        one_bit _ _ (by omega), Bool.or_eq_true, bit, decide_eq_true_eq, eq]
      simp
    · refine ⟨u, by rw [List.getElem?_set, ite_eq_right same, hu], ?_⟩
      simp [bit, show x ≠ r by omega]

theorem pack_split (h : a.length ≤ b.length) (w : Data) :
    (pack a (b ++ w)).toList = (pack a b).toList ++ w := by
  simp [pack, List.drop_append_of_le_length h]

theorem aux_read (h : a.length ≤ b.length) (hit : w[j]? = some v) :
    (pack a (b ++ w))[b.length+j]? = some v := by
  rw [← Array.getElem?_toList, pack_split h, List.getElem?_append_right
    (by simp [pack_size h])]
  simpa [pack_size h]

theorem aux_write (h : a.length ≤ b.length) (w : Data) (j : ℕ) (v : Word 64) :
    (pack a (b ++ w)).setIfInBounds (b.length+j) v = pack a (b ++ w.set j v) := by
  apply Array.ext'
  rw [Array.toList_setIfInBounds, pack_split h, pack_split h,
    List.set_append_right _ _ (by simp [pack_size h])]
  simp [pack_size h]

end Kuno.Subset.Bits
