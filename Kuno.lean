import Kuno.Batch
import Kuno.Compiler.Alias
import Kuno.Compiler.Law
import Kuno.Compiler.Recovery
import Kuno.Compiler.Shuffle
import Kuno.Compiler.Subset
import Kuno.Compiler.Weighted
import Kuno.Lang.Tuned
import Kuno.Lang.Transfer
import Kuno.Logic
import Kuno.Recycle
import Kuno.Schedule.Pack
import Kuno.Schedule.Recipe
import Kuno.Schedule.Weighted
import Kuno.X64.Batch
import Kuno.X64.Recycle
import Kuno.X64.Vector

/-!
# Kuno samplers from source to Kraken x86-64

`Kuno.Alias.compiled` connects exact integer alias tables to scheduled draws.
`Kuno.Subset.compiled` certifies the uniform subset laws of Algorithm R and Floyd.
`Kuno.Shuffle.compiled` connects three resumable shuffles to uniform permutations.
`Kuno.Speculative.ranked_compiled` removes the independent recovery ticket.
`Kuno.Lang.Programs.Weighted.Blocks.compiled` certifies compressed inverse
tables for finite buffers, while `Blocks.fresh` also handles changed thresholds.

`Kuno.Rewrite` supplies composition of observed laws for bounded adaptive clients.
`Kuno.Logic.proves_iff_transcript` connects pRelOL proofs to the same clients.
`Kuno.Schedule.modMultiply_compiled` transfers the rejection-loop
rewrite to decoded machine answers, and
`Kuno.Schedule.Pack.improves` certifies one word saved per permitted call.

`Kuno.Compiler.compile_decode` proves per-tape correctness of generated code.
`Kuno.Compiler.rank_fused` connects a source rewrite to two compiled functions
and their common finite law. `Kuno.Schedule.Artifact.correct` lifts a schedule
to the original ABI. `Kuno.Schedule.Artifact.scratch_correct` preserves the
decoded result while allowing private scalar slots to differ on exit.
`Kuno.Schedule.Pack.compiled` permits a different cursor
under an explicit distributional contract. The proofs below concern the
independent hand translations.

The observer sees an integer, or a pair encoded by its mixed-radix rank,
and can distinguish exhaustion. The machine contract also fixes the cursor
for each tape. No random source or probability measure is built into Kraken.
-/

open RelOL RelOL.Prob
open scoped ENNReal
open Kraken.X64 Kraken.X64.SysV
open Std.ExtHashMap

namespace Kuno.X64

abbrev Tape := List (Fin W)
abbrev Registers := ℕ × ℕ

/-- Distinguish the all-ones sentinel before interpreting the packed lanes. -/
def decode (read : ℕ → ℕ) (r : Registers) : Option ℕ :=
  if r.1 = W - 1 then none else some (read r.1)

def encode (r : Answer) : Registers := (r.1.getD (W - 1), r.2)

/-- First register and cursor as observed by the caller. -/
def abi (R : Mem 64 → Prop) (ra : Int64) (r : Registers) (t s : MachineData) : Prop :=
  SysV.Ret 0 R ra t s ∧ s.dmem = t.dmem ∧
    s.regs.rax.toNat = r.1 ∧ s.regs.rdx.toNat = r.2

noncomputable section

/-- A law over the same register values as in the assembly contract. -/
def observed (regs : Tape → Registers) (read : ℕ → ℕ) (k : ℕ) :=
  pushforward (fun xs => decode read (regs xs)) (iid (uniform W) k)

structure TapeLaw (n : ℕ) (read : ℕ → ℕ) (regs : Tape → Registers) : Prop where
  per_tape : ∀ xs, (decode read (regs xs), (regs xs).2) = scan n 0 xs
  exhausted : ∀ k, observed regs read k none = (1 - Weight.mass (hits W n)) ^ k
  samples : ∀ k (j : Fin n), observed regs read k (some j.val) =
    (∑ l ∈ Finset.range k, (1 - Weight.mass (hits W n)) ^ l) * (((W / n : ℕ) : ℝ≥0∞) / W)

private theorem law {n : ℕ} (hn : 0 < n) (read : ℕ → ℕ) (regs : Tape → Registers)
    (per : ∀ xs, (decode read (regs xs), (regs xs).2) = scan n 0 xs) :
    TapeLaw n read regs := by
  have eq (k : ℕ) : observed regs read k = tapeLaw W n 0 k := by
    have e : (fun xs => decode read (regs xs)) = (fun xs => (scan n 0 xs).1) :=
      funext fun xs => congrArg Prod.fst (per xs)
    rw [observed, e]
    rfl
  refine ⟨per, fun k => ?_, fun k j => ?_⟩
  · rw [eq, tape_exhaustion (by decide : 0 < W) hn]
  · rw [eq, tape_success (by decide : 0 < W)]

/-- A single deterministic register function meets both the SysV specification
for every layout and the exact finite distribution for every tape length. -/
theorem mul_distribution {n : ℕ} (hn : 0 < n) (fit : n < W) :
    ∃ regs : Tape → Registers, TapeLaw n id regs ∧
      ∀ (layout : Kraken.WellFormedLayout kernels) (xs : Tape) (R : Mem 64 → Prop) (ra : Int64),
        letI := layout
        CallSpec kernels (some "kuno_mul") ra
          (fun t => SysV.Call 0 R ra t ∧ Input n xs t) (abi R ra (regs xs)) := by
  refine ⟨fun xs => encode (scan n 0 xs), law hn _ _ ?_, ?_⟩
  · intro xs
    have h := scan_spec hn 0 xs
    cases e : scan n 0 xs with
    | mk out i =>
      cases out with
      | none => simp [decode, encode]
      | some x =>
        simp only [e] at h
        have hx : x < n := h.2.2
        change ((if x = W - 1 then none else some x), i) = _
        rw [ite_eq_right (by omega : x ≠ W - 1)]
  · intro layout xs R ra
    exact mul_correct n xs R ra

def rank (b r : ℕ) := r / 2 ^ 32 + b * (r % 2 ^ 32)

/-- The packed x86 return decodes to the product-bound trial used by
`batch_law`. The two lanes and the exhaustion sentinel are disjoint. -/
theorem batch_distribution {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (fa : a < 2 ^ 32) (fb : b < 2 ^ 32) :
    ∃ regs : Tape → Registers, TapeLaw (a * b) (rank b) regs ∧
      ∀ (layout : Kraken.WellFormedLayout kernels) (xs : Tape) (R : Mem 64 → Prop) (ra : Int64),
        letI := layout
        CallSpec kernels (some "kuno_batch") ra
          (fun t => SysV.Call 0 R ra t ∧ BatchInput a b xs t) (abi R ra (regs xs)) := by
  have pos := Nat.mul_pos ha hb
  refine ⟨fun xs => encode (packRank b (scan (a * b) 0 xs)), law pos _ _ ?_, ?_⟩
  · intro xs
    have h := scan_spec pos 0 xs
    cases e : scan (a * b) 0 xs with
    | mk out i =>
      cases out with
      | none => simp [decode, encode, packRank]
      | some x =>
        simp only [e] at h
        have hx : x < a * b := h.2.2
        have lo := (Nat.div_lt_iff_lt_mul hb).mpr hx
        have hi := Nat.mod_lt x hb
        obtain ⟨low, high, lt⟩ := pack_spec (i := x / b) (j := x % b) (by omega) (by omega)
        change ((if pack (x / b) (x % b) = W - 1 then none
          else some (rank b (pack (x / b) (x % b)))), i) = _
        rw [ite_eq_right lt.ne, rank, high, low, Nat.mod_add_div]
  · intro layout xs R ra
    exact batch_correct a b xs R ra

/-- The actual pair of SysV registers supplies both the public decision and
the private value for the next step. The reservoir size is recomputed by the
caller from the old size, the bound, and the decision. -/
theorem recycle_distribution {H : Type} {size : H → ℕ} (bound : H → ℕ)
    (pos : ∀ h, 0 < bound h) (fit : ∀ h, bound h < W)
    (μ : Weight (H × ℕ)) (inv : UniformState size μ) :
    ∃ regs : H × ℕ → Registers,
      UniformState (remaining size bound)
        (pushforward (fun p => ((p.1, decode id (regs p)), (regs p).2)) μ) ∧
      ∀ (layout : Kraken.WellFormedLayout kernels) (h : H) (R : Mem 64 → Prop) (ra : Int64),
        letI := layout
        CallSpec kernels (some "kuno_recycle") ra
          (fun t => SysV.Call 0 R ra t ∧ t.regs.rsi.toNat = size h ∧
            t.regs.rdx.toNat = bound h ∧ t.regs.rdi.toNat < size h)
          (fun t => abi R ra (regs (h, t.regs.rdi.toNat)) t) := by
  let regs := fun p : H × ℕ => encode (recycle (size p.1) (bound p.1) p.2)
  refine ⟨regs, ?_, ?_⟩
  · have eq : (fun p => ((p.1, decode id (regs p)), (regs p).2)) = reveal size bound := by
      funext ⟨h, u⟩
      have ne : u % bound h ≠ W - 1 := by
        have := Nat.mod_lt u (pos h)
        have := fit h
        omega
      simp only [regs, encode, reveal, recycle]
      split
      · change ((h, if u % bound h = W - 1 then none else some (u % bound h)), u / bound h) = _
        rw [ite_eq_right ne]
      · simp [decode]
    rw [eq]
    exact inv.step bound pos
  · intro layout h R ra
    have correct := recycle_correct R ra
    rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl] at correct ⊢
    rintro t ⟨hc, hm, hn, hu⟩
    have step := correct t ⟨hc, hn.symm ▸ pos h, hm.symm ▸ hu⟩
    rw [hm, hn] at step
    exact step

end
end Kuno.X64
