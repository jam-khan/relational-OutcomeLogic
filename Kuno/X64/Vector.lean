import Kuno.Schedule.Pack
import Kraken.X64.Parser
import Kraken.X64.SIMD

/-! A fixed-rate vectorization experiment. Two packed words yield four samples.
The proof below describes the lane operations. The memory loop is tested separately. -/

namespace Kuno.X64.Vector
open Kraken.X64 Kraken.X64.Parser

/-- RDI points to two input words per block, RSI to four output words per block.
RDX is the block count. The caller supplies disjoint input and output storage. -/
def kernel : Program := ⸨prog|
kuno_unpack_pairs:
  cmpq $0, %rdx
  je unpack_done
  vpxor %xmm1, %xmm1, %xmm1
unpack_next:
  vmovdqu (%rdi), %xmm0
  vpunpckldq %xmm1, %xmm0, %xmm2
  vpunpckhdq %xmm1, %xmm0, %xmm3
  vmovdqu %xmm2, (%rsi)
  vmovdqu %xmm3, 16(%rsi)
  addq $16, %rdi
  addq $32, %rsi
  subq $1, %rdx
  cmpq $0, %rdx
  jne unpack_next
unpack_done:
  ret
⸩

/-- Place the two halves of one word in adjacent zero-extended output cells. -/
def splitWord (x : BitVec 64) : BitVec 128 :=
  (x >>> 32) ++ (x &&& 4294967295)

theorem unpack (a b : BitVec 64) (hi : Bool) :
    BitVec.unpack 32 hi (b ++ a) 0 = splitWord (if hi then b else a) := by
  have mask : (4294967295#64) = (0#32 ++ BitVec.allOnes 32) := by decide
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  have range : List.range (128 / 32) = [0,1,2,3] := rfl
  have app (x y : BitVec 64) (n : Nat) :
      BitVec.getLsbD (w := 128) (x ++ y) n =
        if n < 64 then y.getLsbD n else x.getLsbD (n-64) := BitVec.getLsbD_append
  have maskBit (j : Nat) : (4294967295#64).getLsbD j = decide (j < 32) := by
    rw [mask, BitVec.getLsbD_append]
    rw [BitVec.getLsbD_allOnes]
    split <;> simp_all
  have large (x : BitVec 64) : 64 ≤ 32 + (i-64) → x.getLsbD (32 + (i-64)) = false :=
    BitVec.getLsbD_of_ge _ _
  have la := large a
  have lb := large b
  cases hi <;>
    simp [BitVec.unpack, BitVec.ofLanes, range, BitVec.lane, splitWord,
      -BitVec.getLsbD_eq_getElem, app, maskBit, hi'] <;> grind

open Schedule.Pack in
/-- Each unpacked pair has the exact fields returned by the packed sampler. -/
theorem packedFields (a b : U) (hi : Bool) (tail : Lang.Tape 64) :
    ∃ low high : BitVec 64,
      BitVec.unpack 32 hi (BitVec.ofFin b ++ BitVec.ofFin a) 0 = high ++ low ∧
      (out ((if hi then b else a) :: tail)).control = .done "Pair" [low, high] := by
  rw [unpack]
  cases hi <;> exact ⟨_, _, rfl, rfl⟩

end Kuno.X64.Vector
