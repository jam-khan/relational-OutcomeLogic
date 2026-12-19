import Kraken.X64.Parser

/-!
# Hand-written x86-64 System V routines

Keeping the input assembly in a Lean quotation makes it a tracked Lake build
input. `scripts/KunoGate.lean` checks the AT&T printer and emits the listing.
-/

open Kraken.X64 Kraken.X64.Parser

namespace Kuno.X64

/-- Two tape readers, their shared exhaustion return, and the reservoir split. -/
def kernels : Program := ⸨prog|
kuno_mul:
  movq %rdx, %r9
  xorq %r8, %r8
mul_next:
  cmpq %rsi, %r8
  jae tape_end
  movq (%rdi,%r8,8), %rax
  incq %r8
  mulq %r9
  cmpq %rcx, %rax
  jb mul_next
  movq %rdx, %rax
  movq %r8, %rdx
  ret

kuno_batch:
  movq %rdx, %r9
  xorq %r10, %r10
batch_next:
  cmpq %rsi, %r10
  jae tape_end
  movq (%rdi,%r10,8), %rax
  incq %r10
  mulq %r9
  movq %rdx, %r11
  mulq %rcx
  cmpq %r8, %rax
  jb batch_next
  shlq $32, %rdx
  movq %r11, %rax
  orq %rdx, %rax
  movq %r10, %rdx
  ret

tape_end:
  movq $-1, %rax
  movq %rsi, %rdx
  ret

kuno_recycle:
  movq %rdx, %rcx
  movq %rsi, %rax
  xorq %rdx, %rdx
  divq %rcx
  subq %rdx, %rsi
  cmpq %rsi, %rdi
  jae recycled_tail
  movq %rdi, %rax
  xorq %rdx, %rdx
  divq %rcx
  movq %rax, %r8
  movq %rdx, %rax
  movq %r8, %rdx
  ret
recycled_tail:
  movq $-1, %rax
  movq %rdi, %rdx
  subq %rsi, %rdx
  ret⸩

end Kuno.X64
