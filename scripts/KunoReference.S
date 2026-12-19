kuno_mod:
  movq %rdx, %r9
  xorq %r8, %r8
mod_next:
  cmpq %rsi, %r8
  jae tape_end
  movq (%rdi,%r8,8), %rax
  incq %r8
  cmpq %rcx, %rax
  jb mod_next
  xorq %rdx, %rdx
  divq %r9
  movq %rdx, %rax
  movq %r8, %rdx
  ret

kuno_geo:
  xorq %r8, %r8
geo_next:
  cmpq %rsi, %r8
  jae tape_end
  movq (%rdi,%r8,8), %rcx
  incq %r8
  testq %rcx, %rcx
  jz geo_next
  bsfq %rcx, %rax
  leaq -1(%r8), %rdx
  shlq $6, %rdx
  addq %rdx, %rax
  movq %r8, %rdx
  ret

kuno_cdf:
  xorq %rax, %rax
cdf_next:
  cmpq %rsi, %rax
  jae cdf_end
  movq (%rdi,%rax,8), %r8
  cmpq %r8, %rdx
  jb cdf_found
  subq %r8, %rdx
  incq %rax
  jmp cdf_next
cdf_end:
  movq $-1, %rax
cdf_found:
  ret

kuno_search:
  xorq %rax, %rax
  movq %rsi, %rcx
search_next:
  cmpq %rcx, %rax
  jae search_done
  leaq (%rax,%rcx), %r8
  shrq $1, %r8
  cmpq (%rdi,%r8,8), %rdx
  jb search_left
  leaq 1(%r8), %rax
  jmp search_next
search_left:
  movq %r8, %rcx
  jmp search_next
search_done:
  testq %rax, %rax
  jz search_first
  subq -8(%rdi,%rax,8), %rdx
search_first:
  cmpq %rsi, %rax
  jae cdf_end
  ret

kuno_alias:
  movq %rdx, %rcx
  andq %rsi, %rdx
  shrq $32, %rcx
  movq %rdx, %r8
  shlq $4, %r8
  movq %rdx, %rax
  cmpq (%rdi,%r8), %rcx
  jb alias_done
  movq 8(%rdi,%r8), %rax
alias_done:
  ret

kuno_dice:
  xorq %rax, %rax
  xorq %rdx, %rdx
  movq $1, %r8
  cmpq $1, %rsi
  je dice_done
dice_next:
  cmpq $64, %rdx
  je dice_end
  incq %rdx
  addq %r8, %r8
  shrq $1, %rdi
  adcq %rax, %rax
  cmpq %rsi, %r8
  jb dice_next
  cmpq %rsi, %rax
  jb dice_done
  subq %rsi, %r8
  subq %rsi, %rax
  jmp dice_next
dice_end:
  movq $-1, %rax
dice_done:
  ret

kuno_shuffle:
  movq %rdx, %r8
  xorq %r9, %r9
shuffle_next:
  cmpq $1, %rsi
  jbe shuffle_done
  cmpq %rcx, %r9
  jae shuffle_done
  movq (%r8,%r9,8), %rax
  incq %r9
  mulq %rsi
  movq %rdx, %r11
  cmpq %rsi, %rax
  jae shuffle_swap
  movq %rax, %r10
  movq %rsi, %rax
  negq %rax
  xorq %rdx, %rdx
  divq %rsi
  cmpq %rdx, %r10
  jb shuffle_next
shuffle_swap:
  decq %rsi
  movq (%rdi,%rsi,8), %rax
  movq (%rdi,%r11,8), %r10
  movq %r10, (%rdi,%rsi,8)
  movq %rax, (%rdi,%r11,8)
  jmp shuffle_next
shuffle_done:
  movq %rsi, %rax
  movq %r9, %rdx
  ret
