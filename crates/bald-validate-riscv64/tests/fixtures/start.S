.text
.global _start
.type _start,@function
_start:
#ifdef __riscv_compressed
  li a0,0
  bnez a0,.Lskip
#endif
  call choose
#ifdef __riscv_compressed
  j .Lexit
.Lskip:
  li a0,1
.Lexit:
#endif
  li a7,93
  ecall
.size _start,.-_start
.p2align 4
.global choose
.type choose,@function
choose:
  bne zero,zero,_start
  tail compute
.size choose,.-choose
.section .note.GNU-stack,"",@progbits
