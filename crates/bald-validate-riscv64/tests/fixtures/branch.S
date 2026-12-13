.text
.global _start
.type _start,@function
_start:
  bne zero,zero,.Ldone
.Lbefore:
  call compute
.Ldone:
  bltu zero,zero,.Lbefore
  .reloc ., R_RISCV_BRANCH, _start
  bne zero,zero,0
  j .Lexit
  li a0,1
.Lexit:
  li a7,93
  ecall
.size _start,.-_start
.section .note.GNU-stack,"",@progbits
