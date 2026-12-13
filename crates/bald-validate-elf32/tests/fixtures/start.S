.text
.global _start
.type _start,@function
_start:
  call compute@PLT
  mov %eax,%ebx
  mov $1,%eax
  int $0x80
.size _start,.-_start
.data
.globl edges
.type edges,@object
edges:
  .long table - 4
  .long table + 0x7fffffff
  .long table + 0x80000000
  .long table + 0xffffffff
  .long compute - .
.size edges,.-edges
.section .note.GNU-stack,"",@progbits
