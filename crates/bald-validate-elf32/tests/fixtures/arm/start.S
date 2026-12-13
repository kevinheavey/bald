.syntax unified
.text
.global _start
.type _start,%function
#ifdef __thumb__
.thumb
.thumb_func
#else
.arm
#endif
_start:
  bl invoke
  movs r7,#1
  svc #0
.size _start,.-_start
.section .note.GNU-stack,"",%progbits
