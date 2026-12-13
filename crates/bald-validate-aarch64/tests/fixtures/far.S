.section .fini,"ax",%progbits
.p2align 2
.global far
.type far,%function
far:
  mov w0,#42
  ret
.size far,.-far
.global alt
.type alt,%function
alt:
  mov w0,#70
  ret
.size alt,.-alt
.section .note.GNU-stack,"",%progbits
