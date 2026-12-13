.text
.global _start
.type _start,%function
_start:
 bl alt
 bl alt
 bl far
 mov x8,#93
 svc #0
.size _start,.-_start
.section .note.GNU-stack,"",%progbits
.section .rodata,"a",%progbits
.byte 7
