.text
.global _start
.type _start,%function
_start:
#ifdef PROFILE_BTI
  hint #34
#endif
  bl choose
  mov x8,#93
  svc #0
.size _start,.-_start
.global choose
.type choose,%function
choose:
#ifdef PROFILE_BTI
  hint #34
#endif
  b compute
.size choose,.-choose
.section .note.GNU-stack,"",%progbits

#ifdef PROFILE_BTI
.section .note.gnu.property,"a",%note
.p2align 3
.word 4,16,5
.asciz "GNU"
.word 0xc0000000,4,1,0
#endif
