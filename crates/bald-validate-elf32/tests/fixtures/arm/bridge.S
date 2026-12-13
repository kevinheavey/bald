.syntax unified
.text
.global invoke
.type invoke,%function
#ifdef __thumb__
.thumb
.thumb_func
#else
.arm
#endif
invoke:
  push {r4,lr}
  bl compute
  pop {r4,pc}
.size invoke,.-invoke
.data
.global callback
.type callback,%object
callback:
  .word compute
  .word invoke
.size callback,.-callback
.section .note.GNU-stack,"",%progbits
