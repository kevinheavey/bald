.text
.global _start
.type _start,%function
_start:
#ifdef __arm__
.syntax unified
.arm
  bl digest
  mov r0,#1
  movw r1,:lower16:results
  movt r1,:upper16:results
  mov r2,#RESULT_BYTES
  mov r7,#4
  svc #0
  mov r0,#0
  mov r7,#1
  svc #0
#else
  and $-16,%esp
  call digest
  mov $1,%ebx
  mov $results,%ecx
  mov $RESULT_BYTES,%edx
  mov $4,%eax
  int $0x80
  xor %ebx,%ebx
  mov $1,%eax
  int $0x80
#endif
.size _start,.-_start
.section .rodata,"a",%progbits
.globl payload
.type payload,%object
payload:
.incbin "payload"
.size payload,.-payload
.section .note.GNU-stack,"",%progbits
