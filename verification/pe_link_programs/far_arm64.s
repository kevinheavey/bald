// Branches of each kind across 144 MB, to code that branches back.
// The program exits with 23.
 .section .text,"xr"
 .globl start
 .p2align 2
start:
 stp x29,x30,[sp,#-16]!
 mov w0,#0
 bl far
 bl far
 mov w1,w0
 cbz wzr, cond
back:
 tbz wzr,#0, cond2
back2:
 b tail
 .globl back
 .globl back2
 .section .gap,"xb"
 .globl gap
gap: .space 0x9000000
 .section .far,"xr"
 .p2align 2
 .globl far
far: add w0,w0,#10
 ret
 .globl cond
cond: add w1,w1,#1
 b back
 .globl cond2
cond2: add w1,w1,#2
 b back2
 .globl tail
tail: mov w0,w1
 b ExitProcess
