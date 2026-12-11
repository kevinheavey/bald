; RegularLTO testcase

; ThinLTO testcase

; Check that foo is not internalized
; CHECK: define void @foo
; CHECKTHIN: define dso_local void @foo

target datalayout = "e-m:e-i64:64-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

module asm ".global patatino"
module asm ".equ patatino, foo"

declare void @patatino()

define void @foo() {
  call void @patatino()
  ret void
}
