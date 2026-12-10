; f() should be internalized and eliminated after inlining
; CHECK-NOT: @f()

; h() should be internalized after promotion, and eliminated after inlining
; CHECK-NOT: @h.llvm.

target datalayout = "e-m:e-i64:64-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"
define i32 @g() {
  call void @f()
  call void @h()
  ret i32 0
}
define void @f() {
  ret void
}
define internal void @h() {
  ret void
}
