target datalayout = "e-m:e-i64:64-f80:128-n8:16:32:64-S128"

@bar = alias void (), ptr @zed
define void @foo() {
  call void @bar()
  ret void
}
define void @zed() {
  ret void
}

; CHECK: @bar = alias void (), ptr @zed

; CHECK:      define void @foo() {
; CHECK-NEXT:   call void @bar()
; CHECK-NEXT:   ret void
; CHECK-NEXT: }

; CHECK:      define void @zed() {
; CHECK-NEXT:   ret void
; CHECK-NEXT: }
