target datalayout = "e-m:e-i64:64-f80:128-n8:16:32:64-S128"

define void @foo()  {
  call void @bar(ptr null)
  ret void
}
declare void @bar(ptr)

; CHECK:      define void @foo() {
; CHECK-NEXT:   call void @bar(ptr null)
; CHECK-NEXT:   ret void
; CHECK-NEXT: }

; CHECK: declare void @bar(ptr)

; CHECK:      define void @zed() {
; CHECK-NEXT:   call void @bar()
; CHECK-NEXT:   ret void
; CHECK-NEXT: }
