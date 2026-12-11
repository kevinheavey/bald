target datalayout = "e-m:e-i64:64-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

; CHECK-DAG: f1:
define void @f1() {
  ret void
}

; CHECK-DAG: f2:
define void @f2() {
  ret void
}

; Check if comments are emitted into assembly.
; CHECK: -- End function
