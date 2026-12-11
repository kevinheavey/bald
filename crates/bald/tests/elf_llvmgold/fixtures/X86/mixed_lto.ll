; Test mixed-mode LTO (mix of regular and thin LTO objects)


; CHECK-DAG: T main
; CHECK-DAG: T g

target datalayout = "e-m:e-i64:64-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"
define i32 @g() {
  ret i32 0
}
