; Generate summary sections

; Generate the static library

; Test importing from archive library via gold, using jobs=1 to ensure
; output messages are not interleaved.

target datalayout = "e-m:e-i64:64-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

; CHECK-DAG: Import g
declare void @g(...)
; CHECK-DAG: Import h
declare void @h(...)

; NM: T f
define void @f() {
entry:
  call void (...) @g()
  call void (...) @h()
  ret void
}
