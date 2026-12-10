target datalayout = "e-m:e-i64:64-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

; CHECK-BC1: define dso_local i32 @_Z3foov()
define dso_local i32 @_Z3foov() {
    ret i32 0
}
; CHECK-BC2: define dso_local i32 @_Z3barv()
define dso_local i32 @_Z3barv() {
    ret i32 0
}
