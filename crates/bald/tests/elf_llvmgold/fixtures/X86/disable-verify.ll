target datalayout = "e-m:e-i64:64-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

; -disable-verify should disable output verification from the optimization
; pipeline.
; CHECK-NOT: VerifierPass

; VERIFY: Running pass: VerifierPass on [module]
; VERIFY: Running pass: VerifierPass on [module]

define void @f() {
entry:
  ret void
}
