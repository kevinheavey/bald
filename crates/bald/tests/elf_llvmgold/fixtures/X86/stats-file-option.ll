; Try to save statistics to file.

; CHECK: {
; CHECK: "asm-printer.EmittedInsts":
; CHECK: }


target datalayout = "e-m:e-i64:64-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @foo() {
  ret i32 10
}

; Try to save statistics to an invalid file.
; ERROR: LLVM gold plugin: [[MSG]]
