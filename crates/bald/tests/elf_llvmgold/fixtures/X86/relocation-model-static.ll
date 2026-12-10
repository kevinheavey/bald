;; --noinhibit-exec allows undefined foo.


; STATIC: R_X86_64_PC32 foo

target datalayout = "e-m:e-i64:64-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@foo = external dso_local global i32
define i32 @main() {
  %t = load i32, ptr @foo
  ret i32 %t
}
