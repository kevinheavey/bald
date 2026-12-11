; Check that changing the output path via thinlto-prefix-replace works
; Ensure that there is no existing file at the new path, so we properly
; test the creation of the new file there.

target datalayout = "e-m:e-i64:64-f80:128-n8:16:32:64-S128"

define void @f() {
entry:
  ret void
}
