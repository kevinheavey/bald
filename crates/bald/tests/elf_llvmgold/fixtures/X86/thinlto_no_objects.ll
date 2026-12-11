; Check that thinlto-index-only= always creates linked objects file, even
; if nothing to add there.

; Non-ThinLTO file should not get into list of linked objects.



target datalayout = "e-m:e-i64:64-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"
