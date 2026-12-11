; Generate summary sections and test gold handling.
; Include a file with an empty module summary index, to ensure that the expected
; output files are created regardless, for a distributed build system.

; Ensure gold generates imports files if requested for distributed backends.

; The imports file for this module contains the bitcode file for
; Inputs/thinlto.ll

; The imports file for Input/thinlto.ll is empty as it does not import anything.

; The imports file for Input/thinlto_empty.ll is empty but should exist.

; The index file should be created even for the input with an empty summary.

target datalayout = "e-m:e-i64:64-f80:128-n8:16:32:64-S128"

declare void @g(...)

define void @f() {
entry:
  call void (...) @g()
  ret void
}
