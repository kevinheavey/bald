target triple = "x86_64-unknown-linux-gnu"
target datalayout = "e-m:e-i64:64-f80:128-n8:16:32:64-S128"

@a = weak global i32 42
@b = global ptr @a

; Test that @b and @c end up pointing to the same variable.

; CHECK: @b = global ptr @a{{$}}
; CHECK: @a = weak global i32 42
; CHECK: @c = global ptr @a{{$}}
