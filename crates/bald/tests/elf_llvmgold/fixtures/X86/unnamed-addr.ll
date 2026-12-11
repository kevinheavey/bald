target datalayout = "e-m:e-i64:64-f80:128-n8:16:32:64-S128"

@a = internal unnamed_addr constant i8 42

define ptr @f() {
  ret ptr @a
}

; CHECK: @a = internal unnamed_addr constant i8 42
