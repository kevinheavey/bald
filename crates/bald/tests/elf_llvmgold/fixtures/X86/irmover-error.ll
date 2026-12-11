; CHECK: error: Failed to link module {{.*}}2.bc: linking module flags 'foo': IDs have conflicting values

target datalayout = "e-m:e-i64:64-f80:128-n8:16:32:64-S128"

!0 = !{ i32 1, !"foo", i32 1 }

!llvm.module.flags = !{ !0 }
