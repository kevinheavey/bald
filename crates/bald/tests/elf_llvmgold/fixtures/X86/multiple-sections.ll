; Check that the order of the sections is tin -> _start -> pat.


;--- order
.text : {
    *(.text.tin)
    *(.text._start)
    *(.text.pat)
}

;--- a.ll
target datalayout = "e-m:e-i64:64-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define void @pat() #0 {
  ret void
}

define void @tin() #0 {
  ret void
}

define i32 @_start() {
  call void @pat()
  call void @tin()
  ret i32 0
}

attributes #0 = { noinline optnone }
