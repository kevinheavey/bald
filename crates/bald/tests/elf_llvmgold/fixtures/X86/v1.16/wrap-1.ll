; LTO

; ThinLTO

; CHECK:      Name: __wrap_bar
; CHECK-NEXT: Value:
; CHECK-NEXT: Size:
; CHECK-NEXT: Binding: Global
; CHECK-NEXT: Type: Function

; Make sure that the 'r' (linker redefined) bit is set for bar and __real_bar
; in the resolutions file, and that the 'x' (visible to regular obj) bit is set
; for bar and __wrap_bar.
; RESOLS: ,bar,{{l?}}xr{{$}}
; RESOLS: ,__wrap_bar,plx
; RESOLS: ,__real_bar,{{p?}}l{{x?}}r{{$}}

target datalayout = "e-m:e-i64:64-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

declare void @bar()

define void @_start() {
  call void @bar()
  ret void
}

define void @__wrap_bar() {
  ret void
}

define void @__real_bar() {
  ret void
}
