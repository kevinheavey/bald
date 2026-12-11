; Test the case when the preferred (larger / more aligned) version of a common
; symbol is located in a module that's not included in the link.



target datalayout = "e-m:e-i64:64-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@x = common global i32 0, align 4

; v1.12 gold honors --start-lib/--end-lib, drops %t2.o and ends up
; with (i32 align 4) symbol.
; CHECK: @x = common global i32 0, align 4
