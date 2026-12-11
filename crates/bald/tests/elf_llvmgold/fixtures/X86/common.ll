; ld.bfd does not handle the mixed case correctly.
; https://sourceware.org/bugzilla/show_bug.cgi?id=34570


target datalayout = "e-m:e-i64:64-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@a = common global i16 0, align 8


; Shared library case, we merge @a as common and keep it for the symbol table.
; A: @a = common global [4 x i8] zeroinitializer, align 8


; (i16 align 8) + (i8 align 16) = i16 align 16
; B: @a = common global i16 0, align 16


; (i16 align 8) + (i8 align 1) = i16 align 8.
; C: @a = common global i16 0, align 8


; All IR case, we internalize a after merging.
; EXEC: @a = internal global [4 x i8] zeroinitializer, align 8


; Mixed ELF and IR. We keep ours as common so the linker will finish the merge.
; MIXED: @a = common dso_local global i16 0, align 8
