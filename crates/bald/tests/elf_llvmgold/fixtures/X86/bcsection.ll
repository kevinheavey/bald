; This test checks that the gold plugin does not attempt to use the bitcode
; in the .llvmbc section for LTO.  bcsection-lib.o calls a function that is
; present the symbol table of bcsection.bco, but not included in the embedded
; bitcode.  If the linker were to use the bitcode, then the symbols in the
; symbol table of bcsection.bco will be ignored and the link will fail.
;
; bcsection.bco:
;  .text:
;    elf_func
;  .llvmbc:
;    bitcode_func
;
; bcsection-lib.o:
;   calls elf_func()

target datalayout = "e-m:e-i64:64-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-unknown"

; CHECK: main
define i32 @bitcode_func() {
  ret i32 0
}
