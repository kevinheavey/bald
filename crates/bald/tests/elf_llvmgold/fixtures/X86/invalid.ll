; Reject malformed input once, including when Bald detects it before LLVMgold.
; CHECK-NOT: error
; CHECK: error{{.*}}: {{(invalid top-level bitcode entry|LLVM gold plugin has failed to create LTO module: Malformed block)}}
; CHECK-NOT: error
