# LLVMgold integration tests

Run the Rust ports on x86-64 Linux with `cargo test -p bald --test elf_llvmgold -- --nocapture`.
Put a matching LLVM SDK on `PATH`, including Clang, LLVMgold, the LLVM command-line
tools, and FileCheck. The test runner reports missing tools per case. The
verification-pass and statistics cases also require an assertions-enabled LLVM
build, as they do upstream. The ThinLTO summary, unified LTO, and function
merging cases require LLVM 20 or newer.

The fixtures and FileCheck patterns come from LLVM's
[`llvm/test/tools/gold` at `b4d23e0a`](https://github.com/llvm/llvm-project/tree/b4d23e0a796150dcbf54902944ea5437841f24e7/llvm/test/tools/gold)
and are covered by [the upstream license](fixtures/LICENSE.TXT). Cargo runs
each case in a fresh temporary directory. Rust drives the commands and file
assertions. FileCheck evaluates the upstream patterns against LLVM listings
and diagnostics. Both the upstream GNU ld and gold cases exercise Bald's GNU
ELF driver with the real LLVMgold plugin.

The [inventory](../../../../clanker-docs/upstream-test-inventory/cases.csv)
maps each upstream case to its Rust test. To reproduce a recorded gap, run
`cargo test -p bald --test elf_llvmgold <test_name> -- --ignored --nocapture`.
