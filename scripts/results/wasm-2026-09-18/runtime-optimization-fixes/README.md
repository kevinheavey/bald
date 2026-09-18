# Runtime optimization fixes

This resolves the four findings in the adjacent runtime-optimization audit.

- Native resolution uses actual native definitions, required external symbols,
  and runtime-interposable names. Ordinary IR COMDATs no longer receive blanket
  LinkerRedefined flags. Losing ANY groups are removed before optimization using
  the existing COMDAT-discard implementation.
- PE roots include entry/export/directive targets, native references, auto-export
  policy and LLVM retention metadata. New native references after archive
  extraction trigger recompilation. Mach-O uses its existing root collection,
  export filters and possible late archive references; dynamic weak and flat
  namespace bindings remain interposable.
- All native and Wasm LTO compilation requires the matching resolution helper.
  The Rust full/Thin/mixed C-API compilers and C++ full-LTO fallback generator
  have been deleted. No missing-helper path isolates modules or disables IR
  optimization for wrapping. libLTO remains a metadata reader.
- Native cache namespaces include helper contents, backend arguments and
  optimization level. Existing cache tests now inspect the helper's directories.

## Generated-code evidence

LLVM 18.1.3, Linux host, x64 COFF and wasm32:

- Ordinary ODR ANY COMDAT caller: full and ThinLTO both emit
  `mov eax,42; ret` (6 bytes).
- A non-ODR ANY group with conflicting bodies retains the first definition,
  including a caller in the module whose definition was discarded.
- A private noinline `secret(x)=x*x`, called only with 7: exported caller emits
  `mov eax,49; ret`. Explicitly exporting secret, auto-exporting it, or calling it
  from native code retains its parameterized multiply.
- Wasm wrapping changes the wrapped call to return 99 while an unrelated caller
  becomes exactly `i32.const 42; end`, under both full and ThinLTO.

Regression coverage: native_lto_optimization, native_lto_comdat (72 combinations),
native_lto_worker (x64/ARM64 COFF and ARM64 Mach-O), eight PE LTO integration
tests, and 26 Wasm LTO integration tests. Missing/broken helpers preserve existing
outputs. LLVM 22 metadata tests exercise repeated per-request optimization levels.
Clippy, Windows cross-compilation and the 1,000-line crate limit pass.

Native Mach-O execution was not tested on this Linux host; the native worker
tests cross-link and inspect Mach-O output. No broad runtime benchmark claim is
made from these small generated-code regressions.
