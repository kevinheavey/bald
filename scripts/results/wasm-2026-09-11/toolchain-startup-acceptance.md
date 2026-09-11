# Real-toolchain startup acceptance

Tested the proposal-cleanup baseline (`cf4ff72b`) and the imported-BSS/local-GOT
startup fix accompanying this report. No proposal extensions or feature switches
were added.

## Failure and fix

The Emscripten `$ORIGIN` embedded-file fixture failed when bald linked the main
module. Its memory base was 1024, but the local GOT global for embedded file data
still contained the relative address 2208 instead of 3232. The BSS initializer
owned the start section and never called the global relocation initializer.

The BSS initializer now chains the global relocation initializer, as the shared
memory initializer already does. A focused differential regression checks dirty
imported memory and a local GOT address immediately after instantiation, before
loader callbacks apply data relocations or invoke constructors. It covers wasm32,
memory64, direct links and partial links. Before the fix it returned address 0
instead of 4096; after the fix it agrees with wasm-ld.

## Acceptance coverage

Both `bald-wasm` and `bald --wasm` were exercised:

- Regular differential/runtime suite: 154 tests per entry point.
- C WASI libc/allocator/stdio, Rust WASI std/allocator/stdio, and Rust core
  allocator: direct and partial links, executed in Node and Wasmtime.
- Emscripten C, EM_JS, C++, archives, exceptions and pthread TLS: wasm32 and
  memory64; direct and partial links on the cleanup baseline, and full/ThinLTO
  links with the startup fix.
- Dynamic linking: direct/partial, SDK/bald main modules, both memory widths;
  dlopen/dlsym, symbolic binding, SDK/bald dependencies, startup dependencies
  and `$ORIGIN` embedded files.
- Dynamic pthread TLS: both widths, direct/partial, SDK/bald main modules,
  ordinary/symbolic/dependency scenarios (24 harness invocations).
- 19 library unit tests, formatting and Clippy with warnings denied.

The harnesses are `scripts/test-wasm.py`, `scripts/test-wasm-toolchains.py`,
`scripts/test-wasm-emscripten.py`, `scripts/test-wasm-dylink.py` and
`scripts/test-wasm-dylink-tls.py`. The generic driver requires
`BALD_WASM_ARGS=--wasm` for `test-wasm.py`; the real-toolchain harnesses select
its mode themselves.

Toolchains: Emscripten 4.0.14, its matching LLVM 22 worker rebuilt from current
source, WASI SDK 33, Rust 1.97.1, Node 20.20.0 for the ordinary regression suite,
SDK Node 24.19.0 for Emscripten, and Wasmtime 48.0.2. Rust 1.96.0 also passed the
C/Rust matrix on the cleanup baseline. The machine's `/usr` has no WASI libc,
so C tests used the SDK sysroot. An initial LTO exception failure came from a
stale cached worker and disappeared when it was rebuilt from current source.
