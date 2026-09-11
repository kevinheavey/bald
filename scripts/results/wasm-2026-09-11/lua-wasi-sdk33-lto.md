# Lua WASI SDK 33 full and ThinLTO

Lua 5.5.1 now passes full and ThinLTO on WASI SDK 33: ten output variants,
twenty runtime executions. Both bald-wasm and unified bald pass direct and
partial-to-final links under Node 24.19.0 and Wasmtime 48.0.2. SDK LLD passes
both reference variants. The existing Lua workload covers coroutine yields,
protected errors, closures, bytecode reload, garbage collection and the WASI
temporary-file/shell/clock adapter checks.

[Machine-readable evidence](lua-wasi-sdk33-lto.json) records compiler/source,
fixture and binary hashes, backend identity, link commands, backend-selection
messages, package dependencies, negative controls and the older harness regression.
No production linker change was necessary.

## Changes and the reference failure

The shared LLVM SDK builder gains a checksum-pinned `wasi-sdk-33` preset.
It builds revision `4434dabb69916856b824f68a64b029c67175e532`, matching SDK 33's
Clang 22.1.0. Its source archive SHA256 is
`8d1c513efc817c7b4bef634156e6666e19462de2044c64e8f2df4fdd375a0600`.
The existing packager builds the worker and bundles its LLVM runtime; full and
ThinLTO package preflight links succeed with an empty PATH. This uses existing
reader/worker code. The Emscripten preset remains the default.

The application runner accepts `--wasi-lto-backend` and requires it for modern
WASI SDK LTO acceptance. It records the backend identity and verifies backend
selection in each bald link log. The shared partial-link driver now forwards
backend selection and ThinLTO job limits to the partial stage, where LTO runs;
previously they reached only the final stage. Verbose diagnostics are forwarded
too. A process-level regression checks both joined and separate option syntax,
paths containing spaces, both stages and the codegen argument sequence.

The SDK's [setjmp instructions](https://github.com/WebAssembly/wasi-sdk/blob/wasi-sdk-33/SetjmpLongjmp.md)
require SJLJ and standardized exception options at compilation and LTO linking.
For this full-LTO application, those alone link successfully but emit code that
lets Lua's coroutine exception escape. This reproduces with SDK LLD and bald;
LLD's initial failure also reproduced under both runtime engines.
Explicitly selecting the Wasm exception model at link time fixes it:

```
-Wl,-mllvm,-wasm-enable-sjlj,-mllvm,-wasm-use-legacy-eh=false,-mllvm,-exception-model=wasm
```

The runner applies the same flags to both linkers and both LTO modes. Negative
controls for full LTO confirm that removing only the exception model produces
an uncaught Wasm exception in Wasmtime for both SDK LLD and bald-wasm; removing
SJLJ lowering instead produces an unresolved `setjmp` link error for both.
These are configuration tests, not a claim to have fixed LLVM's underlying behavior.

## Reproduce

The SDK and engine paths below are the local installations used for this run.

```sh
python3 scripts/build-wasm-llvm-sdk.py --toolchain wasi-sdk-33 \
  --directory /tmp/bald-wasi33-llvm --cc clang-18 --cxx clang++-18 --jobs 48
python3 scripts/package-wasm-toolchain.py \
  --llvm-config /tmp/bald-wasi33-llvm/install/bin/llvm-config \
  --clang /tmp/bald-lua-wasi-sdk33/root/opt/wasi-sdk/bin/clang \
  --cxx clang++-18 --llvm-license /tmp/bald-wasi33-llvm/install/LLVM-NOTICES \
  --binaries-dir target/release --output target/dist/bald-wasi-sdk33 --jobs 2
python3 scripts/test-wasm-applications.py --sdk /tmp/bald-wasm-emsdk \
  --wasi-sdk /tmp/bald-lua-wasi-sdk33/root/opt/wasi-sdk --wasi-only \
  --case lua --mode full --mode thin \
  --wasi-lto-backend target/dist/bald-wasi-sdk33/lib/bald/wasm-lto \
  --linker target/dist/bald-wasi-sdk33/bin/bald-wasm \
  --linker target/dist/bald-wasi-sdk33/bin/bald \
  --wasmtime /tmp/wasmtime-v48.0.2-x86_64-linux/wasmtime \
  --directory /tmp/bald-lua-wasi-lto
```

Use a new output directory when repackaging. SDK build concurrency is adjustable.
Negative-control commands and captured failures are included in the JSON record.

## Regression and scope

Ten zlib ThinLTO variants still pass through Emscripten 4.0.14 and the older
LLVM 18 WASI route, totaling fifteen Node/Wasmtime executions. Source-extraction
tests pass (three tests), as does the partial-driver regression (two syntax
subcases), Python compilation and `git diff --check`.

This closes the previously unvalidated Lua/WASI full/ThinLTO matrix on this
Linux host. It does not cover the complete upstream Lua suite, modern WASI
memory64, or native Windows/macOS packaging for this LLVM revision. The package
was assembled on glibc 2.39; this run does not establish an older-glibc boundary.
The prior native and unoptimized Lua/WASI record remains separate. No performance
claim is made and no workflow was changed or dispatched.
