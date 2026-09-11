# Lua on WASI SDK 33

The previous missing-`setjmp.h` result was a limitation of the installed 2023
WASI libc. It was too narrow a stopping point for Lua/WASI compatibility.
WASI SDK 33 supplies the needed compiler/library support. Its documented
[setjmp configuration](https://github.com/WebAssembly/wasi-sdk/blob/wasi-sdk-33/SetjmpLongjmp.md)
uses LLVM's SJLJ transformation, libsetjmp and standardized Wasm exceptions.

## Verified result

Lua 5.5.1 passes 10 output variants and 20 runtime executions:

- `-O2` and `-O0 -g` builds, wasm32-wasip1.
- SDK LLD as reference; bald-wasm and unified bald, direct and partial links.
- Node 24.19.0 and Wasmtime 48.0.2, with Wasmtime exceptions explicitly enabled.

The existing interpreter workload still checks protected errors, coroutines,
closures, bytecode reload, GC and other library behavior. An additional fixture
checks `os.tmpname`, file writes/reads/removal, `io.tmpfile`, clock availability,
and the correct failure result when attempting shell execution.

No production linker change was needed. The complete record, including binary,
fixture and SDK package hashes, is [lua-wasi-sdk33.json](lua-wasi-sdk33.json).

## Required configuration

The compiler is Clang 22.1.0-wasi-sdk, revision
`4434dabb69916856b824f68a64b029c67175e532`, from the checksum-verified
[WASI SDK 33 release](https://github.com/WebAssembly/wasi-sdk/releases/tag/wasi-sdk-33).

Compiler flags include:

```
--target=wasm32-wasip1
-mllvm -wasm-enable-sjlj -mllvm -wasm-use-legacy-eh=false
-D_POSIX_C_SOURCE=200809L
-D_WASI_EMULATED_SIGNAL -D_WASI_EMULATED_PROCESS_CLOCKS
-include scripts/fixtures/wasm-compat/lua-wasi-config.h
```

Link with `-lsetjmp -lwasi-emulated-signal -lwasi-emulated-process-clocks`.

The newer libc also omits `tmpnam`, `tmpfile` and `system`. The test port
configuration supplies temporary-file adapters using WASI randomness and
exclusive file creation in an explicitly preopened directory. Anonymous files
are unlinked after opening and accessed through their descriptor. Lua's existing
`lua_tmpnam` and `l_system` overrides are used; `tmpfile()` is redirected by the
port header. The upstream Lua sources are unchanged.

WASI preview 1 has no shell: `os.execute()` reports false and attempts to execute
a command fail with ENOSYS. Clock emulation provides wall time, not process CPU
time. These are explicit target semantics, not simulated host capabilities.

## Reproduce

```
python3 scripts/test-wasm-applications.py --sdk /tmp/bald-wasm-emsdk \
  --wasi-sdk /tmp/bald-lua-wasi-sdk33/root/opt/wasi-sdk \
  --wasi-only --case lua --mode native --mode unoptimized \
  --linker target/release/bald-wasm --linker target/release/bald \
  --wasmtime /tmp/wasmtime-v48.0.2-x86_64-linux/wasmtime \
  --directory /tmp/bald-lua-wasi-acceptance
```

The existing application runner and partial-link driver are reused. The newer
SDK's LTO pipeline has not been validated here: it needs a matching backend and
the SJLJ options forwarded to link-time code generation. The runner explicitly
rejects full/ThinLTO with `--wasi-sdk` until that is configured. Existing LLVM 18
WASI LTO and Emscripten LLVM 22 LTO paths remain supported.

Harness regression checks also pass ten zlib ThinLTO variants through Emscripten
and the older LLVM 18/WASI route (15 runtime executions).
[Regression record](lua-wasi-harness-regression.json). Python syntax and diff
checks pass. No workflow was dispatched or changed.
