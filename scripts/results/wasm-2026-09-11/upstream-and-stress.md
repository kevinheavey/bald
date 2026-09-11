# Upstream Lua, SDK 33 portability and generated resolution checks

This follow-up expands application coverage and validates the exact WASI SDK
33 LLVM backend on the available Linux host. No production linker change was
needed. The Lua portability configuration and acceptance tooling changed.

## Upstream Lua suite

The [official Lua test suite](https://www.lua.org/tests/) for 5.5.1 is pinned to
SHA256 `da07b543872dc0bb2ff12aabd0c248578d78df3eb6b67efdc537a46d455c7f31`.
The existing application harness runs unmodified `all.lua` with `_port=true`,
`_soft=true`, and no internal C test module `T`. All twenty-five variants pass:
SDK LLD plus both bald entry points, direct and partial, native, optimized-debug, unoptimized, full and ThinLTO.
Node 24.19.0 and Wasmtime 48.0.2 execute each output, for fifty executions.
Both the upstream completion marker and successful return are required.

The suite covers interpreter semantics, GC, debug hooks, scanner, binary chunks,
packing, modules, stack overflow handling, patterns, UTF-8, closures, coroutines,
errors, arithmetic, sorting, bitwise operations and files. Upstream controls
exclude shell/other nonportable cases, expensive cases and internal-C checks.
The Portuguese locale tests are also skipped because that locale is unavailable.
These exclusions are retained in runtime logs; this is not complete internal
Lua conformance coverage.

The reference run exposed two WASI libc behaviors requiring port configuration:

- `setlocale("pt_BR")` succeeds without Portuguese numeric conventions. The
  adapter now exposes only C/POSIX locale semantics and rejects other names.
- `fopen("")` opens the preopened directory, making Lua's empty module-search
  template appear to be a readable filename. The adapter rejects empty filenames
  with ENOENT.

The original application fixture now checks both behaviors. Its twenty variants
(native, unoptimized, full and ThinLTO) pass forty runtime executions. Temporary
file, clock and shell semantics from the earlier port remain covered.

Upstream flush tests use real `/dev/null` and `/dev/full`; the Linux runner
preopens `/dev` for this profile. Each variant receives a fresh copy of the
upstream files. `PATH=.` is set inside the guest, without invoking a shell.
Test sources and assertions are unchanged.

```
python3 scripts/test-wasm-applications.py --sdk /tmp/bald-wasm-emsdk \
  --wasi-sdk /tmp/bald-lua-wasi-sdk33/root/opt/wasi-sdk --wasi-only \
  --case lua --lua-tests --mode native --mode debug --mode unoptimized \
  --mode full --mode thin \
  --wasi-lto-backend target/dist/bald-wasi-sdk33/lib/bald/wasm-lto \
  --linker target/dist/bald-wasi-sdk33/bin/bald-wasm \
  --linker target/dist/bald-wasi-sdk33/bin/bald \
  --wasmtime /tmp/wasmtime-v48.0.2-x86_64-linux/wasmtime \
  --directory /tmp/bald-lua-upstream-acceptance
```

[Application evidence](upstream-lua.json) includes link commands, backend
selection, fixture hashes, runtime completion/skip records and the original
workload regression. The older Emscripten/LLVM 18 zlib ThinLTO runner also passes
ten variants and fifteen runtime executions.

## Memory64 boundary and differential stress

SDK 33 ships wasm32 WASI headers and libraries, with no wasm64 WASI sysroot.
A `--target=wasm64-wasip1` stdio program fails at compilation (`stdio.h` absent),
before either linker runs. The WASI-only application runner now rejects an
explicit width 64 request instead of silently testing width 32. Extending
memory64 WASI applications requires a suitable libc/ABI/runtime toolchain;
using wasm32 headers or archives would not establish that support.

A subsequent source-build attempt used SDK 33's pinned wasi-libc revision
`161b3195fc2558d2b1ba3eb9ffae3b2b47407623` with `TARGET_TRIPLE=wasm64-wasip1`.
It fails on the explicit wasm32-only guard and assertions for pointer alignment,
size types and I/O-vector layouts. An independent freestanding memory64 I/O
probe links, but Wasmtime rejects its `fd_write` import: the guest uses i64
pointers/lengths while the host supplies i32 arguments. Both results and exact
commands are recorded in the memory64 probe JSON.

Thus the absent sysroot reflects an unsupported libc/host ABI combination.
Building a working port requires preserving or translating the WASI interface,
including nested structures and pointers above 4 GiB, as well as providing
wasm64 compiler runtime libraries. Disabling assertions or truncating pointers
would not solve that contract. The [SDK 33 limitations](https://github.com/WebAssembly/wasi-sdk/blob/wasi-sdk-33/README.md#notable-limitations)
explicitly exclude wasm64 and point to component-model memory64 work for future
WASIp2 support. This is additional toolchain/runtime development, not a completed
sysroot build or an established bald linker defect.

The same compiler does produce freestanding memory64 objects. A deterministic
corpus tests eight seeds, twelve function bodies per seed, shuffled archive
members and archive order, cross-archive dependency graphs, duplicate weak
choices, strong-over-weak selection, wrapping, function pointers and shared data.
The expected result is calculated in Python from the generated graph and symbol
policy, independently of either linker.

For each seed, both widths and native/full/ThinLTO run through SDK LLD directly,
plus four paths per bald entry point: direct, bald partial-to-final, LLD partial
to bald final, and bald partial to LLD final. All 432 runtime checks pass. All
144 explicit duplicate-definition controls fail with the required diagnostic.
The unused archive member containing that duplicate stays unselected in the
positive cases. Wrapping is performed once, at the first linking stage.

```
python3 scripts/test-wasm-resolution-stress.py \
  --clang /tmp/bald-lua-wasi-sdk33/root/opt/wasi-sdk/bin/clang \
  --ar /tmp/bald-lua-wasi-sdk33/root/opt/wasi-sdk/bin/llvm-ar \
  --reference /tmp/bald-lua-wasi-sdk33/root/opt/wasi-sdk/bin/wasm-ld \
  --backend target/dist/bald-wasi-sdk33/lib/bald/wasm-lto \
  --node /tmp/bald-wasm-emsdk/node/24.19.0_64bit/bin/node \
  --linker target/dist/bald-wasi-sdk33/bin/bald-wasm \
  --linker target/dist/bald-wasi-sdk33/bin/bald \
  --directory /tmp/bald-wasi33-resolution-stress --seeds 8
```

[Stress evidence](resolution-stress.json) includes seeds, source hashes, archive
orders, tool identities, expected/actual values, output hashes and negative
diagnostics. [Memory64 probe](wasi-sdk33-memory64-probe.json) records the actual
compiler boundary. Generated inputs and full command logs remain in the run
directory. This corpus is bounded randomized coverage, not exhaustive fuzzing.

## Backend portability

The exact LLVM revision `4434dabb69916856b824f68a64b029c67175e532` was built in
the existing Ubuntu 22.04 root and cross-built for Windows MinGW using the
shared SDK and Wine backend builders. The reader and C++ worker use the same
revision as SDK 33's compiler. Current Rust linker sources were rebuilt against
the older Linux userspace and for Windows.

The older-Linux package passes 52 isolated links against glibc 2.35, with no host
LLVM or host `/usr` available. Coverage includes both entry points, both widths,
full/ThinLTO, partial links, missing-runtime controls and output preservation.
Its dependencies and file hashes are captured in the package manifest.

Both Windows entry points pass eighteen checks each under Wine 9.0 with the new
backend: native/full/ThinLTO, both widths, direct/archive/partial links, relocation
through paths with spaces, backend selection and missing-file controls. Host
Node executes the generated Wasm. This does not establish native MSVC or macOS
acceptance, nor an older Linux kernel boundary.

[Portability evidence](wasi-sdk33-portability.json) includes build provenance,
package identity, isolated results and both Wine records. Use the existing
`test-wasm-package-isolated.py --runtime-lib-dir` and `test-wasm-wine.py` commands
documented in the README with this revision's backend. The older-Linux package
is `target/dist/bald-wasi-sdk33-jammy-current`; its SDK is installed under
`/tmp/bald-wasm-jammy/sdk33/install`. The Windows backend is
`/tmp/bald-wasi33-wine/backend`.

Python compilation, the partial-driver and source-extraction tests, and diff
checks pass. No performance measurements or workflow dispatches were made.
Native Windows/MSVC and macOS acceptance remains dependent on those hosts.
