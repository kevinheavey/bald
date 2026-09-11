# Broader WebAssembly application compatibility

Production baseline: `693850ca`. This pass adds targeted workloads built from
three checksum-pinned upstream projects, without modifying their source code:

| Project | Workload | Source |
|---|---|---|
| zlib 1.3.2 | Compression levels 0–9, corrupted checksums, preset dictionaries, gzip file writes/reads | [Upstream release](https://zlib.net/) |
| Lua 5.5.1 | 10,000-element sorting, closures, coroutines, metatables, protected errors, bytecode reload, UTF-8, binary packing, pattern matching and GC | [Upstream source and checksum](https://www.lua.org/ftp/) |
| nlohmann/json 3.12.0 | Unsigned 64-bit limits, Unicode, text/CBOR/MessagePack round trips, JSON Patch/diff/merge, pointers, caught parse/range exceptions and 4,096-record parsing | [Upstream release](https://github.com/nlohmann/json/releases/tag/v3.12.0) |

The fixtures are in `scripts/fixtures/wasm-compat`. The new
`test-wasm-applications.py` compiles application objects once for each
configuration and puts C library objects in archives. It then links the same
inputs with the reference LLD, standalone bald-wasm and unified bald. Both bald
entry points additionally go through the existing partial-link driver.

## Matrix

- Emscripten 4.0.14 / LLVM 22: all three projects, wasm32 and memory64,
  native/optimized-debug/unoptimized-debug/full-LTO/ThinLTO, Node 24.19.0.
- System Clang/LLD/libLTO 18.1.3 plus the installed WASI libc: zlib, wasm32,
  native/optimized-debug/unoptimized-debug/full-LTO/ThinLTO, both Node 24.19.0 and Wasmtime 48.0.2.
- Each configuration has one direct reference link and four bald variants:
  standalone/unified × direct/partial.

That requests 175 variants: 140 bald and 35 reference outputs, with 200 engine
executions because every WASI output runs twice. Checks require the expected
application result and a successful process exit; output hashes and sizes are
recorded, but byte equality across different linkers is not required.

This is compatibility testing, not a performance comparison. No timings are
used to claim a speedup, and no hosted workflow is dispatched.

## Toolchain boundary found

**Follow-up:** [WASI SDK 33 now passes Lua](lua-wasi-sdk33.md). The failure below
remains a record of the older sysroot, not a general Lua/WASI limitation.

Lua's Emscripten builds are supported by this matrix. The installed 2023 WASI
libc cannot compile Lua 5.5.1: it first requires its documented signal-emulation
switch, then reports that `setjmp.h` is missing. A separate compilation of
upstream `ldo.c` with `_WASI_EMULATED_SIGNAL` confirms the missing header.
This happens before either linker can run. Lua/WASI is therefore recorded as
unsupported with this sysroot; it is not counted as a passed configuration.
The harness's optional WASI extension explicitly covers zlib only.

zlib's unconfigured source tarball also needs `Z_HAVE_UNISTD_H` for the supplied
Unix-style libc headers. The harness sets that configuration macro for both
linkers; it does not patch or suppress errors in upstream source.

## Reproduction

Use both entry points from a package with the LLVM backend matching the SDK:

```sh
python3 scripts/test-wasm-applications.py --sdk /tmp/bald-wasm-emsdk \
  --linker /tmp/bald-lto-sparse-package/bin/bald-wasm \
  --linker /tmp/bald-lto-sparse-package/bin/bald \
  --directory /tmp/bald-wasm-compat \
  --wasi-sysroot /tmp/bald-wasm-toolchains/sysroot/usr \
  --wasi-resource-dir /tmp/bald-wasm-toolchains/sysroot/usr/lib/llvm-18/lib/clang/18 \
  --wasmtime /tmp/wasmtime-v48.0.2-x86_64-linux/wasmtime
```

Repeatable case/mode/width filters permit focused reproduction. Downloads are
checksum-verified, build identities include compiler version/flags and fixture
hashes, and command logs remain beside each output. `acceptance.json` stays
marked `running` until all requested variants complete.

These are selected application workloads, not complete upstream test suites,
fuzzing, arbitrary SDK-version coverage or native macOS/MSVC acceptance.

## Results

All 175 variants passed, with 200 successful runtime executions: 140 bald links
and 35 reference links. Both bald entry points pass every requested direct and
partial-link case. No production linker defect was found in this matrix.
The exact configuration/entry-point/partial-link cross product was checked for
missing or duplicate records before publishing the combined report.

The run was split into the original native, optimized-debug (`-O2 -g`), full-LTO
and ThinLTO matrix (140 variants), followed by the additional unoptimized-debug
(`-O0 -g`) matrix (35 variants). The harness now includes all five modes by
default. Source hashes, compiler/runtime versions, compile flags, linker hashes,
backend identity and each output's hash/size are retained in
[the complete result](application-compatibility.json). The unsuccessful Lua/WASI
compile probe is preserved separately in
[the toolchain-boundary record](application-lua-wasi-boundary.json).

The harness passes Python syntax and diff checks. Production Rust code and
workflow files are unchanged, so this pass did not rebuild the linker or rerun
unrelated unit suites. Earlier 151-test regression results remain documented in
[the preceding LTO/sparse report](lto-sparse.md).
