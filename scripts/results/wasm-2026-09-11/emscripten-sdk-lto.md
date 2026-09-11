# Emscripten SDK integration and LTO

## Toolchain identity

The Emscripten 4.0.14 installation used here reports LLVM 22.0.0git at
`1cc84bcc08f723a6ba9d845c3fed1777547f45f9`. Its compiler and LLD executables
come from that SDK. The SDK does not contain LLVM development headers,
`llvm-config`, or `libLTO`, so the backend runtime is built from that exact
LLVM source revision.

[LLVM source archive](https://codeload.github.com/llvm/llvm-project/tar.gz/1cc84bcc08f723a6ba9d845c3fed1777547f45f9).

Downloaded archive SHA-256:
`ef47b1de67e897fc838d9610dc803da5d123edb14ffe5dbb691154f2ba9ac40a`.

The LLVM build uses Clang 18, Release (`-O3 -DNDEBUG`), assertions disabled,
WebAssembly as its only target, and shared LLVM libraries. LLVM's revision
matches the SDK, but its host build configuration is not asserted to match
that of the SDK's statically linked LLD binary. Performance comparisons
therefore compare these actual distributions, not two identical LLVM builds.

```sh
cmake -S "$llvm_source/llvm" -B "$llvm_build" -G Ninja \
  -DCMAKE_BUILD_TYPE=Release -DCMAKE_INSTALL_PREFIX="$llvm_install" \
  -DCMAKE_C_COMPILER=/usr/bin/clang-18 \
  -DCMAKE_CXX_COMPILER=/usr/bin/clang++-18 \
  -DLLVM_TARGETS_TO_BUILD=WebAssembly \
  -DLLVM_BUILD_LLVM_DYLIB=ON -DLLVM_LINK_LLVM_DYLIB=ON \
  '-DLLVM_DYLIB_COMPONENTS=LTO;WebAssembly' \
  -DLLVM_INCLUDE_TESTS=OFF -DLLVM_INCLUDE_BENCHMARKS=OFF \
  -DLLVM_INCLUDE_EXAMPLES=OFF -DLLVM_ENABLE_LIBXML2=OFF \
  -DLLVM_ENABLE_ZSTD=OFF -DLLVM_ENABLE_ZLIB=OFF \
  -DLLVM_ENABLE_PROJECTS= -DLLVM_ENABLE_RUNTIMES=
ninja -C "$llvm_build" -j 2 LLVM LTO llvm-config
ninja -C "$llvm_build" -j 2 install-LLVM install-LTO install-llvm-config install-llvm-headers
python3 scripts/package-wasm-toolchain.py \
  --llvm-config "$llvm_install/bin/llvm-config" \
  --clang "$emsdk/upstream/bin/clang" --cxx /usr/bin/clang++-18 \
  --llvm-license "$llvm_source/llvm/LICENSE.TXT" \
  --output "$package" --jobs 2
```

## Method

`scripts/test-wasm-emscripten.py` uses a temporary LLVM tool directory and
Emscripten's `EM_LLVM_ROOT` setting to replace only its linker. Fixtures cover
malloc/printf, EM_JS, C++ standard-library use, native Wasm exceptions, archives
with transitive dependencies and unused members, and pthread TLS. C++, exceptions,
archives, pthread TLS and a C fixture also run with memory64. LTO runs use `-O2`
and either `-flto=full` or `-flto=thin`, including the SDK's LTO system libraries.
ThinLTO, Emscripten compilation and Binaryen are limited to two workers.

Instruction measurements run the actual SDK linker commands, alternating bald
and LLD with identical inputs and link arguments. The unified bald executable
additionally receives its `--wasm` dispatch flag. Each linker is warmed up before
measurement; output files are removed before each sample. There is no persistent
ThinLTO cache. Linux perf counts user-mode instructions for the linker and all
its descendants. Compiler execution, Binaryen postprocessing, and Node execution
are outside the counters. Both linkers' outputs pass through SDK postprocessing
and run in Node; successful linking alone is not a runtime check. Packaged LTO
measurements also assert bald's backend-selection diagnostic outside the measured
samples. No elapsed-time performance claim is made.

## Native-link performance finding

The initial one-sample native run exposed quadratic relocation validation in
large C++ debug sections. Every new relocation scanned all earlier relocations
for overlap. Validation now sorts temporary ranges and checks adjacent ranges,
while preserving input relocation order; chunk lookup uses binary search.
A unit test covers unordered adjacent relocations, duplicate and partial overlaps,
overlaps across relocation sections, and out-of-bounds offsets.

Archive selection also indexes lazy definitions once instead of rescanning every
unselected member on every iteration. It continues to choose the earliest eligible
member in input order. A regression test checks competing weak definitions with
multiple unresolved symbols and both archive orders. This reduces instructions
by a further roughly 2% on the C++ fixture.

The preserved pre-change package binary matches the initial baseline binary's
SHA-256. Both before and after reports below use three samples and run both
linkers' final programs. The baseline is commit `0869f17b`; native links do not
load that package's LLVM 18 backend. These changes do not close the remaining
C++ performance gap: repeated symbol-table construction and hashing remain
substantial costs.

| Native fixture | Before bald instructions | After bald instructions | Before / LLD | After / LLD |
| --- | ---: | ---: | ---: | ---: |
| cpp | 8,734,456,770 | 2,031,865,812 | 31.14 | 7.24 |
| exceptions | 11,933,526,920 | 2,108,460,695 | 39.55 | 6.99 |
| cpp_memory64 | 8,707,508,587 | 2,026,568,148 | 29.78 | 6.93 |
| exceptions_memory64 | 11,898,972,496 | 2,100,446,394 | 38.16 | 6.73 |

Raw results: [before](emscripten-native-before.json), [after](emscripten-native.json).

The changes pass all 146 differential tests through each bald entry
point, nine Rust unit tests across Wasm and the shared LLVM interface, formatting and clippy. The updated builder
and packager also pass LLVM 18 package relocation and backend-selection tests.


## SDK correctness fixes

The SDK LTO runs exposed two missing pieces:

- libLTO reports internal alias targets in its symbol list. Musl has distinct
  module-local `dummy` symbols, including a function in `fclose.o` and data in
  `fflush.o`. They were incorrectly treated as duplicate global definitions.
  Wasm metadata now excludes internal-scope symbols from linker resolution while
  retaining hidden external symbols. The differential regression covers a local
  function and local data sharing a name, hidden weak aliases, full/ThinLTO, and
  direct/archive inputs.
- Emscripten passes `-mllvm -exception-model=wasm` for native Wasm exceptions.
  The worker now registers LLVM's code-generation options and applies those
  options, CPU and target attributes to its LTO configuration. This both accepts
  the flag and enables the requested exception model.

The LLVM install step matters for this source revision: it creates the versioned
shared-library alias expected by `llvm-config`. The final worker links to the
same shared LLVM runtime as the reader rather than embedding another static copy.
The existing packager copies the dependencies and replaces their runtime lookup
paths with installation-relative paths.

## Final acceptance results

The final release package passes:

- 44 Emscripten LTO executions: 11 fixtures, full and ThinLTO, through both
  bald entry points. Every fixture produces the expected runtime result.
- 33 SDK comparisons: the same 11 fixtures in native, full-LTO and ThinLTO
  modes, each with three samples per linker and successful runtime checks for
  both bald and SDK LLD. All recorded counters ran for 100% of the measured
  intervals. LTO comparisons verify selection of the installed backend.
- Package hash, relocation, Clang-driver, strict selection and output-preservation
  checks using the SDK compiler.
- 52 isolated links without host LLVM, plus the existing missing-library and
  missing-backend negative controls through both entry points. The package and
  its four declared system-library dependencies are sufficient for these tests.
- 146 differential tests per entry point with LLVM 18, including both C API
  fallback and resolution-worker coverage for the new alias regression; Rust
  unit tests, clippy, formatting and Python syntax checks also pass.

[Isolated test record](emscripten-isolated-lto.json).

### Instructions relative to SDK LLD

Each value is bald's median instructions divided by LLD's median instructions
for that fixture and mode. Values greater than one mean more instructions.
Native fixtures use the SDK's default frontend optimization level; LTO fixtures
use `-O2`. Ratios are comparisons within each mode, not a comparison of native
versus LTO compilation strategies.

| Fixture | Native | Full LTO | ThinLTO |
| --- | ---: | ---: | ---: |
| c | 0.25 | 2.73 | 1.91 |
| em_js | 0.22 | 2.73 | 1.91 |
| cpp | 7.24 | 1.78 | 1.54 |
| archive | 0.22 | 2.73 | 1.90 |
| exceptions | 6.99 | 1.78 | 1.54 |
| memory64_c | 0.24 | 2.72 | 1.90 |
| pthread_tls | 0.46 | 2.43 | 1.79 |
| cpp_memory64 | 6.93 | 1.78 | 1.54 |
| archive_memory64 | 0.21 | 2.72 | 1.90 |
| exceptions_memory64 | 6.73 | 1.77 | 1.53 |
| pthread_tls_memory64 | 0.47 | 2.43 | 1.78 |

Raw reports: [native](emscripten-native.json), [full LTO](emscripten-full-lto.json),
[ThinLTO](emscripten-thin-lto.json). The LTO instruction gap remains; these
end-to-end comparisons do not isolate its cost by linker/backend phase.

### Local release artifact

`target/dist/bald-wasm-emscripten-4.0.14-llvm22.tar.gz` (about 44 MiB) contains
both bald entry points, the wasm-ld alias, and a paired LLVM 22 reader/worker.
The backend's shared LLVM library is about 50 MiB uncompressed; the worker
itself is about 69 KiB. System dependencies are `libc.so.6`, `libgcc_s.so.1`,
`libm.so.6` and `libstdc++.so.6`. The package is built on Linux x86-64 with
glibc 2.39; compatibility with older host libraries is not established here.

Archive SHA-256:
`587aa3de668c5386f763fa19300a86e15351ede2ccc51991f89340ab576c2b13`.

Package manifest SHA-256:
`f3476e23f67a1bd7c40f9980660b8fbb6a958de6724473b517d347d5df72b983`.
