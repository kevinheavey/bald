# WebAssembly tests

The `scripts/test-wasm-*.py` drivers depend on external toolchains and take
their paths as arguments, so they are not part of `scripts/test-all.sh`. The
manually dispatched **WebAssembly acceptance** workflow
(`.github/workflows/wasm.yml`) runs most of them; see
[Manual acceptance workflow](#manual-acceptance-workflow). Run each script with
`uv run --managed-python --script`.

## Integration tests

```sh
cargo test -p bald-wasm
cargo build --profile ci-test -p bald -p bald-wasm
cargo run --locked -p bald-lto-build --
cargo test -p bald --test wasm_links
BALD_TEST_WASM_BINARY="$PWD/target/ci-test/bald-wasm" \
  cargo test --locked -p bald-test-support-drivers --test wasm_lto_companion -- --ignored --nocapture
```

The wasm tests require Clang, `llvm-ar`, `llvm-dwarfdump` and Node
(`CLANG`, `LLVM_AR`, `NODE`). The reference `wasm-ld` is the pinned Rust
toolchain's `rust-lld` (`WASM_LD` overrides; releases older than LLD 23 are
refused); where wasm-ld 23 is wrong (see [PARITY.md](PARITY.md#validation))
the test checks Bald alone. LTO tests need the helper beside the binary or
`BALD_LTO_ADAPTER`; they skip otherwise. `BALD_WASM_ARGS` is passed to every
invocation of the binary.

Run the seeded relink checks with `cargo test --locked -p bald-test-support-relink --test wasm_relink -- --ignored --nocapture`. Set `BALD_TEST_LINKER` to test a specific Bald binary.

## GC and typed references

Each test runs in wasm32 and, with Node 24 or newer first on `PATH`, memory64
mode:

```sh
cargo test -p bald --test wasm_links gc_
```

wasm-ld 23 does not accept these objects, so the runtime assertions define
the extension's contract.

## Toolchains

```sh
rustup target add wasm32-wasip1 wasm32-unknown-unknown
BALD_TEST_WASM_BINARY="$PWD/target/release/bald-wasm" BALD_TEST_WASI_SYSROOT=/usr \
  cargo test --locked -p bald-test-support-drivers --test wasm_toolchains -- --ignored
BALD_TEST_EMSDK=/path/to/activated/emsdk BALD_TEST_WASM_LINKERS="$PWD/target/release/bald-wasm" \
  cargo test --locked -p bald-test-support-python --test wasm_acceptance static_runtime -- --ignored
```

The Rust tests run direct links and links through an intermediate relocatable
object. Set `BALD_TEST_WASI_RESOURCE_DIR` for an external Clang resource directory,
`BALD_TEST_WASMTIME` to also check the outputs under Wasmtime, or
`BALD_TEST_WASM_RUST_TOOLCHAIN` to select another Rust release. The Emscripten
suite substitutes the linker through `EM_LLVM_ROOT` and runs both direct and
partial links in Node. The memory64 cases require Node 23 or later. Set
`NODE` to select a runtime, and `BALD_EMSCRIPTEN_LINK_MODES=direct` or `partial` to
select one route, or set `BALD_EMSCRIPTEN_CASES` to a comma-separated list of
case names such as `cpp,exceptions_memory64,pthread_tls`. Supply both linker
entry points in `BALD_TEST_WASM_LINKERS` using the host's path-list separator.

Compiler-driven LTO needs a package built against the SDK's LLVM revision
([LTO.md](LTO.md#matching-llvm-sdks)):

```sh
BALD_TEST_EMSDK=/path/to/activated/emsdk BALD_TEST_WASM_LINKERS=/path/to/installation/bin/bald-wasm \
  BALD_EMSCRIPTEN_LTO_MODES=thin BALD_EMSCRIPTEN_INSTRUCTIONS=/tmp/emscripten-thin.json \
  BALD_EMSCRIPTEN_SAMPLES=3 \
  cargo test --locked -p bald-test-support-python --test wasm_acceptance static_runtime -- --ignored
```

Use `BALD_EMSCRIPTEN_LTO_MODES=full,thin` to run both LTO modes. An instruction
report requires one linker, one build mode, and direct linking. Set
`BALD_EMSCRIPTEN_LINKER_THREADS` to pass the same linker thread limit to both
arms of the measurement.

The SQLite 3.50.4 acceptance test runs native, debug, full LTO, and ThinLTO
builds through Bald and the SDK linker. It writes `acceptance.json` in the
supplied directory.

```sh
BALD_TEST_EMSDK=/path/to/emsdk BALD_TEST_WASM_LINKERS=/path/to/bald-wasm \
  BALD_TEST_SQLITE_DIRECTORY=/tmp/sqlite-acceptance \
  cargo test --locked -p bald-test-support-python --test wasm_acceptance sqlite_application -- --ignored --nocapture
```

Set `BALD_TEST_SQLITE_MODES` to a comma-separated subset of `native`, `debug`,
`full`, and `thin`. On Linux, `BALD_TEST_SQLITE_INSTRUCTIONS` saves the
instruction report and `BALD_TEST_SQLITE_SAMPLES` sets the sample count.

## Dynamic linking

```sh
export BALD_TEST_EMSDK=/path/to/activated/emsdk
export BALD_TEST_WASM_LINKERS="$PWD/target/release/bald-wasm"
cargo test --locked -p bald-test-support-python --test wasm_acceptance dynamic_linking -- --ignored
cargo test --locked -p bald-test-support-python --test wasm_acceptance dynamic_tls -- --ignored
BALD_EMSCRIPTEN_STARTUP_REPORT=/tmp/startup.json \
  cargo test --locked -p bald-test-support-python --test wasm_acceptance startup_dependency_search -- --ignored
```

The dynamic linking and TLS suites cover both host linkers, both link routes,
and both address widths for each Bald entry point supplied. Set
`BALD_EMSCRIPTEN_HOST_LINKERS` to `sdk` or `bald` and
`BALD_EMSCRIPTEN_LINK_MODES` to `direct` or `partial` to narrow the matrix.
`BALD_EMSCRIPTEN_TLS_SCENARIOS` accepts a comma-separated list of `local`,
`symbolic`, `dependency`, and `symbolic-dependency`. Set
`BALD_EMSCRIPTEN_DIRECTORY` to choose where logs and fixtures are retained.

## Package acceptance

Run against the LLVM 18 compiler or a matching SDK Clang after building a
package ([LTO.md](LTO.md#toolchain-packages)):

```sh
BALD_TEST_WASM_PACKAGE=/path/to/new-bald-installation CLANG=/path/to/matching/clang \
  cargo test --locked -p bald-test-support-python --test wasm_package -- --ignored
harness=$(cargo test --locked -p bald-test-support-python --test wasm_package_isolated --no-run --message-format=json |
  jq -er 'select(.reason == "compiler-artifact" and .target.name == "wasm_package_isolated" and .profile.test and .executable) | .executable')
sudo env BALD_TEST_WASM_PACKAGE=/path/to/new-bald-installation \
  CLANG=/path/to/matching/clang NODE="$(command -v node)" "$harness" --ignored --nocapture
```

`wasm_package_isolated` (Linux, root) runs in a fresh filesystem with only the
package and its declared system libraries. Removing a packaged LLVM library
must fail with the existing output preserved. It uses the host's library
versions by default. Set `BALD_TEST_WASM_RUNTIME_LIB_DIR` to test a separate
runtime directory such as an older sysroot, and `BALD_TEST_WASM_ISOLATION_REPORT`
to save the JSON report.

## Applications

The Rust application matrix downloads checksum-pinned zlib 1.3.2, Lua
5.5.1 and nlohmann/json 3.12.0, builds each once per mode, and compares runtime
results through bald (both entry points, direct and partial) and the SDK
linker:

```sh
BALD_TEST_EMSDK=/path/to/emsdk \
  BALD_TEST_WASM_LINKERS=/path/to/package/bin/bald-wasm:/path/to/package/bin/bald \
  BALD_WASM_APPLICATIONS_DIRECTORY=/tmp/wasm-applications \
  cargo test --locked -p bald-test-support-python --test wasm_acceptance pinned_application_matrix -- --ignored
```

Set `BALD_WASM_APPLICATIONS_CASES`, `BALD_WASM_APPLICATIONS_MODES`, or
`BALD_WASM_APPLICATIONS_WIDTHS` to a comma-separated selection. The defaults
are `zlib,lua,json`, `native,debug,unoptimized,full,thin`, and `32,64`.
FullLTO and ThinLTO need a package whose backend matches the SDK.

### WASI SDK 33 and Lua

```sh
uv run --managed-python --script scripts/build-wasm-llvm-sdk.py --toolchain wasi-sdk-33 \
  --directory /tmp/llvm-wasi33 --cc clang --cxx clang++ --jobs 2
uv run --managed-python --script scripts/package-wasm-toolchain.py \
  --llvm-config /tmp/llvm-wasi33/install/bin/llvm-config \
  --llvm-license /tmp/llvm-wasi33/install/LLVM-NOTICES \
  --clang /path/to/wasi-sdk-33/bin/clang --output /tmp/bald-wasi33
BALD_TEST_EMSDK=/path/to/emsdk BALD_TEST_WASI_SDK=/path/to/wasi-sdk-33 \
  BALD_WASM_APPLICATIONS_WASI_ONLY=1 BALD_WASM_APPLICATIONS_CASES=lua \
  BALD_WASM_APPLICATIONS_MODES=native,unoptimized,full,thin \
  BALD_TEST_WASM_BACKEND=/tmp/bald-wasi33/lib/bald/wasm-lto \
  BALD_TEST_WASM_LINKERS=/tmp/bald-wasi33/bin/bald-wasm:/tmp/bald-wasi33/bin/bald \
  BALD_TEST_WASMTIME=/path/to/wasmtime BALD_WASM_APPLICATIONS_DIRECTORY=/tmp/lua-wasi \
  cargo test --locked -p bald-test-support-python --test wasm_acceptance pinned_application_matrix -- --ignored
```

The suite uses the Node executable selected by `NODE` or found on `PATH`.
Compilation and reference links use the WASI SDK when `BALD_TEST_WASI_SDK` is set.
Lua's `setjmp`/`longjmp` uses Wasm exceptions and `libsetjmp`.
LTO links pass
`-Wl,-mllvm,-wasm-enable-sjlj,-mllvm,-wasm-use-legacy-eh=false,-mllvm,-exception-model=wasm`
to both bald and LLD; without the explicit exception model, full-LTO coroutines
fail at runtime with both linkers. Wasmtime exception support is enabled
explicitly.

On Linux, add `BALD_WASM_APPLICATIONS_LUA_TESTS=1` to the WASI-only Lua command
to run upstream Lua 5.5.1 `all.lua` with `_port=true` and `_soft=true`.

WASI SDK 33 supports only width 32. For zlib with system LLVM 18 and WASI,
set `BALD_TEST_WASI_SYSROOT` and `BALD_TEST_WASI_RESOURCE_DIR`. Set
`BALD_TEST_WASM_REFERENCE` to select its reference `wasm-ld`.

## Generated resolution cases

```sh
CLANG=/path/to/wasi-sdk-33/bin/clang LLVM_AR=/path/to/wasi-sdk-33/bin/llvm-ar \
  BALD_TEST_WASM_REFERENCE=/path/to/wasi-sdk-33/bin/wasm-ld \
  BALD_TEST_WASM_BACKEND=/tmp/bald-wasi33/lib/bald/wasm-lto \
  BALD_TEST_WASM_LINKERS=/tmp/bald-wasi33/bin/bald-wasm:/tmp/bald-wasi33/bin/bald \
  NODE=/path/to/node BALD_WASM_RESOLUTION_DIRECTORY=/tmp/wasm-resolution \
  cargo test --locked -p bald-test-support-python --test wasm_acceptance seeded_archive -- --ignored --nocapture
```

Set `BALD_WASM_RESOLUTION_SEEDS` to change the corpus size. The default is
eight seeds. Linker paths in `BALD_TEST_WASM_LINKERS` use the host's PATH
separator.

The `fuzz-resolution-wasm` campaign generates C++ units with weak, strong
and weak undefined functions and data, COMDAT inline functions and
signature variants. It places them as objects, archive members (some under
`--whole-archive`) and `--start-lib` groups. Then it compares what each
unit's exported function returns under Node with the reference wasm-ld,
so it reaches COMDAT and variant choices made inside nested archive
extractions. It needs `clang++`, `llvm-ar` and `node`. Case `N` uses seed
`SEED + N`, so a reported seed reproduces on its own:

```sh
cargo build --release -p bald -p bald-test-support-fuzz --example fuzz-resolution-wasm
target/release/examples/fuzz-resolution-wasm 60 SEED    # seconds, first seed
```

The fuzz sweep in `scripts/test-all.sh` and the nightly run include it. A
failing case is kept with its sources, `manifest.json` (the link line) and
both modules.

[`fuzz-options-wasm`](../../clanker-docs/wasm-option-fuzzing.md) links random programs
with random options, and compares the modules themselves too.

## WASI Rust application

```sh
BALD_TEST_WASM_REFERENCE=/path/to/wasm-ld BALD_TEST_WASMTIME=/path/to/wasmtime \
  BALD_TEST_WASM_LINKERS=/path/to/bald-wasm:/path/to/bald NODE=/path/to/node \
  BALD_WASM_APP_DIRECTORY=/tmp/wasm-rust-application \
  cargo test --locked -p bald-test-support-python --test wasm_acceptance pulldown -- --ignored --nocapture
```

The test checks the pinned pulldown-cmark CLI in Node and Wasmtime.
`BALD_WASM_APP_ARCHIVE` selects a local copy of the pinned crate.
`BALD_WASM_APP_OFFLINE=1` disables network access for Cargo, and
`BALD_WASM_APP_MODES` selects a comma-separated subset of
`native,debug,unoptimized,full,thin`.

## Malformed inputs

On Linux:

```sh
BALD_TEST_WASM_LINKERS="$PWD/target/release/bald-wasm:$PWD/target/release/bald" \
  BALD_TEST_WASM_INVALID_DIR=/tmp/wasm-malformed \
  cargo test --locked -p bald-test-support-python --test wasm_invalid_inputs -- --ignored --nocapture
```

Each failed link must emit a diagnostic and preserve existing output.
Partial output can leave relocation values unresolved, so overflow is checked
again at the final link. The pinned LLD reference is the default. Set
`BALD_TEST_WASM_REFERENCE` to use another wasm-ld binary. Reference outcomes
are recorded separately in `results.json`.

## Wine

Cross-build both entry points, then build a matching Windows backend with an
initialized, isolated Wine prefix and MinGW POSIX compilers:

```sh
cargo build --release --locked --target x86_64-pc-windows-gnu -p bald -p bald-wasm
uv run --managed-python --script scripts/build-wasm-wine-backend.py --source /path/to/sdk/source \
  --host-tools /path/to/native/llvm/build/bin --directory /path/to/windows-build \
  --prefix /path/to/wine-prefix --jobs 2
uv run --managed-python --script scripts/test-wasm-wine.py --linker target/x86_64-pc-windows-gnu/release/bald-wasm.exe \
  --backend /path/to/windows-build/backend --prefix /path/to/wine-prefix \
  --clang /path/to/matching/clang --ar /path/to/llvm-ar --node /path/to/node \
  --report /path/to/wine-results.json
```

Repeat with `bald.exe`. `--lto-library /path/to/LTO.dll` in place of
`--backend` tests the unpackaged path. This is a test backend, not native
MSVC packaging.

## Manual acceptance workflow

**WebAssembly acceptance** (`gh workflow run wasm.yml --ref BRANCH`) has jobs `wasm` (crate,
differential, toolchain, dynamic-linking, GC and package tests), `sdk-lto`
(the LLVM 22 SDK matching Emscripten 4.0.14, cached by recipe hash) and
`native-packages` (macOS and Windows).
