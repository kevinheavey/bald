# Current-host Wasm gaps — 2026-09-11

This pass addresses LTO overhead, older Linux userspaces, Windows execution under
Wine, an additional runtime, and startup dependency-path coverage. No GitHub
Actions run was dispatched. All workflows remain manual-only.

## LTO metadata reuse

Implementation commit: `106dae80`.

Archive discovery previously parsed each bitcode member for symbols, discarded
its metadata, then parsed selected members again. Lazy members now retain that
metadata and transfer it into the LTO input list on extraction. Definition names
borrow the cached symbol names instead of duplicating them. Unselected metadata
is released after archive closure, before output layout. Symbol selection,
weak/strong ordering, wrapping and generated-object retirement retain their
existing policies. The reader remains the shared `bald-llvm-lto` API.

Five alternating samples per binary and per metric, CPUs 0–1, two linker threads,
warm input files and fresh outputs. Both binaries use the same LLVM 22 backend.
Counter, elapsed-time and RSS measurements are separate; no builds/tests ran
concurrently. Output hashes match across binaries. These are captured Emscripten
C++ application links, not claims about every application or LTO mode.

| Mode | Before instructions | After instructions | Change | Before / after time | Before / after RSS |
|---|---:|---:|---:|---:|---:|
| full | 12,704,786,864 | 11,429,604,868 | -10.04% | 2.052 / 1.849 s | 125,128 / 125,136 KiB |
| thin | 15,272,584,474 | 13,986,157,031 | -8.42% | 1.710 / 1.518 s | 119,820 / 107,360 KiB |

Raw data: [full](host-lto-final-full.json), [ThinLTO](host-lto-final-thin.json).
`bench-wasm-captured.py` replays captures made by the existing Emscripten harness
using shared `wasm_measure`. Initial profile/control records are
[full control](host-lto-before.json), [ThinLTO control](host-lto-before-thin.json),
and the [first metadata prototype](host-lto-metadata.json).

LTO still has overhead relative to LLD; this change does not close that entire
performance gap. Input scanning still reads metadata from unselected bitcode.

The [mostly-unused archive check](host-lto-unused-archive.json) uses 128 members
with 256 definitions each, none selected. Instructions fall from 1,159,894,513
to 1,145,039,906, but peak RSS increases by 768 KiB (about 1.9%). Retaining flags
for potential extraction has a measurable cost. This tradeoff is accepted for
the larger gains on selected LTO inputs. The generator is
`wasm-lto-archive-corpus.py`; the output matches the previous linker byte-for-byte.

The [12-case native corpus](host-native-final.json) is essentially unchanged in
instructions. Peak RSS shifts by less than 1 MiB in either direction in this run;
this is not presented as a native memory optimization.

A separate packed resolution-cache experiment was rejected. Encoding ordinary
coordinates into eight bytes saved about 0.7 MiB on mostly-dead input but added
instructions and did not consistently improve peak RSS. The existing serial
cache remains. [Experimental data](host-packed-cache.json).

## Older Linux baseline

A complete package built against Ubuntu 22.04 passes all 52 isolated links using
its glibc 2.35 and C++ runtime, on the current host kernel. Both CLI entry points,
full/ThinLTO, wasm32/wasm64, partial links, missing-runtime negative controls and
output preservation are covered. Package relocation also passes.

Rebuilding LLVM alone was insufficient: the existing Rust binaries carried a
GLIBC_2.39 version dependency and failed with the older loader. The successful
package rebuilds the Rust binaries, LLVM and the worker for the older userspace.
The packager now accepts `--binaries-dir` and `--worker`, retaining runtime identity
and ordinary full/ThinLTO preflight validation. It records the packaging host
separately and does not invent build OS/libc values for supplied binaries.

`test-wasm-package-isolated.py --runtime-lib-dir` copies every required system
library and loader from the selected older directory; it rejects missing files
and symlinks that escape that directory. The fresh test root has no host LLVM
or host /usr. This establishes a tested userspace baseline, not older-kernel
or all-distribution compatibility.

Build provenance: [host-linux-build.json](host-linux-build.json).
Acceptance: [host-jammy-isolated.json](host-jammy-isolated.json).
Package identity: [host-jammy-package.json](host-jammy-package.json).

The build also exposed a real source-extraction bug: the monorepo contains an
intentionally external Clang test symlink, rejected by tarfile's safe filter.
Earlier reuse of existing source trees hid it. Recipe 3 extracts only LLVM,
shared CMake and third-party sources into a temporary directory and publishes
the tree atomically. Safe filtering stays enabled. Fresh extraction/build on
Ubuntu 22.04 and two focused extraction tests pass, including rejection without
partial publication when a required source contains an unsafe symlink.

## Windows under Wine

Wine 9.0 executes both Windows MinGW entry points with a matching Windows
LLVM 22 reader and C++ API worker built from the pinned source revision.
Each entry point passes 18 cases: native/full/ThinLTO × wasm32/wasm64 ×
direct/archive/partial linking. The installation is relocated through paths
with spaces. Advanced code-generation flags require the packaged worker;
verbose output confirms backend selection. Missing worker or DLL failures
preserve previous output. Host Node validates the emitted Wasm results.

`build-wasm-wine-backend.py` reproduces the Windows LLVM/worker cross-build,
using matching native TableGen tools and static MinGW runtime dependencies.
`test-wasm-wine.py` reproduces the execution tests. This exercises Windows DLL
loading and subprocess APIs under Wine, not native Windows/MSVC packaging.
No Wine/Linux performance comparison is claimed.

Final evidence: [standalone](host-wine-bald-wasm-worker.json),
[unified](host-wine-bald-worker.json). An additional 18-case
[C API run](host-wine.json) used the official Windows LLVM 22.1.8 LTO.dll.

## Runtime and startup search

Wasmtime 48.0.2 now runs every C WASI, Rust WASI and Rust core fixture alongside
Node, including direct and partial links with Rust 1.96.0 and 1.97.1.
[Runtime record](host-wasmtime.json).

The startup-path test covers both library producers and both main linkers in
both memory widths, with a constructor in a transitive dependency. All eight
combinations show the pinned Emscripten 4.0.14 loader ignores rpaths before
runtime initialization; all eight pass with explicit `locateFile` routing.
This closes an untested boundary as a confirmed loader limitation, not a bald
linker bug. Existing post-initialization $ORIGIN tests remain applicable.
[Startup record](host-startup-path.json).

## Validation and remaining limits

Both entry points pass all 151 regressions without skips. All 44 SDK full/ThinLTO
application checks pass with the older-baseline LLVM package. The 12 Wasm unit
tests, clippy, formatting, Python syntax, host dependency tests, source extraction
tests and workflow syntax checks pass.

Native macOS and Windows/MSVC acceptance remains unverified. LTO overhead and
sparse-memory tradeoffs remain optimization opportunities. Incremental linking
and GC/typed-reference object extensions were not implemented by this pass.
