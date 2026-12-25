# WebAssembly toolchains

How to use Bald with each WebAssembly toolchain, and what was built that way on 2026-12-24. [Real WebAssembly
programs](wasm-projects.md) covers recorded links, which are replayed with other options and other linkers.

## Selecting Bald

| Toolchain | How it links | How to select Bald |
| --- | --- | --- |
| Emscripten 7.0.5 | Runs `wasm-ld` in its LLVM root | Copy the root with links, replace `wasm-ld` (below) |
| wasi-sdk 35, wasip1 and wasip1-threads | Clang runs `wasm-ld` | `-fuse-ld=/path/bald-wasm` |
| wasi-sdk 35, wasip2, wasip3 and webp2 | Clang runs `wasm-component-ld`, which runs `wasm-ld` | `-Wl,--wasm-ld-path,/path/bald-wasm`; for `-shared`, which makes a core module, `-fuse-ld=` |
| Rust, unknown-unknown, wasm32v1-none, wasip1 and wasip1-threads | rustc runs `rust-lld` | `CARGO_TARGET_<TRIPLE>_LINKER=/path/bald-wasm` |
| Rust, wasip2 | rustc runs `wasm-component-ld` | `RUSTFLAGS=-Clink-arg=--wasm-ld-path=/path/bald-wasm` |
| Rust, wasm32-unknown-emscripten | rustc runs `emcc` | An `EM_CONFIG` whose `LLVM_ROOT` is as for Emscripten |
| TinyGo 0.45 | Runs itself, as `tinygo wasm-ld` | A wrapper named `tinygo` that catches that call |
| Zig 0.17.1 | Links itself | None. Bald links Zig's objects with the arguments `--verbose-link` prints |
| Swift 6.4.4 | Clang runs `wasm-ld` | `-Xswiftc -use-ld=/path/bald-wasm`, with `--no-stack-first` for the linker |

For Emscripten:

```sh
mkdir -p bald-llvm/bin && ln -s "$EMSDK"/upstream/bin/* bald-llvm/bin/ && ln -s "$EMSDK"/upstream/lib bald-llvm/lib
ln -sf "$(command -v bald-wasm)" bald-llvm/bin/wasm-ld
export EM_LLVM_ROOT=$PWD/bald-llvm/bin EM_CACHE=$PWD/bald-cache  # another LLVM root clears the cache
```

Worth knowing:

- Swift's SDK passes `--global-base=4096`. Bald and wasm-ld 23 refuse that when the stack comes first; the LLD of
  Swift's LLVM 21 puts the stack last.
- Emscripten and `wasm-component-ld` write another file from the linker's, and wasm-bindgen's programs always link
  in full, so these builds gain nothing from incremental links.
- LTO needs a libLTO of the toolchain's LLVM ([LTO](../crates/bald-wasm/LTO.md)). Neither Emscripten nor wasi-sdk
  ships one. For Emscripten 7.0.5, apt.llvm.org's LLVM 24 serves. wasi-sdk 35 has an LLVM 23 whose C++
  exceptions call another function of libunwind than other LLVM 23 releases, so its libLTO has to be built.
  `build-wasm-llvm-sdk.py` does so for wasi-sdk 33 only.

## Debug builds

Objects with debug information are linked incrementally by default. Two kinds of build can never use that:

- Emscripten's tools write the linked module anew under the same name, so the next link finds a file that it did not
  write.
- `wasm-component-ld` has the module linked in a new temporary directory each time, and makes the component from it.

Until 2026-12-25 every one of their links left room and prepared a cache. Now a link does so only if it finds the
output as the last link left it ([the rule](compatibility.md#incremental-layout)), and these links write what
`--no-incremental` does. One link of a C++ program that uses `std::map` and `iostream`, on one thread, counted by
Cachegrind:

| Link | Module before | After | Instructions before | After | Cache before |
| --- | ---: | ---: | ---: | ---: | ---: |
| Emscripten, `-g` | 4,039,748 | 2,456,577 | 218.6 M | 155.9 M | 1.2 MB |
| wasip2, `-g` | 5,512,143 | 3,452,003 | 256.0 M | 177.4 M | 1.6 MB, for each link |

The price is one more full link where the output is left alone, as in wasip1 builds and in Cargo's for
wasm32-unknown-unknown: the second link prepares, and the third is the first that can patch.

## Comparing every link of a build

[`wasm-ld-compare.py`](../scripts/wasm-ld-compare.py) stands in for `wasm-ld`. It links with Bald and with the
toolchain's linker, validates both modules and records how their imports, exports, limits, stack and custom
sections differ. The build goes on with Bald's file.

```sh
ln -s "$PWD"/scripts/wasm-ld-compare.py /tmp/compare/wasm-ld   # select this as above
export BALD_COMPARE_BALD=$PWD/target/release/bald-wasm BALD_COMPARE_REFERENCE=$WASI_SDK/bin/wasm-ld
export BALD_COMPARE_LOG=/tmp/compare/log.jsonl BALD_COMPARE_VALIDATE=$(command -v wasm-tools)
```

## What was built

The tests are the projects' own, run with Bald's output. "Same" means that the same tests failed with the toolchain's linker.

| Toolchain | Project | Result |
| --- | --- | --- |
| Emscripten | Its test suite: `core0g`; 250 random tests of 28 core modes; 441 of `lto2` and `thinlto3`; 1,617 of `other` | The core and LTO tests pass (147 skipped). 24 of `other` fail: 17 expect LLD's words, 4 are the same, 1 needs `d8`; the others are below |
| | zlib, libpng in 15 modes (wasm64, SIMD, pthreads, asyncify, split DWARF, closure, exceptions) | Pass, but for `pngtest` under JSPI and standalone: same |
| | SQLite, Lua, QuickJS, fmt, simdutf, FFmpeg | Pass, or same; QuickJS's `test_std` needs `popen`. FFmpeg's frames have the same hashes |
| | C++ with threads, SIMD and exceptions, in Chromium; `dlopen` of C++ side modules, mixed with LLD's | Pass |
| wasi-sdk | CPython 3.15.3, 34,614 tests | `test_time` and `test_os.test_posix` fail: same |
| | SQLite, Lua, quickjs-ng, zlib, libpng, fmt, nlohmann/json, doctest, C++ threads, wasm64 without a libc | Pass, or same |
| | wasip2 and wasip3 commands, reactors and shared libraries | Run |
| Rust | wasm-bindgen's tests: dev, release, both LTOs, `opt-level=z`, unwinding, wasm64 | Pass, or same. The JavaScript and `.d.ts` files are the same |
| | js-sys, raytrace-parallel, wasm-bindgen-rayon (the last two with threads, in Chromium or Node) | Pass; the last traps: same |
| | regex, serde_json, image and ripgrep's libraries for WASI | Pass, or same |
| TinyGo, Zig | Tests of their standard libraries | Pass, or same. For wasip2 and wasm that is 86 packages of TinyGo's own lists, with every one that has a known failure, run without the skips |
| Swift | swift-algorithms' tests; Embedded Swift | Pass |

In the 1,864 links whose records were kept (Rust, TinyGo, Zig, Swift and wasi-sdk), every module of Bald's was
valid, and Bald refused none that the toolchain's linker accepted. Relinks after some twenty edits each, for Rust,
Emscripten, CPython, threads and components, gave programs that behave like the reference's.

## What it found

All are fixed, with tests:

- Archive members were left out, with their constructors and exports, when a waiting object had a copy of one of
  their COMDAT groups. A Swift test program had 88,547 functions instead of 89,868.
- A shared library imported the address of its own `__wasm_init_tls`, so `wasm-tools component link` refused
  every wasip3 library.
- Programs without debug information were linked incrementally, because the SDKs' startup objects have some, or
  because Emscripten passes `--strip-debug`. An optimized program with threads had 240 KB instead of 35 KB.
- The LTO helper did not compile against LLVM 24.
- Swift's `swiftcall` function types were demangled wrongly.
- LTO against a libunwind of another LLVM failed with an undefined symbol that nothing in the program names. The
  error now says where it comes from.
- When `--export` named nothing, that was the only error, and undefined symbols were not reported
  (Emscripten's `test_nostdlib` looks for both).

Not covered: the other 219 packages of TinyGo's lists for wasip2 and wasm, which have no known failures; OpenCV, Leptos, Emscripten's browser suites, wit-bindgen's C bindings, and running webp2 components.
Yew and eframe programs were linked and validated, not run.
