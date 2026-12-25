# Real WebAssembly programs

[`difftest-wasm-projects.py`](../scripts/difftest-wasm-projects.py) builds [real projects](../scripts/wasm_projects.py)
in C, C++ and Rust, records each `wasm-ld` command and its inputs, and links them again
with LLD, Bald and [the Lean linker](link-wasm.md). It is for finding bugs in Bald and Lean, and too slow for CI.
[WebAssembly toolchains](wasm-toolchains.md) covers builds with Bald as each toolchain's linker.

```sh
export LEAN_PATH=$(mktemp -d)
(cd verification && python3 ../scripts/compile-lean.py --opt 2 --deps WasmLinkValidMain --exe WasmLinkMain --exe WasmLinkMeaningReplay --exe WasmLinkValidMain)
cargo build --release -p bald-wasm --no-default-features
scripts/difftest-wasm-projects.py /tmp/wasm --only 'sqlite|lua'
```

WORK needs some 40 GB for all projects. The script fetches wasi-sdk 33, Emscripten and the sources,
which are pinned. The rest has to be there: Node 24, CMake, Ninja, and the Rust targets
`wasm32-wasip1`, `wasm32-wasip1-threads` and `wasm32-unknown-unknown`.

## What it checks

Each link is done in five variants: as recorded, with `--no-incremental`, stripped and compressed, with
`--no-gc-sections --export-dynamic`, and with segments kept apart and data before the stack.
Then for the file of each linker:

- [`WasmLinkValidMain`](link-wasm.md#checking-validity) and Node have to accept it.
- [`WasmLinkMeaningReplay`](wasm-link-meaning.md) has to find that it preserves its inputs. It cannot judge
  `-r`. The script expects its refusal there. It also expects one of wasm-ld's `em-threads`, which
  [leaves an offset where an address belongs](wasm-link-meaning.md#behavior-worth-knowing).
- With `--no-incremental`, Bald's sections have to be the same bytes as LLD's.
- Programs run in Node, print what they should, and print the same.

Without `WasmLinkMain` in `LEAN_PATH`, the script leaves the Lean linker out.

## What is in it

| Projects | What they add |
| --- | --- |
| SQLite, Lua, QuickJS, Mbed TLS with wasi-sdk | Large C programs, archives of which little is needed, `setjmp` |
| zlib, zstd, LZ4 and Brotli in one program | Unmerged sections, SIMD, tail calls |
| JSON, fmt, RE2, pugixml and simdjson in one program | COMDAT groups, WebAssembly exceptions, constructors; again through `-r` twice |
| WABT | C++ without optimization |
| ripgrep, wasm-tools, RustPython, Boa | Rust programs and a `cdylib`, up to 190 MB with debug information |
| The same C and C++ with Emscripten | Stub libraries, exceptions and `longjmp` through JavaScript, wasm64 |
| Threads with WASI and Emscripten | Shared memory, passive segments, thread-local storage |
| Shared modules with Emscripten | `-shared`, a main module, wasm64, thread-local storage in both |

## Where Bald is right to differ

The script allows these:

- LLD can describe a weak function that lost to another definition with the address of the winner.
  Bald marks that debug information as dead, or uses the function's own address if it is kept.
- With `--no-gc-sections`, LLD keeps several copies of a function in a COMDAT group. Bald keeps one.
- With `--no-gc-sections`, LLD imports every function of a shared module, and in a shared module also the
  address of any data that debug information mentions. Bald imports what is used.
- LLD relocates thread-local storage in extra functions. Bald does so in `__wasm_init_tls`.
- Where extended constants are allowed, LLD uses them in shared modules. Bald sets the same globals in
  `__wasm_apply_global_relocs`.
- With `--no-merge-data-segments -shared`, LLD adds the offset of merged strings twice, so pointers to them are wrong.
- LLD drops unused local functions marked `used`. Bald keeps them if their file is live.

LLD 23 also cannot read what it writes with `-r` from its own `-r` file, if that has several copies of
a function: the `name` section holds fewer names than its count says. Both linkers read Bald's.

## What it found

On 2026-12-23 it checked 53 links of 25 projects in all five variants. One sweep over what is
built takes 10 minutes on four cores. The last one, with all fixes, found nothing.

- **Bald** left C++ names with Clang's `enable_if` attribute mangled in the `name` section, such as libc++'s
  `isnan` in WABT. Comparing the demangler with `llvm-cxxfilt` on the 436,864 names in these projects
  and the libraries of Rust, GCC and LLVM showed three more such bugs. All are fixed, with tests in
  [`llvm.rs`](../crates/bald-itanium-demangle/tests/llvm.rs). Ten names still differ: GCC writes
  `srSt` in them, which LLVM leaves mangled.
- **The Lean linker** links the C++ projects (`wasi-libraries`, `wasi-wabt`, `wasi-partial`, `em-libraries` and
  `em-libraries-js`) and those with threads or shared modules in all variants. The slowest link takes 13 seconds. It did
  not export `__start_em_asm`, imported no table where LLD does, and refused a `static` function marked `used`. Now nothing
  is wrong. The other projects have not been tried.
- **The checkers** took minutes or too much memory for large programs, refused stub libraries, and did not
  know subsection 9 of `linking`. Now the slowest file, Boa
  with `--no-gc-sections` (190 MB), takes 40 seconds.
