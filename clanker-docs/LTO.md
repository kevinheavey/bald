# LTO build and runtime requirements

## ELF

ELF LTO uses the compiler's linker plugin. GCC uses `liblto_plugin` and
Clang uses `LLVMgold`. Install the plugin and runtime supplied by your
compiler toolchain. If discovery misses the plugin in a Nix store or another
toolchain prefix, set `BALD_LLVM_PLUGIN` to the absolute path of its
`LLVMgold.so`. See the [ELF LTO compatibility notes](compatibility.md#lto).

## Mach-O, PE/COFF, and WebAssembly

The SDK used to build Bald and the runtime used for a link are separate
selections. Building against LLVM A does not restrict LTO to LLVM A.

| Phase | Requirement |
| --- | --- |
| Source build that embeds an LLVM helper | A shared LLVM development SDK and compatible C++ compiler build the embedded helper. LLVM itself remains external. |
| Native-object linking | No LLVM runtime, headers, compiler, or helper cache is needed. |
| LTO with a matching embedded, installed, or cached helper | A compatible LLVM runtime. Headers and a C++ compiler are not needed for each link. The embedded helper needs usable private storage to be extracted. |
| LTO with another runtime and no matching helper | A matching shared development SDK and compiler can build and cache a helper once. Discovery checks both the selected libLTO wrapper and the loaded LLVM core library's SDK locations. |
| Runtime-only PE/Wasm installation without a matching helper | Insufficient for LTO. Supply a matching prebuilt helper or install the matching development SDK. A runtime version number alone does not guarantee helper ABI compatibility. |

Ordinary Mach-O LTO can use libLTO's C API when no helper is available,
including when the embedded helper cannot be extracted into its cache.
Controls that require a helper still fail; explicit helper overrides remain
strict. A prebuilt helper installed beside the runtime or linker can be used
without a writable extraction/build cache. `--verbose` reports helper failures
and the Mach-O C API fallback.

The C API has no symbol resolutions, so Bald compensates around it: names
that several ThinLTO modules define are passed as cross-referenced (or the
prevailing copy is internalized away), as are names that a ThinLTO module's
assembly refers to and the module itself defines; the full LTO object comes
before the ThinLTO ones, which is LLVM's own order and decides the order of
initializers; and a strong default-visibility definition stays exported after
libLTO's module merge hides it for a weak hidden copy.

A link reads each module once, without function bodies. LLVM must read a whole
module to say what its auto-link options are, so Bald asks only when the
module's metadata names some. Asking always, one module after another, took
about 6 ms for a 190 KB C++ module: with every object in the ThinLTO cache, a
link of 200 such modules went from 1.66 s to 0.35 s without it (Apple's `ld`:
0.39 s; Apple M4, busy, 15 rounds, 2026-12-25).

With either backend, Mach-O LTO runs again when generated code refers to a
name that only bitcode defines: a libcall whose definition was in an archive
member not loaded yet, or was dropped because LLVM does not list the libcall
(`___bzero` on x86-64). The next round preserves it. What module assembly
defines is known only from the bitcode's symbol table and the generated
object: such a name keeps the object's `.private_extern`, and is never assumed
to be within PC-relative reach, since it can be absolute.

An archive member loaded for generated code (a stack probe such as
`__chkstk`, `__divti3`) also starts another round in PE and Mach-O links, since
the native definitions it brings may change what LLVM should do. Each round
works out the resolution of every bitcode symbol again, but LLVM runs only if
its input changed: the modules, the COMDATs kept and rejected, and the
resolutions (`Compiler::run_after`). Otherwise the last round's objects are
used again. Two cases still compile twice. In a PE ThinLTO link, a name that
one generated object takes from another counts as visible in the next round, and
LLVM may then treat a variable differently. libLTO's C API, used where no
helper matches, prints messages that a skipped compilation would not repeat.
Links that save intermediate files or ask LLVM for reports compile again too.

See the [Mach-O and PE LTO compatibility notes](compatibility.md#llvm-lto-mach-o-and-pe)
and the [WebAssembly LTO guide](../crates/bald-wasm/LTO.md) for backend selection.

## Profile-guided Mach-O links

Full LTO and ThinLTO can instrument a program and apply a context-sensitive
profile after inlining. Both steps require a matching LLVM helper. Links
that select only native objects ignore the profile options.

1. Compile training bitcode with `-flto` or `-flto=thin` and
   `-fcs-profile-generate`. Clang marks the profile format so LLVM can
   use the resulting counts. Link with `--cs-profile-generate` and
   Clang's profiling runtime (`libclang_rt.profile_osx.a`). Clang can
   supply both when you also pass `-fcs-profile-generate` at link time.
   In this mode `--cs-profile-path=PATH` names an output for the runtime.
   Bald does not read it.
2. Run the instrumented executable on a representative workload. For
   example, use `LLVM_PROFILE_FILE=run.profraw ./program` to choose the
   output explicitly. Merge counters with
   `llvm-profdata merge run.profraw -o run.profdata`.
3. Recompile without `-fcs-profile-generate` and link with
   `--cs-profile-path=run.profdata` alone.
   LLVM reports control-flow mismatches by default. The last of
   `--no-pgo-warn-mismatch` and `--pgo-warn-mismatch` controls this warning.

The generic Bald driver also accepts `--lto-cs-profile-generate` and
`--lto-cs-profile-file=PATH` for Mach-O links. Use `--lto-sample-profile=PATH`
with that driver for LLVM sample profiles. Bald records profile inputs as
link dependencies and includes their contents in the ThinLTO cache key.

## Bald's own ThinLTO cache

An `--incremental` link that names no ThinLTO cache keeps one beside its
relink cache. It is optional, so nothing wrong with it may cost more than a
recompile. LLVM's own cache code takes an entry as it finds it, and ends the
process when it cannot write one.

- PE, Mach-O and WebAssembly: the helper reads and writes this cache itself.
  An entry ends with a hash of its object; one that does not match is a miss.
  An entry that cannot be written is left out.
- ELF, and libLTO's C API: LLVM reads and writes the cache, so Bald keeps a
  list of the entries' hashes, `bald-checks`, beside them. Before the link,
  entries of another size than listed go. After it, the hashes of the objects
  tell whether another damaged entry was used; it goes, and the modules
  compile again. Without room on the disk for the objects, about the size of
  the bitcode, the link uses no cache.

A cache that the command line names is LLVM's, as with LLD. GCC's incremental
cache (`-flto-incremental`) has no such check.

## ThinLTO's threads

As with LLD, `--threads=N` is the default of `--thinlto-jobs=N` in every
format. For ELF Bald passes it to LLVMgold as `jobs=N`, also when it comes
from `BALD_THREADS`.

## Cross-compiling Bald with LTO

The adapter runs inside Bald. For example, to build a linker that runs on
AArch64 Linux and emits WebAssembly, use an AArch64 shared LLVM SDK with
the WebAssembly backend. The build machine must be able to run both tools
below. The target machine needs the matching LLVM runtime.

```sh
export LLVM_CONFIG_aarch64_unknown_linux_gnu=/opt/cross/bin/aarch64-llvm-config
export CXX_aarch64_unknown_linux_gnu=/opt/cross/bin/aarch64-linux-gnu-clang++
export CARGO_TARGET_AARCH64_UNKNOWN_LINUX_GNU_LINKER=aarch64-linux-gnu-gcc
cargo build --locked -p bald-wasm --target aarch64-unknown-linux-gnu
```

The paths above are examples. Install the Rust target and configure the
usual C toolchain for any native dependencies. For a cross-build, Bald
checks `LLVM_CONFIG_<target>` and `CXX_<target>` first (replace hyphens with
underscores), then `LLVM_CONFIG` and `CXX` respectively. Both tools must be
explicit. Each value names one executable.

* Use a host-runnable `llvm-config` or wrapper that reports the target SDK's
  version, ABI (`--host-target`), headers, libraries and flags. Paths must
  resolve on the build machine, including any sysroot prefix.
* Use a C++17 cross compiler or wrapper configured to compile **and link**
  for that target. For Clang, a wrapper can supply `--target`, `--sysroot`
  and the appropriate linker.

Cargo checks the file format, architecture, byte order and required exports
of the target libLTO and helper without executing them. A native build also
runs the helper's intrinsic lookup test and compares the loaded runtimes.
On the target, Bald checks the helper version, request ABI and LLVM runtime
identity when opening the helper.

Bald embeds the helper and omits the cross SDK's libLTO path and the
automatic SDK rpath. Ensure the target loader can resolve libLLVM, and put
the matching Clang on the target's `PATH` or pass `--lto-library=PATH`.
For the `bald-lto-built` tests under a Cargo target runner, set
`BALD_TEST_LTO_LIBRARY` to the target's libLTO path.

The [cross-build workflow](../.github/workflows/cross-lto.yml) runs Linux
GNU builds for AArch64, RISC-V 64 and big-endian s390x under QEMU. It also
builds for x86-64 musl from a glibc host and for ARM64 macOS and Windows
from x86-64 Rust. Each target runs Full LTO and ThinLTO with the embedded
helper, an explicit standalone helper and an offline catalog.

On musl, build the linker with dynamic linking so it can load shared LLVM.
The Alpine example sets `-C target-feature=-crt-static` and
`-C link-self-contained=no` for the Rust target. Its interpreter path points
inside the temporary SDK for testing. For deployment, use the musl loader
and shared libraries installed on the target.

### Cross-compiling a standalone helper

Run the host's `bald-lto-build` with the target triple of the machine that
will run Bald. With the two SDK variables above, choose one of these outputs.

```sh
# Install a versioned helper beside the target linker.
bald-lto-build --target aarch64-unknown-linux-gnu --install-dir staging/bin

# Or add a helper to an offline release catalog.
bald-lto-build --target aarch64-unknown-linux-gnu --bundle-dir release/lib/bald/lto-helpers
```

Use `--output PATH` for an exact filename. Explicit `--llvm-config` and
`--cxx` paths override the target-specific and unqualified variables.
Omitting `--target` or specifying the host triple keeps native verification.
For a different triple, the CLI checks the target binaries without loading
them, just as Cargo does.

For a cross-built catalog, the CLI hashes the target SDK's shared libLLVM
image. If discovery fails or the target loader uses a different file, pass
`--runtime-image PATH` pointing to the exact libLLVM shared object, dylib
or DLL that provides the LLVM runtime on the target. A libLTO wrapper or
Windows import library won't work. The catalog contains only the helper
and metadata. Test it with the intended target runtime before shipping.

## Warnings of cached ThinLTO modules

A module that LLVM's ThinLTO cache answers for is not compiled, so it does not
warn again: with `--fatal-warnings`, a link failed once and then passed. LLD
has this flaw with `--thinlto-cache-dir`. Bald takes a module that warned out
of the cache after the link, so that it is compiled, and warns, each time. The
helper knows which module warned. LLVM's gold plugin does not say: there the
entries that this link added go, unless the warning names a function, which
tells whose they are.

Two cases stay. libLTO's C API, used when no helper matches, prints warnings
itself, so Bald cannot count them, for `--fatal-warnings` or for the cache.
GCC 15's `-flto-incremental`, which `--incremental` links use, keeps its own
cache and prints its warnings itself too.
