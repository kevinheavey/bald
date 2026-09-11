# WebAssembly LTO toolchain packaging — 2026-09-11

The Linux packaging command builds bald and its WebAssembly LLVM backend against
a selected development SDK. It installs `bald`, `bald-wasm`, a `wasm-ld` alias,
the worker, `libLTO`, and the LLVM shared libraries required by the backend.
It does not include compiler executables, headers or the full LLVM distribution.
ELF, Mach-O and PE retain their existing compiler-supplied LTO integrations.

An installation-relative manifest selects the WebAssembly reader and worker
together for ordinary and advanced LTO. Explicit `--lto-backend` selects a backend
directory. The previous library/worker overrides bypass automatic package
selection. Broken installed manifests fail without silently selecting a host SDK.
Native-object linking does not load the backend.

## Validation

- Built release and ci-test packages with Ubuntu LLVM 18.1.3 on
  x86_64-pc-linux-gnu, glibc 2.39, using two build jobs.
- Built the final package beneath a directory containing spaces, then moved it.
- Package tests verify file hashes, move the installation again, remove LLVM
  from PATH, and use loader traces to verify LLVM comes from the moved package.
- Full and ThinLTO passed in wasm32 and memory64 through both entry points,
  including ordinary flags, advanced controls, explicit backend selection,
  and mixed native/bitcode inputs. Output functions return 42 in Node.
- Partial links produce objects consumable with the worker removed.
- Clang driver integration passed with `-fuse-ld=/absolute/path/to/wasm-ld`.
  The test checks bald's backend diagnostic and rejects unused driver options.
  Clang 18's WebAssembly driver ignored `--ld-path`; the documented command uses
  the verified `-fuse-ld` form.
- Missing files, unsupported manifests, version mismatch, invalid paths and
  conflicting overrides fail while preserving an existing output. Explicit
  library/worker selection can bypass a broken automatic manifest.
- A forced compiler failure published no installation. Packaging refuses an
  existing output directory before building or changing its contents.
- All 144 integration tests passed for each entry point; seven Rust unit tests,
  clippy, formatting and Python syntax checks passed.
- CI now includes package construction and relocation acceptance on Linux.

## Artifact and limits

The local release installation is `target/dist/bald-wasm-linux-llvm18`; its
matching archive is `target/dist/bald-wasm-linux-llvm18.tar.gz`. The installation
contains about 233 MB of files, excluding the duplicate size of the alias.
`package.json` records LLVM version, build libc, file hashes and remaining
non-LLVM shared-library dependencies. LLVM notices and referenced license texts
are included.

This validates Linux x86-64 with LLVM 18.1.3, not every Linux distribution or
compiler release. Compatible host system libraries remain necessary. macOS and
Windows packaging are not implemented by this script. The package does not change
LLVM bitcode compatibility or remove the existing LTO worker process overhead.

```sh
python3 scripts/package-wasm-toolchain.py --llvm-config llvm-config \
  --output /path/to/new-installation
RAYON_NUM_THREADS=2 python3 scripts/test-wasm-package.py \
  --package /path/to/new-installation --clang /path/to/matching/clang
```
