# WebAssembly LTO without host LLVM

The release package passed 52 links inside a newly constructed filesystem, using
private mount and PID namespaces and a private proc mount. The root contained
only the package, its declared non-LLVM runtime libraries, ELF interpreters,
device nodes, temporary/output directories and precompiled fixture objects.
No host `/usr`, compiler executables, loader cache or LLVM installation was
available to the linker. Fixtures were compiled on the host; Node validated
results outside the isolated root.

The checks cover both bald entry points, full/ThinLTO, wasm32/memory64, mixed
native/bitcode inputs, ordinary and advanced controls, explicit backend selection,
saved temporaries, populated ThinLTO caches and repeated links, distributed index
and import files, and partial output. Removing the entire backend still permits
native and partial-object links to run successfully.

Two negative controls were exercised through each entry point:

- Removing the packaged LLVM shared library causes an error instead of resolving
  that library from the host installation.
- Removing the whole backend rejects bitcode instead of finding a host compiler.

All four failures preserve the existing output file. The first negative control
exposed a diagnostic defect: the Unix loader reported `Success (os error 0)`
because it used `errno` after `dlopen`. The loader now uses `dlerror`, so the error
identifies the missing LLVM shared library. A Linux/glibc unit test covers the
loader-specific diagnostic.

The final release package also passed the existing relocation, package-hash,
Clang-driver, selection/override and output-preservation tests. The loader unit
test, clippy, formatting and Python syntax checks passed. The isolated test is
now required by the Linux WebAssembly CI job; it fails rather than skipping if
the isolation facilities are unavailable.

Raw results, the package manifest hash and the exact link cases are recorded in
[isolated-lto.json](isolated-lto.json). The updated local release archive is
`target/dist/bald-wasm-linux-llvm18-verified.tar.gz`.

This establishes dependency completeness for the tested Linux x86-64 / LLVM
18.1.3 package with the host's glibc 2.39 libraries. It does not establish ABI
compatibility with older distributions or other host platforms.

```sh
sudo python3 scripts/test-wasm-package-isolated.py \
  --package /path/to/package --clang /path/to/matching/clang \
  --report /tmp/isolated-lto.json
```
