# Checking an LLVM LTO link

Validate a static, nonincremental, unstripped x86-64 ELF executable from a
single successful `--save-temps` link. Use a fresh directory, ordinary
filenames, one native entry object defining `_start`, then an ordered list
of direct Clang bitcode inputs. Use no section GC, build ID, archives,
linker scripts or library search. Keep every input and sidecar unchanged.

```sh
cargo build --locked -p bald-validate-lto --example verify_lto
# In the fresh directory after linking with -o app and --save-temps
/path/to/target/debug/examples/verify_lto thin app entry.o a.o b.o
```

For full LTO use `full` instead of `thin`. The example reads
`app.resolution.txt` and either `app.lto.o` or `app.lto.a.o` and
`app.lto.b.o`. The library accepts these bytes directly. Neither runs a
compiler or linker. This is a separate profile from invocation capture.

* Check LLVM's single-module bitstream envelope, summary kind, and
  version 3 IR symbol table against the module's function declarations.
  Accept plain global functions with default visibility and strong or
  weak definitions. Require all IR references resolved within the set.
* Derive prevailing definitions and external visibility from the native
  references and the ordered modules. Check every module and symbol
  row, including exact `p`, `l` and `x` resolution flags. Exclude native
  definitions competing with IR, and externally referenced symbols with
  multiple IR rows. Check exported native function ownership by module
  for ThinLTO. Full LTO has one generated object.
* Pass the entry object and generated objects to the ordinary
  [native validator](../bald-validate/README.md). Every contribution and
  relocation must agree with the executable.

The caller supplies the original, associated files. The compiler is
trusted for imports, optimization and code generation. Agreement cannot
prove that code generation was correct, that the optimizer honored the
resolution file, or that a matching stale object and image came from the
intended compiler run.

## Tests

```sh
cargo test --locked -p bald-validate-lto
BALD_INTERNAL_TEST_LTO_LINKER="$PWD/target/release/bald-elf" \
    cargo test --locked -p bald-validate-lto
```

Use a matched Clang, LLD and llvm-dis toolchain on x86-64 Linux. The
second run needs an LTO-enabled Bald and LLVMgold from the same
toolchain. See the [toolchain requirements](../../clanker-docs/LTO.md).
Tests cover both modes, a changed function imported into an unchanged
module, a stale generated object, changed executable bytes, swapped
prevailing decisions, missing visibility and malformed bitcode.
