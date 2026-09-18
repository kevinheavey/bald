# In-process LLVM helper

Removed the C++ worker executable and the Rust full-LTO self-spawn path. Native
and Wasm callers use the same synchronous C bridge. Requests borrow bitcode;
objects return through callbacks. There are no transport temporary files, input
bundles, output range records, or executable version probes. The binary request
format is now version 3 and contains only in-process fields.

A new 156-line Rust bridge crate owns dynamic-library handles and the callback
boundary. The metadata reader no longer owns the compiler interface. Native
unsupported-resolution status remains typed across the C boundary.

The replacement legacy full-LTO entry point creates a fresh LLVM context and
code generator for each call and applies its options explicitly, bypassing the
libLTO wrapper's first-generator option guard. Shared LLVM options still belong
to the link's Session. Tests alternate O2/O0/O2/O0 within one process, and run
mixed full/ThinLTO same-size COMDAT fallback with explicit O0 and O2.

This change preserves the existing fallback for non-Any native COMDAT rules;
it does not implement those rules in the newer LTO resolution coordinator.

## Packaging

Manifest version 2 names libLTO and its matching helper. Generic packaging uses
a shared LLVM SDK; the helper must share libLTO's LLVM runtime. The Windows/Wine
source builder embeds the bridge directly in libLTO, allowing its static LLVM
archives to use the same runtime without building a subprocess executable.
The existing --lto-worker/BALD_LTO_WORKER overrides now name a shared library.
Backends must be rebuilt when upgrading. No subprocess compatibility mode remains.

## Validation

- LLVM 18 and LLVM 22 shared helpers build and load.
- All 25 LTO-focused Wasm tests pass (none skipped).
- Native regression passes for Mach-O arm64, COFF arm64 and COFF x86-64,
  including weak/common resolution, mixed pipelines, COMDAT fallback,
  optimization controls and cache invalidation when helpers change.
- LLVM 22 metadata/full/ThinLTO repeated-call integration passes for wasm32/64,
  including binary truncation and resolution errors.
- Package relocation/runtime tests pass for both linker entry points.
- All 52 isolated links pass in a fresh filesystem without host LLVM.
- Static MinGW combined libLTO/helper builds; all 18 Wine cases pass across
  wasm32/64, native/full/ThinLTO, direct/archive/partial links. Missing-component
  checks preserve existing outputs. This is not native MSVC/macOS acceptance.
- strace process traces of a Wasm full-LTO link and configured native COFF
  full-LTO link each show exactly one execve and no non-thread clones.
- Strict Clippy, Windows GNU builds, fuzz workspace check, protocol unit test,
  package-host unit tests and the 1,000-line limit across 350 crates pass.

No whole-link performance claim is made from these correctness checks.
