# Second session correctness review — 2026-10-12

Reviewed the session's runtime, dispatch, argument and pool changes again,
including the response-stream fix in `f8e7b7e8f`. This pass focused on global
build flags, failure paths and companion configuration. One additional bug was
confirmed; no other confirmed defect was found in this pass.

## Confirmed bug: globally forced static companions could segfault

`RUSTFLAGS="-C target-feature=+crt-static"` makes both executables static on GNU
Linux. The original companion entry point never registered a loader guard.
An LLVM LTO request therefore attempted to load LLVM into static glibc, whose
dynamic TLS support is unsuitable for this library. The test's ordinary dynamic
companion linked the input successfully; the forced-static original entry point
terminated with SIGSEGV (return code -11) and produced no output.

The new companion entry point registers a rejecting loader policy when compiled
with GNU/Linux crt-static. Both the shared-library and GNU plugin loaders check
this policy before loading a plugin. The diagnostic tells the user to rebuild
without globally forcing crt-static. Native object links still work. A renamed
forced-static companion receives the same diagnostic. The guard is independent
of executable naming and requires no re-execution or response replay.

Default Cargo installs keep the companion dynamic and do not activate this
guard. Bald's existing package policy already makes the primary static PIE
without globally setting crt-static; that policy and the CPU optimizations are
unchanged. These checks do not establish new performance measurements.

## Reproduction and validation

Both static test companions were built from their actual entry-point source,
using the same release rlibs and rustc with `-C target-feature=+crt-static`.
The before source is the exact `f8e7b7e8f` entry point. Both final compilations
completed successfully. ELF checks confirm that the static variants have no
PT_INTERP or DT_NEEDED, and that the ordinary control is dynamic. Core dumps
were disabled in test children. Build plans and executable receipts are archived.
This is a focused entry-point/runtime test using cached release dependencies,
not a full global-static rebuild or a performance comparison.

- 25 real-process checks passed: native ELF outputs returned 42; ordinary
  dynamic GCC/LLVM links succeeded; guarded static direct and primary-handoff
  requests returned the expected error without output; fork and renamed-entry
  cases passed; the original static LLVM case reproduced SIGSEGV.
- The isolated Cargo-install check compiles the actual companion entry point
  against small registration fixtures. Default, explicit dynamic, missing SDK,
  debug and global-static policies passed, including ELF runtime checks.
- 29 targeted native-process, response, CPU-feature, byte-search and pool tests
  passed. Root all-target Clippy with warnings denied, formatting, crate-size
  (615 crates), wildcard-import and patch-whitespace checks passed.

Earlier response-stream regression evidence remains in the first review report.
The exact tested patch and this pass's logs and runtime rows are archived here.

## Integration

Main advanced to `8dd115057` during this review, with independent DLL RVA
reader fixes and archived ARM measurements. The guard fix rebased without
conflicts. The combined tree passed 15 native-process and DLL-import tests,
root all-target Clippy, formatting and whitespace checks. The runtime fixtures
above were built before those independent updates, from the archived base and
patch; this review did not requalify the other changes' performance evidence.
