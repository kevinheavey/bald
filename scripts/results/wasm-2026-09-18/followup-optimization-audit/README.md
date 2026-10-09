# Follow-up optimization and compatibility audit

Audited from 01bb2048. Scope: LLVM and GNU-plugin resolution, build and compiler
optimization settings, first-party compatibility probes, and live uses of
legacy/deprecated/version labels. Historical result logs and third-party source
are evidence, not current implementations, and were not rewritten.

## Confirmed runtime optimization loss: ELF exports

The GNU-plugin path marked every IR definition externally required for shared
links and export-all links. It did not respect hidden/internal visibility or
version-script localization. With LLVM 18 full LTO, a hidden noinline
secret(x)=x*x called only as secret(7) retained a parameterized multiply and a
jump from answer(). LLD instead emitted mov eax,49; ret.

133c6c4d makes dynamic roots conditional on exportability, using the existing
version-script classifier. Real native references remain roots even when the
symbol is hidden/localized. Relocatable links preserve all definitions for their
future link. The regression checks generated code and runs the shared libraries,
including native callers with a different argument and hidden partial-link
symbols. All 27 ELF shared-link integration tests passed.

## Removed unpublished helper compatibility

- Optional ordered-metadata and runtime-libcall entry-point probes supported
  older Bald helpers. The matching helper now supplies all required capabilities.
- Removed the duplicate ordered-reader export and the Rust fallback to an
  unordered helper. LLVM symbol-table producer mismatches still use libLTO's
  metadata parser: that handles external LLVM bitcode, not older Bald APIs.
- Explicitly selected helpers now supply metadata and runtime hints too;
  previously those paths were enabled only by packaged backend discovery.
- Removed the internal LTO protocol's numeric suffix and manifest version 2.
  The binary magic is BLDLTO followed by two zero bytes; the manifest describes
  the LLVM major, library and helper directly. Linker and helper are built together.
- Removed the PE patch magic's 05 suffix and stale v2 cache-layout comments.
  Cache contents remain checked and scoped to the writing linker executable.
- Corrected the parity document's obsolete claim that wrapped Wasm links fall
  back to less optimized compilation when a helper is missing.

LLVM version checks, target-format versions and Cargo package metadata remain.
They are not alternate implementations of released Bald APIs.

## Remaining findings, not claimed fixed

1. GCC auto-LTO routing injects lto-min-partition=2000/4000/6000 on sufficiently
   large many-core links and can cap backend concurrency at 48. This changes
   partition boundaries, not just worker placement. No emitted-code or runtime
   regression from this policy was demonstrated in this pass. It warrants a
   controlled generated-code/runtime comparison before being declared harmless
   or removed. See bald-gcc-lto-route and bald-gcc-lto-policy. GCC documents
   partitioning separately from parallel jobs in its
   [optimization options](https://gcc.gnu.org/onlinedocs/gcc/Optimize-Options.html).
2. Offline routing tooling still has real compatibility branches for capture
   schemas 1 through 7: route-analyze.py, route-pack.py and related sweep/replay
   tools. Captures are deliberately written outside Git. This pass did not
   establish which old capture sets remain in use, so those branches were
   identified rather than deleted. They are data-schema revisions, not linker
   release APIs, but remain a concrete cleanup candidate.
3. Performance-report tooling has compatibility handling for older measurement
   records; PGO scripts recognize compiler-generated naming conventions. These
   were not changed as part of the linker/helper cleanup.

No first-party Rust deprecated API annotation was found. The remaining live
legacy/deprecated terminology principally describes external contracts:
.gnu.linkonce, .ctors/.dtors, .zdebug, DT_RPATH, Wasm table/exception encodings,
LLVM producer conventions, PDB fields and RISC-V privileged-spec attributes.
Removing support solely because those contracts are old would reduce linker
compatibility. Bald's release ThinLTO setting was retained as previously agreed.

## Validation

- 27 ELF shared-link integration tests, including the new machine-code/runtime
  regression for hidden and version-script-local symbols.
- 26 Wasm LTO tests; LLVM 22 metadata equivalence and per-request settings tests.
- Native LTO COMDAT, optimization and helper-discovery suites.
- Metadata/protocol/cache/PE-incremental unit tests.
- Built an LLVM 18 package and tested relocation, both entry points, full/ThinLTO,
  wasm32/memory64, partial output, strict selection and output preservation.
- Clippy with warnings denied, Windows cross-check and the 1,000-line crate rule.

This is a source audit with targeted generated-code and correctness tests, not a
claim that every optimization opportunity or end-program runtime cost is settled.
