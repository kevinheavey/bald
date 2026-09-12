# Reuse LLVM in process and share buffers (2026-09-12)

The metadata library can now expose the same worker implementation through a
small, versioned C interface. Rust retains input slices until compilation returns;
LLVM owns named wrappers and copies completed native objects through a callback.
No LLVM objects escape the call. There is no separate optimizer, whole-request
cache or new scheduler. JSON still carries options, identifiers and resolutions;
bitcode and generated objects no longer pass through temporary files.

The one-shot subprocess keeps its existing process-lifetime graph ownership.
The embedded path instead destroys every compiler graph before returning and
does not reparse already-configured LLVM command-line options between rounds.
It uses the same shared LLVM as libLTO and the metadata reader.

Fresh shared-SDK packages enable this capability by default. `--no-in-process`
when packaging retains subprocess isolation. Explicit legacy/custom workers,
older manifests, missing metadata readers and older readers without the new
export retain the existing subprocess path. A fatal LLVM code-generation error
now terminates the linker itself on the embedded route, rather than a child;
this is not equivalent fault isolation. Final-output transaction checks remain.

Eight-sample paired warm C++ ThinLTO screen, four threads/CPUs 24–31:

| Transport | Elapsed | Instructions |
|---|---:|---:|
| Subprocess + bundled files | 64.77 ms | 280.27 M |
| Embedded, still bundled files (rejected intermediate) | 58.05 ms | 280.77 M |
| Embedded, borrowed inputs + output callbacks | 49.29 ms | 278.87 M |

Outputs match byte-for-byte across all three arms; cached objects retain their
hashes and mtimes. The remaining `v2` interface avoids reusing the experimental
file-only prototype's `v1` signature. A separate direct-buffer cache screen is
668.25/798.13 ms cold and 48.85/45.29 ms warm (Bald/SDK LLD). Warm still loses.
A diagnostic trace records 12.92 ms input handling, 21.60 ms LLVM execution and
4.35 ms name emission; it is not an elapsed benchmark sample.

Fresh Rust PGO plus the existing RELR link flag reduces 278.89 to 250.41 million
instructions and 49.22 to 48.23 ms in a subsequent paired screen. Its independent
cache run is 666.35/790.47 ms cold and 50.01/46.22 ms warm. Do not pool the runs
or call this a warm win. The profile trains the existing native corpus plus
Lua/zlib32 and separate regex/container C++; timed iostream/vector and JSON
programs are held out, although their runtime libraries overlap. All 15 training
records pass. Unchanged-function retention reuses 29,748 records and takes
17,444 fresh records. The source key is
`5a9b5236b0522c0556b8a129897aa1f792015596185db70ae8ad4fa3160e972f`;
the retained profile SHA256 is
`ed0e3a6dcba8b749ddfe8bc35239bdb6e66473ac1c51a258d5ba92ebf4998df6`.
Neither the committed global profile nor its keys is replaced.

Four fresh-copy blocks in the existing Rust benchmark runner show PGO effects
against plain release: musl -9.46%, mid9 -9.88%, mold self-link -3.30%, sectioned
mold +0.73%, Rust debug -3.96%. These are descriptive controls, not global PGO
acceptance. No 128-block campaign was used.

## Validation

- 169 integration tests pass with the system compiler/reference (nine optional
  skips), plus 60 randomized runtime and 24 duplicate-symbol controls.
- The real LLVM differential test compares subprocess/direct native bytes and
  repeatedly compiles wasm32/64 full/ThinLTO in one LLVM instance. Malformed
  requests, module-count mismatches and invalid bitcode return errors.
- All ten LLVM and 33 Wasm unit tests and strict clippy pass. Both LLVM 18 and
  LLVM 22 shared worker builds succeed.
- Package relocation/strict selection/output preservation and 52 links inside
  an isolated root without host LLVM pass, through both executables.
- Distributed ThinLTO, cache pruning, imports/index-only/path rewriting,
  optimization controls and saved objects pass with the matching SDK. Clang 18
  could not consume the LLVM 22 distributed index correctly; that mismatched
  attempt is retained as a failed diagnostic, not successful coverage.
- The forced-retirement fixture executes at least two LLVM rounds in full and
  ThinLTO, with exact subprocess/direct output bytes and unchanged warm objects.

A clean final `unique-package` native rerun confirms all eleven previous wins
against SDK LLD and the installed LLVM23 snapshot, with identical Bald output
bytes. For example JSON32 is 35.05/53.32/66.27 ms and Rust pulldown-cmark is
22.56/32.45/42.61 ms (Bald/SDK/LLVM23). That is the non-embedded native path.

RSS in these records is the measurement helper's maximum-process high-water
mark. Moving child allocations into the parent changes what this metric counts:
it is not a simultaneous whole-process-tree memory comparison. Do not infer
total memory savings or regression from those figures alone.

[Records, package identities, profiles and replay helpers](direct-llvm-buffers-records.tar.gz)
preserve the evidence. Current tuned LTO opponents, wider application/cache
coverage, WASI LTO and other hosts remain unfinished; no comprehensive or
world-fastest claim is established.
