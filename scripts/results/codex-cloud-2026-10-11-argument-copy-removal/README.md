# Reuse the loaded program name

Source commit: `ba1e4030d29f10cbadd80d4d2bbec3506825c20d`.
The user requested retaining this cleanup despite the earlier inconclusive
timing trial. No new benchmark speedup or performance equivalence is claimed.

The response loader retains original argv[0]: a span into its existing Linux
command-line buffer, or the already-created OsString in its environment fallback.
Native frontend routing and invocation setup borrow that name. ELF parsing uses
it for MinGW defaults and lld-link name detection, removing three full
`args_os().next()` command-line copies from normal native executable links.
The cached global lld-link name lookup is replaced with invocation-local flags.
Original names, case-insensitive lld-link/link aliases, explicit emulations and
response-file expansion remain supported.

Legacy parser APIs still obtain the process name themselves, once, for callers
that do not supply it. The new explicit-name parser API and
`Invocation::with_program` allow callers to reuse their own loaded name.
Invocation now borrows the supplied program name, reflected in its lifetime.
GNU/LLVM plugin re-execution still copies the arguments it must pass to its
companion; that necessary handoff is outside this cleanup.

Validation on the existing GNU x86-64 cloud host:

- 72 parser/response tests passed, including new program-name, environment
  fallback, response-expansion, MinGW and lld-link default checks.
- Root package Clippy with all targets and warnings denied passed. All 609
  first-party crates passed the size check; wildcard-import checks passed.
- An ordinary locked Cargo release build produced both executables without
  caller Rust flags or wrappers. Exact artifact hashes are in `receipts.json`.
- All 28 before/after corpus comparisons (14 cases at one and four threads)
  produced byte-identical outputs: 56 verified fresh links.
- Both executables passed explicit WebAssembly selection, wasm-ld/bald-wasm
  names, MinGW naming and case-insensitive lld-link naming, directly and through
  response files. All 20 before/after comparisons matched: 40 links. WebAssembly
  headers and answer=42 bytecode, PE headers/answer=42 code, and MinGW heap/base
  file behavior were checked; Windows/WebAssembly execution was not claimed.
- Static PIE packaging, the dynamic companion, actual GCC/LLVMgold executable
  LTO links, LLVM full/ThinLTO PE output, fork/no-fork completion and missing-host
  diagnostics passed through `scripts/check-linux-release-runtime.py`.
- Full environment validation passed 84 functional checks and traced 4,002
  input identities. Compressed readiness evidence is archived here and the
  environment's readiness record selects the new binaries. Nothing was
  published to a package registry or merged into main.

The previous diagnostic's probe binary is preserved byte-for-byte. Its build
recipe now rejects cached library hashes that differ from its original receipts,
since compiling this source update overwrites the same Cargo cache paths.
The expected stale-library rejection was checked without overwriting that probe.

Logs, raw output comparisons and verification scripts accompany this report.
The scripts use the retained installed baseline in
`/workspace/bench-cloud/followup-install-root/bin/`; new binaries are selected
from `target/release/`. Adapt workspace paths when reproducing elsewhere.
The alias diagnostic requires LLVM's clang; the runtime diagnostic requires
the pinned LLVM library and Bald adapter recorded in `verify.sh`.
The reproducible CI build cache created for this turn was removed after its
checks passed. No dataset, reference binary or frozen baseline was removed.
