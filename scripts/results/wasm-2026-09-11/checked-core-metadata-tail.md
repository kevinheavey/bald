# Reuse successful core validation (2026-09-13)

The overlap route records the checked core boundary. All subsequent emitter
and build-ID operations append custom sections; they do not change that core.
On success, finish by parsing the appended custom sections with the same
wasmparser reader, retaining framing/UTF-8 checks and original error offsets.
Custom-section payloads are opaque to Validator as before. An unexpected
standard section takes full structure/body validation. A failed core check
retains the previous full structural recheck and diagnostic precedence.
No function validation, malformed-input rejection or output check is disabled.

The new differential unit test compares full validation on every prefix and
single-byte mutations of multiple custom sections, overflowing lengths,
non-custom fallback, malformed core structure and invalid boundary arguments.
The existing pipeline test checks invalid bodies, exact 1/2/4/8-worker bytes
and preservation of a previous output, including SHA1 build IDs.

38 Wasm units, strict clippy and 176 integration tests pass (nine skips).
Package relocation, 52 isolated links without host LLVM, 60 resolution-stress
runtime checks and 24 duplicate-symbol controls pass.

## Focused confirmation

Plain release attribution removes about 1.4–1.8M instructions on each of six
two/four-worker C++/JSON rows. Eight-pair elapsed samples are noisy and mixed;
the retained raw results include the JSON32 two-worker regression in that screen.

The optimized candidate includes borrowed native symbols plus this change and
a fresh Rust profile. Spend 32 paired samples per metric only on the four close
rows, with two warmups/RSS samples, CPUs24–31 and matched worker counts. Each
link produces a fresh output. Runtime, requested exports, exact prior/current
Bald bytes, SDK/tuned-SDK bytes, and all cache hashes/mtimes are checked.

| Warm case | Workers | Bald ms | SDK22 ms | SDK22 + rpmalloc ms | Paired wins vs tuned |
| --- | ---: | ---: | ---: | ---: | ---: |
| JSON32 | 2 | 53.721 | 56.601 | 55.661 | 26/32 |
| JSON32 | 4 | 51.200 | 53.633 | 52.668 | 26/32 |
| JSON64 | 2 | 53.750 | 57.310 | 55.881 | 23/32 |
| SQLite32 | 4 | 33.342 | 37.528 | 36.668 | 26/32 |

The median paired ratios against tuned SDK are 0.972, 0.960, 0.966 and 0.911.
SQLite's retained CLI-lifetime baseline is 33.784 ms, so the earlier apparent
regression does not repeat. These results close the observed tight rows on this
host; broader current-candidate fresh-LTO/WASI/worker-count checks are separate.
This is not a proof of universal or world-wide leadership.

## Reproduction

Source/toolchain key:
`19704d6c33fc042770ede5e0ec90452be664b471f46156021958d3bd5d643e8e`.
Rust build/training root: `/tmp/bald-wasm-rust-tail.Usn8AZ`.
Training retains 29,748 unchanged and 17,526 fresh records, with the previous
native/Lua/zlib/regex corpus and pristine LLVM backend. C++ iostream, JSON and
SQLite comparison sources remain excluded; shared runtime-library overlap is
acknowledged. The repository-wide default profile remains unchanged.

Packages: `/tmp/bald-wasm-hostlto.CvvsHG/tail-pgo-package` and
`/tmp/bald-wasm-hostlto.CvvsHG/wasi-tail-pgo-package` (producer-matched backends).
`checked-core-metadata-tail-records.tar.gz` contains the retained Rust profile,
source key, training identity, commands, raw measurements and test logs. Check
the extracted source key with `scripts/pgo-source-key.py --check` before a
profile-use build; use the recorded RELR flag and `--binaries-dir` when packaging.
