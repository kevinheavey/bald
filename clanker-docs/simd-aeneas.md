# Checking the x86 SIMD kernels with Aeneas

Run `scripts/check-simd-aeneas.sh /path/to/aeneas` on x86-64 Linux.
The script pins the Aeneas commit, checks its Charon revision and verifies
the fearless_simd archive against Cargo.lock. It uses Python 3.11 or newer,
the Rust nightly from Charon and Lean 4.36. The build commands for the fork
are in `.github/workflows/simd-aeneas.yml`. Use a separate checkout if you
also check RELR, which pins an earlier Aeneas commit. An absolute path in
`FEARLESS_SIMD_ARCHIVE` selects an already downloaded crate.

The workflow runs for pull requests and main pushes touching the five
crates, dependency pins or proof inputs. Rust extraction, generated Lean and
compiled modules live in a temporary directory. The check rejects unresolved
externals, proof placeholders, Lean warnings and unexpected proof axioms.

## What the theorems cover

* `Scan.scanners` proves that the SSE2 and AVX2 entry points succeed and
  return the first zero byte or the length. The only length assumption is
  Rust's size limit of isize::MAX bytes per slice. The loop invariant keeps
  the cursor at or before the first zero. This covers empty slices, multiple
  zeroes, vector boundaries, the optional 16-byte block and scalar tails.
* `Gdb.equivalent` proves equality of the AVX2 and scalar hashes for every
  byte slice. Each implementation returns the fold starting at zero and
  updating `r = 67 * r + ascii_lower(byte) - 113` modulo 2^32. This includes
  the 16-byte horizontal reduction, the scalar eight-byte loop, chunk
  splitting, iterator exhaustion and both tails.
* `MaskProofs.directives` identifies each COFF mask bit with membership in
  the set of seven special bytes. `MaskProofs.merge` gives the first NUL
  position in a 16-byte merge block, including the no-match sentinel.
  `MaskProofs.archive32` and `archive64` establish per-byte equality with
  the repeated little-endian representation of a decoded offset. The slice
  loads require a complete block. These theorems cover only the SIMD
  expressions in these three callers. The surrounding loops, offset decoding,
  dispatch, parser behavior and merge hash computation remain outside them.

## Trusted boundary

`scripts/extract-simd-aeneas.py` selects production code by source markers.
For the hash it removes the target-feature macro wrapper and evaluates the
production constant tables with rustc before translation. The proof checks
the resulting coefficients against the serial recurrence. The last three
kernels receive the SSE2 token and any decoded offset as arguments. Review
the source markers and these boundaries when changing the Rust structure.

We trust the extractor, the Rust compiler, Charon, Aeneas, the standard
library models including the local ASCII lowercase definition, and the
fork's lane semantics for fearless_simd 1.3.0. CPU feature detection must
supply a valid token. The proofs do not establish machine-code correctness,
runtime performance or support for other SIMD instruction families.
