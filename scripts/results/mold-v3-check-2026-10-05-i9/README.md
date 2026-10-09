# Mold 3.0.0 against Mold 2.42.1 and Bald on the second host (2026-10-05)

Mold 3.0.0 (`8de38c35`) was released on 2026-10-05. This run checks whether it
changed Bald's margin. It is a check, not a qualification: one Bald build
against both Mold builds in the same rounds, so any movement in the margin
comes from Mold.

- Host: Intel Core i9-14900K, Linux 6.17.0, the same runner and corpus as the
  [10-05 qualification](../mold-qualification-2026-10-05-i9/README.md).
- Bald: PGO build of `baa22b26` (sha256 `96fc704b...`). That commit's profile
  had been trained before a rebase and its source key matched no commit, so
  this build used `--allow-stale-profile`. The profile was retrained in
  `0efc6e6d`.
- Mold 2.42.1: the `b7d67b02` binary of the earlier runs (sha256 `24f550de...`).
- Mold 3.0.0: built with `scripts/build-mold-pgo.sh` and Rust 1.99.0 (sha256
  `665001df...`).

Over the 72 cases with a result, Bald won 63 against Mold 3.0.0, lost none,
and 9 were inconclusive. Geometric-mean Mold/Bald is 1.341 against Mold 3.0.0
and 1.358 against Mold 2.42.1 in the same rounds, so Mold 3.0.0 is about 1%
faster overall.

Large per-case swings between the two Mold builds did not reproduce when
rerun alone:

- Clang debug: 3.0.0 was 9-21% faster in the run. Eight alternating rounds on
  a quiet host gave 2.10 s for both builds (minimums 2.104 and 2.122 s). The
  difference came from host state; Clang debug is the run's first workload and
  swap was full.
- Chrome release x86-64 with a reused output: 3.0.0 was 21% slower in the
  run, but 2-3% faster in eight alternating rounds.
- Chrome release arm64 is a real gain, 5-7% in both settings (1.53 against
  1.62 s fresh). It comes from Mold's arm64 changes: dummy symbols shared by
  ADRP+ADD pairs, and parallel thunk layout.
- TensorFlow debug with a reused output is unreliable for all three linkers
  (9-25 s against about 4 s fresh): the outputs were written back while swap
  was full and the disk was 91% used.

Firefox debug and TensorFlow debug were rerun after the first attempt
discarded them for compiler interference (a leftover `cargo` polling loop
from another session). Their cells come from the rerun.

Chrome debug arm64, which Mold 2.42.1 refuses to link, links with Mold 3.0.0
([report](chrome-debug-arm64.json)). Run separately with Bald's PGO build of
`cfc36e40` (sha256 `d2d24fd3...`) against Mold 3.0.0 rebuilt in the reference
checkout (sha256 `3a55645e...`), Bald won all four cases: 1.17 and 1.15
without fork (fresh, reused), 1.38 and 1.42 with fork.

Blender, which had no result on this host (no `libjack.so.0`), ran on
2026-10-06 ([report](blender.json)) with the library from Ubuntu's
`libjack-jackd2-0` 1.9.21 package supplied through the runner's new
`--runtime-library-dir`, and Bald's PGO build of `3eb24e54`. Bald won all
eight cases: debug 1.17-1.27, release 1.36-1.62. Every case of the 84-case
matrix now has a result on this host.

[All cases](cells.md). The [report](qualification.json) keeps every sample,
round order and host control. Its resolved-input listing is reduced to
per-arm file counts.
