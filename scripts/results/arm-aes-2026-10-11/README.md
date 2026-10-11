# ARM AES build-ID acceleration qualification

The isolated change adds runtime-detected hardware AES on little-endian
AArch64. Chunks shorter than 128 bytes retain the scalar path. It preserves
build-ID bytes and the existing x86 and unsupported-CPU paths; it changes no
thread counts, shard thresholds, or output policy.

The initial paired debug screen completed all 12 Godot, Clang and native ARM
Chromium cases (fresh/reuse, fork/no-fork). All checked output hashes match
byte-for-byte. Fresh Godot is about 27% faster, fresh Clang 22–24% faster,
and fresh Chromium about 5% faster against the control. These are comparisons
against Bald's control, not established wins against Mold. The raw report
retains all 12 balanced AB/BA pairs per case and individual Student-t 95%
intervals. This initial screen predates the small-input scalar guard.

The final guarded candidate's release screen and complete Mold README
qualification are in progress. No full-suite performance claim is made yet.

## Cross-machine safeguards

- Neoverse N1: five unit tests and the ARM hardware/scalar compatibility
  integration test pass; Clippy passes with warnings denied.
- Apple M4: hardware AES is present; the compatibility test passes. The
  diagnostic probe records scalar and hardware timings from 0 bytes to 1 MiB,
  including the small-input guard. This is a digest microbenchmark, not a
  whole-link performance claim.
- EPYC 9454P and Ryzen 7950X3D: independent builds of the initial change have
  identical `.text`, `.rodata` and `.eh_frame` sections to the control. The
  final guarded EPYC build retains the same section hashes. The only changed
  `.data.rel.ro` words are four panic source-line values increased by eight;
  five bytes change. See the section-comparison JSON files and read-only
  comparison helper.
- Five x86 build-ID integration tests pass on EPYC, including large streamed
  images, merged strings, script data and emitted relocations.
- Source-size, wildcard-import and formatting guards pass. The changed crate
  has 973 lines under `src`. GitHub workflows remain manual and were not run.

## Reproduce the isolated source

The benchmark control is `6f3fcaf4527de48e2c68d645709ba5ca81741297`.
Apply `candidate.patch` to that commit to reproduce the final candidate.
`source-files.json` records SHA-256 hashes checked against the ARM build's
three changed files. Main received the acceleration in `059f93227` and the
small-input guard in `08f4f8e67`, rebased over concurrent unrelated work;
those integrated commits are not the benchmark source snapshot.

Both control and candidate use `scripts/build-release.sh -p bald`, with no
PGO. The ARM control SHA-256 is
`a616641958bc77d6c39fd6c03d2d7cd91204d5d2339151322ae585b8f80cd7e9`.
The initial ARM candidate is
`8906ea40c6192511dc05d590a5195a30ba8a29ea8d99c92b7b46481e22f0f54a`;
the final candidate is
`0c41c5ce121fde5c936350c01f33853575ab284550533839bf624f80e0b10678`.
The uploaded baseline source archive SHA-256 is
`0ba6039472fa6b1cef94ca22f4eebc3de0e489ef358d7e4c8a6ca40f6fc771b7`.

`screen.py` is the paired-screen driver; `compare-sections.py` reads ELF files
without rewriting them. Native build/test logs and raw measurements are
included. Application execution is not claimed by the paired screen.
