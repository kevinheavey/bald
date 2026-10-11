# ARM AES build-ID acceleration qualification

The full 84-case Mold README suite is **81 wins, 0 losses, 3 not
established**, after the same Holm adjustment as the earlier run. All three
previous losses and 23 of 26 previous inconclusive cases are now wins; all
55 previous wins remain wins. Mold/Bald geometric mean is **1.325**, up from
1.203. This is one follow-up ARM session, not a claim about every machine.

The remaining inconclusive cases are fresh LibreOffice release with and
without fork, and fresh TensorFlow debug without fork. All 21 workloads
completed, with 168 ELF/export validation records and 42 passed poisoned-reuse
checks. All three identical-binary controls were inconclusive, with no false
win or loss. Applications were not executed: 18 workloads emit cross-target
x86 outputs, and three emit ARM browser outputs requiring their runtime.

[Per-case results](cells.md), [summary and transitions](summary.json),
[raw suite](mold-suite.json.gz) and [console log](mold-suite.log.gz) retain
all results. Runtime and provenance limitations match the
[previous suite](../mold-readme-2026-10-11-scaleway-arm/README.md).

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

The final guarded candidate's 12-case release screen is complete, with a
candidate/control geometric mean of 0.921. The Godot release reuse/no-fork
interval is wide; its 245.826 ms candidate sample is retained, and a separate
48-pair confirmation completed with candidate/control 0.918
(95% interval 0.881–0.957), supporting an improvement rather than a
persistent regression. Both reports retain every sample; see the
[48-pair confirmation](godot-release-confirm.json.gz). The complete Mold
README qualification finished with the results above. The same pinned inputs and unchanged Mold
binary were independently checked against the previous report.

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

## Full suite reproduction

```sh
cd /home/user/bald-arm-opt
uv run --managed-python --python 3.13 --script scripts/bench-large-cpp.py \
  --inputs /home/user/reference/large-cpp/bench \
  --bald /home/user/bald-arm-opt-evidence/bald-aes-v2 \
  --rival mold=/home/user/reference/mold/target/release/mold \
  --reference /root/.rustup/toolchains/1.99.0-aarch64-unknown-linux-gnu/lib/rustlib/aarch64-unknown-linux-gnu/bin/gcc-ld/ld.lld \
  --output-root /home/user/bald-arm-opt-evidence/suite-out \
  --json /home/user/bald-arm-opt-evidence/mold-suite.json --settle 1.5
```

The host, corpus and measurement settings match the previous full suite:
32 Neoverse-N1 vCPUs, Ubuntu 24.04/kernel 6.8, 4 KiB pages, ext4 output,
warm inputs, cache disabled, balanced arm order, drained descendants,
and settling capped at 1.5 seconds. No workloads were excluded. Input file
identities and all binary hashes were rechecked at the end. The source is
`6f3fcaf4` plus the isolated patch above, rather than the earlier suite's
`5da147e9`; concurrent intervening fixes are not solely attributed to AES.
The separate Bald/control screens isolate the AES improvement.

## Diagnostic profiles and remaining gaps

The original Godot debug profile (`5da147e9`) spent 9.03% of sampled cycles
in software AES rounds and another 1.68% in the scalar chunk routine. In the
final candidate's fresh/no-fork profile, the hardware digest helper is 0.83%.
These are flat cycle profiles; paired timing results above establish the
latency improvement.

The remaining fresh LibreOffice release cases are close to Mold (paired
Mold/Bald 0.998 and 1.004). Their profile shows kernel page clearing, TLB
handling and synchronization, plus resolution and Rayon work stealing.
Fresh TensorFlow debug without fork favors Bald by about 4.8%, with its
interval just short of establishing the practical 1% margin. Its profile
includes `memcmp`, merge deduplication/scanning and kernel page handling.
The Bald and Mold profiles and one-run counter diagnostics are retained;
they are not substitute latency qualifications. No global worker/shard,
allocator, or output policy was changed to force these cases into wins.

The resolved-input identity sidecar is saved outside Git, with its transferred
SHA-256 independently verified. See [external artifact metadata](external-artifacts.json).
Restore `mold-suite.json.inputs.gz` beside the decompressed `mold-suite.json`
for the complete traced-input provenance. The raw reports, source patch,
build logs, tests, section comparisons and profiles are retained here.
