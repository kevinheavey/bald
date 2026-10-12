# Linux ARM merge gains and remaining-case experiments

The qualified Linux ARM change enables the existing giant merge route only
when second hashes are already available and the scan uses 32 shards. It
reduces geomean link time **5.2% against incumbent Bald** in the same session.
Against Mold the complete 84-case suite has **83 wins, zero losses and one
not established**, with **Mold/Bald 1.410234**, or **29.1% less link time**.
The remaining case is LibreOffice release, fresh output, fork enabled:
Mold/Bald **1.050654 [0.994852, 1.109586]**. It does not clear the 1% margin.
The TensorFlow debug fresh/no-fork case is now a win against Mold:
**1.215133 [1.188039, 1.242845]**.

The paired incumbent comparison establishes 19 improvements and no losses
after adjustment; 65 cases do not establish a difference. Large gains include
Clang debug (25.7–37.0% less time across its four modes), Godot debug
(8.1–19.9%), and TensorFlow debug (8.3–15.4%). These ranges describe the
paired ratio estimates, not confidence bounds. See [all cases](cells.md),
[summary](summary.json), and [raw report](suite-final.json.gz).

Control: `ec4855125`, plain release build on the existing Scaleway
32-vCPU Neoverse N1 host, Ubuntu 24.04 / Linux 6.8, ext4, warm inputs,
`BALD_CACHE=0`. Each isolated candidate is this control plus its recorded
patch. No GitHub CI runs. Applications are not executed; the screen checks
whole-output SHA-256 equality before timing.

## Short merge-fragment equality: rejected

The AArch64-only NEON comparison handles 16–64-byte merge fragments with
exact, bounded vector loads. x86 retains slice equality. Exhaustive tests
cover lengths 0–128, sixteen input offsets, and a difference at every byte;
the tests pass on N1 and Apple M4, and local Clippy passes.

Sixteen balanced pairs for TensorFlow debug, fresh output, no fork give
candidate/control **1.003793 [0.964624, 1.044553]** (individual 95% Student-t
interval). There is no established benefit. All 32 samples remain in
`short-screen.json`; initial whole-output hashes match. The larger planned
screen was stopped after this first completed cell, and the production
source was restored. The report intentionally remains `complete: false`;
uncompleted cases are not evidence. `short-equal.patch` retains the rejected
experiment, and `short-test.log` records the native correctness tests.

That initial screen used the runner's default 120-second settling cap.
Subsequent screens use `screen.py` with a 1.5-second settling cap and record
observed busy cores, matching the previous full ARM qualification. They also
log each sample outside its timing window. Ratios from different experiments
are not pooled.

## Batched fresh output population: rejected

`populate.patch` uses Linux `MADV_POPULATE_WRITE` for fresh AArch64 output
chunks, with the existing page-touch loop as a fallback if advice fails.
Existing output contents are preserved. x86 fresh output keeps its original
route. Sixteen balanced LibreOffice fresh/no-fork pairs give candidate/control
**1.116933 [1.099669, 1.134468]**. The experiment was stopped after this clear
regression, before the planned remaining cases, and its source was restored.
`populate-lo.json` retains all 32 completed samples and matching initial
whole-output hashes; `complete: false` is intentional. This patch is not in
production.

## Diagnostic phase timings and call stacks

The control's isolated LibreOffice stats show expansion 86.8 ms, resolution
49.8 ms, layout 59.4 ms and write 39.5 ms. TensorFlow's instrumented diagnostic
shows resolution 1.284 s, layout 0.710 s and write 2.264 s. These one-run
instrumented timings are diagnostic, not paired benchmark conclusions.
`lo-stats.log`, `tf-stats.log`, and the corresponding trace JSONs retain the
phase data. TensorFlow was recorded with 99-Hz DWARF call stacks; the
`tf-memcmp-callers.txt` report attributes most byte-comparison samples to
`dedup_fragment_slice`, rather than only identifying libc's leaf function.

## Portable giant merge route: qualified

`long-table.patch` admits little-endian AArch64 to the existing giant-link
deduplication policy previously enabled only on x86. It changes no thresholds,
thread widths, allocation policies or x86 behavior. The existing two-hash
table, deferred expansion and compact offset maps are used together, as on
x86. Native N1 and M4 unit tests pass; local Clippy passes. Sixteen balanced
TensorFlow debug fresh/no-fork pairs give candidate/control
**0.896610 [0.870797, 0.923188]**, or 10.3% less link latency. All 32 samples
and matching initial whole-output hashes remain in `long-tf.json`. This is
an incumbent comparison, not a new Mold verdict or whole-suite geomean.

The guarded `long-table-v2.patch` admits ARM only when the scan already
recorded second hashes, avoiding the route that rereads every fragment to
compute them. Independent EPYC builds of both variants have identical
`.text`, `.rodata`, and `.eh_frame` sections against the control. The only
changed `.data.rel.ro` words are thirty panic source-line values, shifted by
six in v1 and ten in v2. The section-comparison JSONs retain their hashes.

The final `long-table-v3.patch` additionally admits ARM only with 32 merge
shards, compiling the giant machinery out of the smaller-shard specialization.
Its exact source passes native N1 tests and Clippy. EPYC and Ryzen independent
builds have identical `.text`, `.rodata` and `.eh_frame` sections to their
controls; the same thirty panic source-line values change by ten.

The guarded 84-case suite completed against **both incumbent Bald and
Mold**, with ELF/export validation, output stability and poisoned-reuse
checks, and the identical-binary controls. It uses `run-fixed.py`: twelve
rounds in every case, no early stopping, ordinary 95% individual intervals,
and the existing Holm adjustment across all 168 rival comparisons. Fixed
samples keep the final inference independent of intermediate timing results.
This tests regressions that a Mold-only win count could miss. Its combined
168-comparison family has 102 wins and zero losses (83 Mold wins plus 19
incumbent wins). Separate 84-comparison families produce the same counts.
All 3,024 timed samples, 252 ELF/export validation records and 63 passed
poisoned-reuse records are retained; 24 poison records reuse an earlier
check for identical binary/input identities. All three eight-pair A/A controls
are inconclusive, with no false win or loss. They do not establish parity
inside the 1% margin. Applications were not executed.

The input manifest and Mold binary hashes match the prior AES qualification.
The earlier 1.325 Mold/Bald geomean comes from a different session and adaptive
sampling. The causal patch estimate is the same-session control/Bald
**1.055088**, rather than the change between session headlines. Inputs are
warm and outputs are ext4; the corpus has 18 cross-linked x86 workloads and
three native ARM workloads. These data do not establish gains on other ARM
CPUs or uncached-input workloads.

The shipping `long-table-v4.patch` additionally limits the new route to Linux.
A fresh native build retains identical `.text`, `.rodata`, `.eh_frame` and
`.data.rel.ro` sections to the v3 binary measured by the suite, SHA-256
`58ff71e3e0db1dc5a553c9f517b4d23daae31ba68ce15a7a603f5d092e024f3c`.
The complete ELF binary hash changes; executable-code identity, rather than
whole-file identity, is the qualification bridge. The source line count is
unchanged from v3. Apple ARM retains its original
route; M4 tests and Clippy pass. EPYC and Ryzen v3 builds already establish
unchanged x86 code. Final v4 checks compare every loaded ELF section, including its virtual
address and size, against v3 on all three Linux hosts. Only the GNU build-ID
note differs; all other loaded sections match. The complete files also
contain differing non-loaded metadata. `arm-loaded-v4.json`,
`epyc-loaded-v4.json` and `ryzen-loaded-v4.json` retain these comparisons.

`source.json` pins the source archive and candidate source hashes. Reproduce
the isolated shipping-patch candidate from the control archive plus
`long-table-v4.patch`; the
benchmarked binary comes from the same archive plus `long-table-v3.patch`.
`artifacts.json` records the durable full input-manifest sidecar's location,
size and verified SHA-256, stored outside Git. No GitHub CI was run.

`preliminary-suite.json.gz` retains the eleven completed cells of the earlier
adaptive v2 screen, and `preliminary-fixed-v2.json.gz` retains its one completed
fixed-sample cell before the small-shard guard was added. Both are intentionally
incomplete and their samples are not pooled with final qualification.

## Small ARM cleanup width: rejected

`cleanup.patch` lets links whose total discard span is below 2 GiB use four
cleanup workers on ARM even when input mappings join that pass. It is tested
independently against the guarded giant-route binary, which does not select
its giant path for LibreOffice release. All four 16-pair cases completed and
their initial output hashes match. Candidate/control ratios and individual
95% intervals are:

| Case | Ratio [95% interval] |
|---|---:|
| Fresh, no fork | 1.016395 [0.999493, 1.033583] |
| Fresh, fork | 0.985444 [0.939128, 1.034045] |
| Reuse, no fork | 1.034473 [1.019101, 1.050078] |
| Reuse, fork | 0.982988 [0.954542, 1.012280] |

There is no established fresh-output benefit, and reuse/no-fork is slower.
The patch is rejected and the source was restored before full qualification.
The complete report and all 128 timed samples remain in `cleanup-lo.json`.
Read-only filesystem metadata inspection occurred during the latter reuse
part of this diagnostic screen; observed busy cores are retained per sample.

## ARM lookahead hints: rejected

The existing `prefetch_read` helper emits x86 hints but is a no-op on ARM.
`prefetch.patch` adds Linux/little-endian AArch64 read hints to the existing
lookahead walks, using the same `prfm pldl1keep` pattern as
[Linux's arm64 prefetch helper](https://kernel.googlesource.com/pub/scm/linux/kernel/git/krzk/linux/+/d5c243989fb0cb03c74d7340daca3b819f706ee7/arch/arm64/include/asm/processor.h).
It also tests live empty, unsized and ordinary references. No x86 or Darwin
hint path changes. Native tests and Clippy pass. The patch is rejected and
the private checkout was restored; it is not in production.

`prefetch-after-suite.sh` waited for successful full qualification and its
final consistency checks before modifying that private checkout, compiling,
or benchmarking. It tested LibreOffice's four modes against the immutable
giant-route v3 binary. Neither source nor candidate binaries used by the
full qualification were changed during its run.

All four 16-pair LibreOffice release cases completed against immutable v3,
with matching initial whole-output hashes and all 128 timed samples retained
in `prefetch-lo.json`. Candidate/incumbent ratios and individual 95% intervals:

| Case | Ratio [95% interval] |
|---|---:|
| Fresh, no fork | 0.988435 [0.972351, 1.004784] |
| Fresh, fork | 0.999975 [0.986227, 1.013915] |
| Reuse, no fork | 1.020037 [0.945831, 1.100065] |
| Reuse, fork | 0.984058 [0.954718, 1.014299] |

No case establishes a benefit; no additional prefetch paths were shipped.

## Integration on current main

The production patch was rebased onto concurrent main commit `e5852887f` and
pushed as `13238ef9d`. Its deduplication source matches the pinned v4 source.
The five affected-crate tests, affected-crate Clippy, and workspace size and
wildcard guards pass after integration (615 first-party crates). This full
suite isolates the patch against `ec4855125`; it does not benchmark the other
changes merged concurrently onto main. `integration.json` records the checked
revision and commands. The benchmark binary hashes above identify the
isolated candidates rather than a build of the integrated main revision.
