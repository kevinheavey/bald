# LibreOffice ARM arena investigation

Incumbent is the prefetch-qualified forced binary, SHA-256
`8af35747053130348b89b805bc217465abf23d75e06206a22c76ab75d9d0ef9a`.
Its runtime code/data matches the measured prefetch candidate (see the previous
follow-up). The private source is archived `38260764a` plus the fresh-only
worker route and qualified Linux ARM prefetch implementation. Main integration
base is `176d696d9`. No GitHub CI is run.

The incumbent profile retains 18,623 cycle samples, zero lost samples and no
reported out-of-order events. The flat report disables inline lookup and
call-graph rendering to avoid the previous addr2line formatter problem.
It includes descendants and cleanup outside the caller-visible fork boundary;
its kernel percentages are diagnostic, not caller-time attribution. The
instrumented trace records substantial phase fault counts (85,597 in expansion,
37,261 in resolution), but its phase durations are not performance samples.

The arena currently leaves wide-pool 2/4/8 MiB blocks on small pages, requesting
huge pages from 16 MiB. That threshold was chosen to avoid eagerly zeroing
partly used blocks on short links. `arena4.patch` tests a Linux AArch64-only
4 MiB threshold; the initial 2 MiB block retains the old policy. The existing
huge-page memory budget remains authoritative, and neither x86 nor Apple
routing changes. The host has THP enabled in madvise mode.

This is an isolated discovery experiment, not an adopted production change.
Native arena/storage tests and Clippy precede a fixed 24-pair screen of all
four LibreOffice output/fork modes, with matching initial output hashes required.
All samples will be retained; no result is claimed before completion.

The four-mode discovery screen completed all 192 timed samples with equal
initial whole-output hashes. Candidate/incumbent ratios and individual 95%
intervals are:

| Case | Ratio [95% interval] |
|---|---:|
| Fresh, no fork | 0.966325 [0.959007, 0.973699] |
| Fresh, fork | 0.966615 [0.948363, 0.985218] |
| Reuse, no fork | 0.886164 [0.845760, 0.928499] |
| Reuse, fork | 0.883508 [0.864621, 0.902808] |

`gated.patch` narrows this to one-shot Linux ARM ELF links with a complete
1–2 GiB census and 512–16,383 command inputs, actual 16/32-worker pools, and
remaining arena huge-page budget. Every other route retains the old threshold.
It adds no fields to hot storage records. The initial 2 MiB blocks remain on
the established policy. Local affected tests (21), Clippy and both workspace
guards pass. The arena crate is within the 1,000-line limit.

Independent qualification builds a current-main control from `6ddb12cc6`,
then applies the gated patch. It uses 24 fixed rounds across all four modes
of LibreOffice release, TensorFlow release, native ARM Firefox debug, Clang
release, Blender release and Godot release (24 cases, 48 comparisons).
The previous-source discovery samples are not pooled into qualification.

Before inspecting qualification results, a separate 64-pair fresh/fork
LibreOffice confirmation is planned against this same current-main control.
It will run regardless of the 24-case target verdict. Its one incumbent
comparison will be combined with all 48 qualification comparisons using Holm
at alpha 0.05 (49 comparisons), preserving all samples from both runs.
No compiler or profiler may overlap either timed run. No interim stopping.

The census is the existing full command-input size estimate: `-l` inputs and
failed direct-file stats retain the estimator's nominal library size. It is
not the resolved unique input footprint; the identity sidecar records that
separately. The gated route reuses this existing routing metric.

The 512-input gate is **rejected**: the completed joint analysis establishes
Clang release reuse/no-fork and reuse/fork regressions (about 2.9% and 3.6%
more time). LibreOffice gains hold, but they do not justify those losses.
The full reports, source, confirmation and comparison proofs are retained in
[gate512](gate512/README.md). The analysis explicitly reports both losses.

The route diagnostic records Clang at 252 command inputs and an estimated
660,273,912 bytes, so its medium-page policy was already disabled. LibreOffice
remains eligible at 5,977 inputs and 1,636,363,386 bytes. Narrower size/count
cutoffs cannot fix the inactive-path Clang regression.

`fastguard.patch` checks the policy/budget flag before the second worker-count
lookup, avoiding that lookup when the policy is disabled. Before viewing its
new qualification results, the same six-workload 24-round matrix and a separate
64-pair LibreOffice fresh/fork confirmation are predeclared again, with joint
Holm adjustment across 49 comparisons. Only these new runs form this version's
qualification; discovery and rejected-version samples are retained separately.
Additionally, byte-identical current-control copies with equal-length names
will test Clang's reused-output modes with 24 fixed pairs each; these are
control diagnostics and do not count as performance gains.

The fast-guard eight-case screen completed 384 timed samples with equal
initial output hashes. Clang candidate/control ratios range from 1.002 to
1.009, with all individual intervals crossing 1.0 and no established
regressions. LibreOffice fresh/no-fork is 0.942482 [0.921653, 0.963783];
reuse/fork is 0.879855 [0.849837, 0.910935]. These discovery samples do not
enter the revised qualification. The static flag also does not share a
cache line with the allocator TOP counter (the untimed symbol inspection
places them 112 bytes apart on this 64-byte-line N1).
