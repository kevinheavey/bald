# ARM arena follow-up: startup seeding

Adopted design: [grouped startup seeding](grouped-seed/README.md), which keeps the common allocator and dependency graph unchanged. Eligible one-shot Linux ARM ELF links receive 8-MiB first blocks in owned eight-worker groups, on 4-KiB base pages and aligned reservations. Existing huge-page advice budgets remain authoritative; ordinary growth keeps its old policy.

The independent LibreOffice fresh/fork confirmation uses 3.96% less time. Reuse modes in qualification use about 7–9% less time. The fixed 512-pair Clang reuse/fork safety check has no established zero-margin slowdown and excludes >0.5% slowdown at one-sided 99% confidence. Its point estimate is 0.12% more time, with parity inside the interval; this is a bounded practical result rather than proof of exact equality. Joint reporting over 50 comparisons has 30 wins, zero established losses and 20 not established; all 24 cases beat Mold. Native/local tests and Clippy pass. X86 loaded code and layout match, with only diagnostic source-line metadata and build IDs changed. No GitHub CI ran. Focused results do not replace the 84-case geomean.

The earlier threshold and startup prototypes below remain retained, including rejected outcomes. The outlined design passed on the archived baseline but failed the tighter safety bound on the newer snapshot; [current-main validation](current-main-seed/README.md) records that outcome. The grouped implementation has no added dependency edges or new storage mapping primitive.

---

# LibreOffice ARM arena experiment: rejected

Neither arena variant is adopted. The revised variant establishes a
**3.6% fresh/fork reduction** on LibreOffice in an independent 64-pair
confirmation, and its 24-case matrix establishes **11.7% reuse/no-fork** and
**10.1% reuse/fork** reductions. However, its final 256-pair Clang reuse/fork
check measures **0.96% more time**, candidate/control **1.009634
[1.006595, 1.012682]**. The one-sided 99% lower bound on control/candidate is
**0.986915**, below the predeclared 0.99 safety limit. The candidate is
**rejected**, and the four experimental source files were restored to main.
The previously shipped fresh-worker and prefetch improvements remain intact.

The revised joint analysis includes all 51 declared performance comparisons:
24 Mold wins, three incumbent wins in the matrix, the primary confirmation
win, zero adjusted losses and 23 not-established comparisons. Zero adjusted
losses does not establish non-inferiority; the stricter Clang safety condition
failed. Both the earlier 64-pair bound failure and the final 256-pair failure
are retained. There is no further sampling extension for this candidate.
See [revised results](fastguard/summary.json), [all matrix cases](fastguard/cells.md),
and the [first rejected version](gate512/README.md).

The revised run retains 1,728 matrix samples, 128 primary-confirmation samples,
128 initial-safety samples and 512 final-safety samples. It has 72 structural
validation records and 18 passed poisoned-reuse records. Three matrix A/A
controls and two extra 24-pair Clang reuse A/A controls have no false win/loss
verdict; their inconclusive results do not prove parity inside 1%.
Applications were not executed. The focused runs do not replace the 84-case
geomean. All data are warm-input, cache-disabled, ext4 results on N1.

Forced native rebuilding is byte-identical to the revised measured candidate,
SHA-256 `bf040e8f286520935fa206bde044faed965a3894c13e578c30481ab33272f3d4`.
Before restoration, all four edited source hashes matched the measured source.
Independent EPYC and Ryzen builds have identical
loaded code/data and layout, with only build-ID notes changed. Apple ARM's
path stays unchanged. Native and local affected tests and Clippy pass; size
and wildcard guards pass. No GitHub CI was invoked.

Instrumented diagnostic medians support the page-fault mechanism: expansion
faults decline from 69,004 to 50,216 and resolution faults from 37,921 to 9,451.
Those instrumented durations are not performance samples. The Clang route
diagnostic shows the page policy disabled there, so its residual cost is not
explained by changed page backing; inactive checks or code layout remain
possible explanations rather than established attribution.

## Experiment ledger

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
enter the revised qualification. The untimed symbol inspection places the flag and allocator TOP counter
112 bytes apart; this inspection is not used as performance attribution.

Both additional 24-pair Clang reuse controls are inconclusive, with no false
win/loss verdict. They use byte-identical current-control copies and equal
length binary/output labels. Neither establishes parity inside the 1% margin.
Revised forced EPYC and Ryzen builds retain identical loaded code/data and
section layout, with only build-ID notes changed (`v2-*-loaded.json`). All four
pending production files still match the native measured source hashes.

The revised 24-case matrix completes with zero family-adjusted losses, but
Clang reuse/fork still has an uncertain 1.5% slowdown point estimate. Before
shipping, an additional independent 64-pair check of that case is declared,
using equal-length binary and output labels. It runs after the source rebuild
and instrumented diagnostics, with no overlap. The extra comparison joins
the previous 49 tests (joint Holm family size 50); samples are not pooled.
The candidate remains withheld while this concern is unresolved.

For the added Clang safety check, adoption additionally requires the one-sided
95% lower bound on control/candidate to exceed 0.99 (exclude a slowdown over
1% in that case), besides zero joint-family losses and an established primary
LibreOffice gain. This criterion is fixed before reading those new samples.

The equal-label 64-pair check has control/candidate 0.994731
[0.988861, 1.000635]. Its one-sided 95% lower bound is 0.989825, just below
the predeclared 0.99 limit, so this safety criterion is **not passed**.
This result is retained and not rounded into acceptance. A final independent
256-pair equal-label check is now declared, with a stricter one-sided 99%
lower-bound requirement above 0.99. Only this new check may resolve the
remaining safety concern; its samples are not pooled with the 64-pair data.
All regular performance comparisons will receive joint Holm adjustment
across 51 tests. No further sampling extension is planned for this candidate.
