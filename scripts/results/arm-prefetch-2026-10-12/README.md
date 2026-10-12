# LibreOffice ARM residual-cost investigation

Incumbent: qualified fresh-only candidate from the preceding ARM LibreOffice
follow-up, SHA-256 `9b651e08c211e6817a8a45b555f938667d52143c05a50643437c7a124e2f3ae3`.
Source: archived `38260764a` plus `../arm-lo-2026-10-12/fresh-policy.patch`.
The N1 machine, ext4 inputs/output, warm input pages, disabled cache and
caller-visible timing contract are retained. No GitHub CI is run.

The 16-worker incumbent profile has 19,960 cycle samples, zero lost samples,
and one out-of-order event. It includes descendants/cleanup beyond the fork
return boundary, so it is diagnostic rather than caller-time attribution.
The separate instrumented trace suggests expansion, resolution and layout
remain substantial. Trace durations are not used as benchmark measurements.
Inline DWARF symbol formatting failed in perf's addr2line helper; the retained
flat report disables inline lookup and call-graph printing.

`prefetch.patch` prototypes a Linux AArch64 `PRFM PLDL1KEEP` implementation
for the existing `prefetch_read` helper. The helper is currently a no-op on ARM;
x86 retains its existing intrinsic and Apple ARM remains a no-op. This is an
isolated experiment, not an adopted production change. A fixed 24-pair screen
will test fresh/reused outputs with fork on/off against the incumbent, with
initial whole-output equality checks. No result is claimed before completion.

A similar hint trial against the previous 32-worker route was inconclusive
in `../arm-followup-2026-10-11/README.md`. This trial revisits it against the
new 16-worker fresh route; reused modes serve as regression controls.
Native four-test and Clippy checks pass. The first two partial screens are
excluded: perf's failing inline formatter left an addr2line child consuming
a core, including a replacement child created during shutdown. The formatter
and its remaining child were stopped before the final fixed screen restarted.
All excluded logs are retained, and their timings will not enter the result.

The clean 24-pair screen completed all four modes with matching initial
whole-output hashes and 192 timed samples. Candidate/incumbent ratios:

| Case | Ratio [individual 95% interval] |
|---|---:|
| Fresh, no fork | 0.969434 [0.954276, 0.984833] |
| Fresh, fork | 0.971198 [0.947628, 0.995354] |
| Reuse, no fork | 0.993498 [0.965420, 1.022392] |
| Reuse, fork | 0.963905 [0.953143, 0.974788] |

These are discovery results, not a final production claim. A separate fixed
24-round qualification is running across all four modes of LibreOffice
release, TensorFlow release, native ARM Firefox debug, and Clang release,
against incumbent Bald and Mold. It uses a 1% practical margin, Holm
adjustment across 32 comparisons, structural/stability/poisoned-reuse checks
and identical-binary controls. Screen samples are not pooled into it.
