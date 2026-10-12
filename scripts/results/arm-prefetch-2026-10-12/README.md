# LibreOffice ARM prefetch: qualified

The Linux ARM prefetch implementation is qualified for production. In the
independent run, LibreOffice release fresh/fork uses **2.7% less caller link
time than the fresh-route incumbent**, control/Bald **1.027715
[1.015646, 1.039928]**. Its same-session **Mold/Bald is 1.225396
[1.182160, 1.270215]**, or **18.4% less time**. Both clear the 1% practical
margin after Holm adjustment across all 32 comparisons. The fresh/no-fork
incumbent comparison is also established, at 3.6% less time.

The fixed qualification covers four output/fork modes of Clang release,
LibreOffice release, TensorFlow release and native ARM Firefox debug, with
24 rounds per case and no interim stopping. It has **nine incumbent wins,
zero established incumbent losses and seven not-established comparisons**;
all **16 cases beat Mold**. It retains **1,152 timed samples**, **48 structural
validation records** and **12 passed poisoned-reuse records**. All three
8-pair identical-binary controls are inconclusive, with no false win or loss;
they do not establish parity inside the 1% margin. ELF identity/export,
output-stability and reuse checks pass. Applications were not executed.
See [all cases](cells.md), [summary](summary.json) and
[complete raw data](qualified.json.gz).

These are warm-input, cache-disabled, ext4 measurements on Neoverse N1.
This focused run does not replace the previous 84-case geomean. In particular,
the difference between the old and new Mold ratios is not the incremental
gain: the same-session incumbent comparison establishes that gain.

The helper previously emitted hints on x86 and was a no-op on ARM. The change
emits `PRFM PLDL1KEEP` for Linux AArch64 at the existing hint sites. It preserves
all caller lookahead gates and distances, and leaves the x86 intrinsic and
Apple ARM no-op paths intact. `prefetch.patch` records the measured prototype;
`production.patch` records the same runtime change plus a cfg(test)
live/empty/unsized-reference smoke test
following all runtime functions. Their runtime source prefixes match exactly.
The native forced rebuild has identical loaded code/data, addresses and sizes
to the measured candidate; only its GNU build-ID note changes. Source hashes
and binary identities are recorded in `source.json` and `final-loaded.json`.
The native source hash matches the committed source file.

Independent forced EPYC and Ryzen builds likewise retain identical loaded
code/data and section layout, with only build-ID notes changed. Proofs are in
`epyc-loaded.json` and `ryzen-loaded.json`. Affected tests (five) and Clippy pass
on N1 and M4; local native-runtime Clippy and workspace size/wildcard guards
also pass. No compiler overlapped qualification. No GitHub CI ran.

## Discovery and excluded samples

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

A similar hint trial against the previous 32-worker route was inconclusive
in `../arm-followup-2026-10-11/README.md`. This trial revisited it against the
new 16-worker fresh route; reused modes serve as regression controls.
Native four-test and Clippy checks pass. The first two partial screens are
excluded: perf's failing inline formatter left an addr2line child consuming
a core, including a replacement child created during shutdown. The formatter
and its remaining child were stopped before the final fixed screen restarted.
All excluded logs are retained; their timings are excluded from the result.

The clean 24-pair screen completed all four modes with matching initial
whole-output hashes and 192 timed samples. Candidate/incumbent ratios:

| Case | Ratio [individual 95% interval] |
|---|---:|
| Fresh, no fork | 0.969434 [0.954276, 0.984833] |
| Fresh, fork | 0.971198 [0.947628, 0.995354] |
| Reuse, no fork | 0.993498 [0.965420, 1.022392] |
| Reuse, fork | 0.963905 [0.953143, 0.974788] |

These are discovery results, not a final production claim. A separate fixed
24-round qualification completed across all four modes of LibreOffice
release, TensorFlow release, native ARM Firefox debug, and Clang release,
against incumbent Bald and Mold. It uses a 1% practical margin, Holm
adjustment across 32 comparisons, structural/stability/poisoned-reuse checks
and identical-binary controls. Screen samples were not pooled into it.

Final integration rebased onto concurrent main `c75e8c1da`, retaining the
plugin, PE DLL and Mach-O loader/cache fixes. The helper source hash is
unchanged. All five affected tests, runtime/helper Clippy and both workspace
guards passed again after integration. Qualification uses the isolated
archived control described above, rather than all concurrent main changes.
