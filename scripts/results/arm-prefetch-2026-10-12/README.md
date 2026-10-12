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
