# Remaining ARM case experiments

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

## Portable giant merge route: testing

`long-table.patch` admits little-endian AArch64 to the existing giant-link
deduplication policy previously enabled only on x86. It changes no thresholds,
thread widths, allocation policies or x86 behavior. The existing two-hash
table, deferred expansion and compact offset maps are used together, as on
x86. Native N1 and M4 unit tests pass; local Clippy passes. The independent
TensorFlow screen is running; production qualification is still pending.
