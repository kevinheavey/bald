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

## Batched fresh output population: testing

`populate.patch` uses Linux `MADV_POPULATE_WRITE` for fresh AArch64 output
chunks, with the existing page-touch loop as a fallback if advice fails.
Existing output contents are preserved. x86 fresh output keeps its original
route. The independent LibreOffice fresh/reuse, fork/no-fork screen and
TensorFlow fresh/no-fork screen are running; this patch is not in production.
