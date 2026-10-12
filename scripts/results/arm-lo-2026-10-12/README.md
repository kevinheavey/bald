# Remaining LibreOffice ARM case

Control: current main `38260764a`, plain release on the existing 32-vCPU
Neoverse N1 VM, Ubuntu 24.04, Linux 6.8, ext4, warm inputs, cache disabled.
No GitHub CI is invoked. No new production code has been adopted yet.

## Tuned NUL scanning: rejected

`string.patch` calls glibc's scanner on Linux ARM only when the final byte
proves a NUL is present, retaining bounded scanning for unterminated slices.
The existing alignment, termination and hash-equivalence tests pass natively;
Clippy passes. All four 24-pair LibreOffice release cases completed with
matching initial whole-output hashes and 192 timed samples retained.
Candidate/control ratios and individual 95% log-t intervals:

| Case | Ratio [95% interval] |
|---|---:|
| Fresh, no fork | 0.988191 [0.973817, 1.002777] |
| Fresh, fork | 0.998172 [0.979731, 1.016960] |
| Reuse, no fork | 0.993435 [0.974002, 1.013255] |
| Reuse, fork | 0.998715 [0.984905, 1.012718] |

No case establishes a benefit. The private checkout's scanner was restored.
The 12-link DWARF profile includes descendants and therefore includes cleanup
outside the caller-visible fork boundary. It is diagnostic, not a wall-time
attribution or performance comparison. `flat.txt` and `lo-trace.json` retain
its summaries; all raw profile samples remain on the VM. No samples were lost;
perf reported two out-of-order events. Instrumented trace timings are not
used to claim uninstrumented latency gains.

## Worker-width diagnostic: promising, production qualification pending

The same control binary with explicit `--threads=16` against its default route
completes 24 balanced fresh/fork pairs: candidate/control
**0.878230 [0.866900, 0.889707]**, or 12.2% less time. All 48 timed samples
and equal initial whole-output hashes are retained in `width16.json`.

An untimed diagnostic build reports 5,977 command inputs and a full census of
1,636,363,386 bytes (1.52 GiB). The default single-pool route selects 32
workers. A Linux ARM-only candidate will narrow fully priced 1–2 GiB links
with 512–16,383 command inputs on hosts with at least 32 physical cores to 16
workers. Other routes and explicit user settings remain authoritative.
This diagnosis does not yet establish that the production candidate wins
against either incumbent Bald or Mold, or passes broader regression checks.
