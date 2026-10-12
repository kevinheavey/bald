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

## Broad ARM census narrowing: rejected

`broad-policy.patch` changes the automatic fully priced 1–2 GiB route from
32 to 16 workers for 512–16,383 inputs. The native tests and Clippy pass,
but its complete 24-pair screen regresses reuse/no-fork. Candidate/control:

| Case | Ratio [95% interval] |
|---|---:|
| Fresh, no fork | 0.952051 [0.938516, 0.965781] |
| Fresh, fork | 0.874725 [0.855209, 0.894687] |
| Reuse, no fork | 1.071764 [1.058940, 1.084744] |
| Reuse, fork | 0.991888 [0.975036, 1.009032] |

All 192 timed samples and equal initial whole-output hashes remain in
`policy-lo.json`. The broad variant is not adopted.

## Fresh-only census route: independent qualification running

`fresh-policy.patch` retains the original chooser, including explicit user
settings, then narrows only its eligible 32-worker Linux ARM decisions when
the output path does not exist. Any existing output or metadata-check error
retains the old decision. x86 and Apple ARM retain the old call path.
The pure admission policy checks 1–2 GiB of fully priced inputs and a
512–16,383 input fan-in; larger and differently shaped links retain their
route. The Rust crate-size and wildcard guards pass, and native N1 and M4
affected-crate tests and Clippy pass.

A new 24-pair four-mode screen gives candidate/control:

| Case | Ratio [95% interval] |
|---|---:|
| Fresh, no fork | 0.957981 [0.931992, 0.984695] |
| Fresh, fork | 0.886581 [0.867599, 0.905979] |
| Reuse, no fork | 0.996548 [0.967279, 1.026702] |
| Reuse, fork | 1.003342 [0.983854, 1.023217] |

All 192 samples and initial equal output hashes are retained in
`fresh-lo.json`. Neither reused-output case establishes a regression. The
independent three-arm qualification uses 24 fixed rounds per case, no interim
stopping, the 1% practical margin and Holm adjustment across all comparisons.
It includes LibreOffice release, TensorFlow release, and native ARM Firefox
debug. It validates ELF/export identity, output stability and poisoned reuse,
and runs identical-binary controls. Production qualification is pending.
