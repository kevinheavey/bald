# Remaining LibreOffice ARM case

Control: archived main `38260764a`, plain release on the existing 32-vCPU
Neoverse N1 VM, Ubuntu 24.04, Linux 6.8, ext4, warm inputs, cache disabled.
No GitHub CI is invoked. The fresh-only route is qualified; the rejected trials below are retained.

The remaining LibreOffice release **fresh/fork** case is now an established
Mold win: **Mold/Bald 1.154922 [1.122437, 1.188347]**, or **13.4% less caller
link time**. The same-session incumbent comparison is
**control/Bald 1.134173 [1.107798, 1.161176]**, or **11.8% less time**.
Both wins hold after Holm adjustment across all 24 comparisons in the
independent qualification.

The change selects 16 workers only for the old automatic 32-worker Linux ARM
route when a complete 1–2 GiB census has 512–16,383 inputs and the output path
does not exist. Existing outputs, explicit settings and other routes retain
their original decision. The x86 and Apple ARM call paths are unchanged.
A broad version hurt reused output and was rejected before adopting this
fresh-only version.

The fixed qualification covers twelve cases: all four output/fork modes of
LibreOffice release, TensorFlow release, and native ARM Firefox debug. It has
**12 Mold wins, zero losses**, and **one incumbent win with no established
incumbent losses**. Eleven incumbent comparisons remain not established.
This is a focused follow-up, not a fresh 84-case geomean. The prior full-suite
headline remains the prior session's measurement. See [all cases](cells.md),
[summary](summary.json), and [raw qualification](qualified.json.gz).
Applications are not executed; validation is structural ELF/export checking.
These are warm-input results on N1, not a claim about every ARM CPU.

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

## Worker-width diagnostic

The same control binary with explicit `--threads=16` against its default route
completes 24 balanced fresh/fork pairs: candidate/control
**0.878230 [0.866900, 0.889707]**, or 12.2% less time. All 48 timed samples
and equal initial whole-output hashes are retained in `width16.json`.

An untimed diagnostic build reports 5,977 command inputs and a full census of
1,636,363,386 bytes (1.52 GiB). The default single-pool route selects 32
workers. This diagnostic motivated the broad candidate below; the independent
qualification above establishes the final fresh-only route.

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

## Fresh-only census route: qualified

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
and runs identical-binary controls. All 864 timed samples, 36 validation records and nine passed poisoned-reuse
records are retained. The three eight-pair A/A controls are inconclusive,
with no false win or loss; they do not establish parity inside the 1% margin.
The report is complete, with no validation failures.

## Source and other-machine checks

The qualified candidate was built from the `38260764a` control archive plus
`fresh-policy.patch`. A forced native rebuild after touching every changed
source is byte-identical to the qualified binary, SHA-256
`9b651e08c211e6817a8a45b555f938667d52143c05a50643437c7a124e2f3ae3`.
The native source hashes are recorded in `final-source-hashes.txt`.
Affected-crate tests and Clippy pass on N1 and M4; the final native runtime
also passes Clippy on both hosts. Workspace size and wildcard guards pass.

Independent EPYC and Ryzen builds compare the exact archived control and
fresh candidate. Candidate source files were touched before rebuilding,
avoiding stale artifacts from tar timestamps. `.text`, `.rodata`, and
`.eh_frame` match exactly. The sole changed `.data.rel.ro` word is the
`StartupWait::WorkerIdle` unreachable-panic source line, 454 to 473.
All loaded-section addresses and sizes match; only that metadata and the
GNU build-ID note differ. Section and loaded-section comparison reports are
retained for both hosts. No GitHub CI ran.

The integrated main lockfile additionally preserves the concurrent
`f8e7b7e8f` plugin-runtime dependencies. All five changed production source
files match the qualified archive exactly; source and integration hashes
are recorded separately in `source.json`.

Final integration rebased onto `7febb59c2`, retaining concurrent plugin and
PE DLL fixes. The recorded production source and integrated lockfile hashes
remain unchanged. All 20 affected tests, runtime Clippy, and both workspace
guards passed again after integration.
