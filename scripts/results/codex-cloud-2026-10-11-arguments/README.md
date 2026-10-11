# Argument-loading and parsing diagnostics

Measured 2026-10-11 on the existing Intel Xeon Platinum 8573C cloud environment.
No first-party implementation changed. Retained baseline is `3c708a33`; the
report-only starting checkout is `bec6dd71`. The selected installed Bald remains
the pair recorded in the previous profile report's `frozen-baseline.json`.

## Findings

There was no demonstrated functional downside to the earlier removal of the
native frontend's redundant `args_os().next()` copy. Its response-file,
WebAssembly alias/routing, corpus and plugin checks passed. All 28 comparisons
in the 8,064-link performance trial were inconclusive, so it was reverted under
the conservative performance acceptance rule. Inconclusive does not establish
equivalence or prove no regression. The reversion was not evidence of a defect.
That candidate added program-name storage and an accessor to the response
loader; it did not remove the separate `args_os().next()` in ELF parsing's
MinGW-emulation detection. See the archived follow-up candidate source patch.

The Linux loader already stores arguments in one shared UTF-8 buffer with
span references. Possible additional work includes avoiding its procfs read,
reducing preliminary scans, and passing the retained original program name
through both frontend routing and ELF parsing. An API change must preserve
MinGW argv[0] defaults, WebAssembly aliases, response quoting and fallbacks.

Median first-call phase times for direct invocation, microseconds:

| Case | Expanded arguments | Load | Frontend argv[0] copy | Collect references | ELF parse |
| --- | ---: | ---: | ---: | ---: | ---: |
| chain-9 | 15 | 18.22 | 1.71 | 0.13 | 39.15 |
| chain-2000 | 2,007 | 204.48 | 54.61 | 15.09 | 473.57 |
| ripgrep-debug | 355 | 82.08 | 21.72 | 2.99 | 171.90 |
| ripgrep-release | 116 | 38.27 | 6.56 | 0.40 | 111.02 |

The parse column includes the parser's own separate full command-line copy,
prescans, option interpretation and finalization. It excludes dropping the
returned result. The frontend copy column measures a standalone `args_os().next()`
matching the earlier redundant-copy mechanism, not its path-name comparisons.

Corresponding retained-baseline full-link medians were 5.914, 30.590, 212.418
and 110.907 ms. The sums of the four phase medians are approximately 1.00%,
2.44%, 0.13% and 0.14% of those full-link medians. These are indicative scales,
not phase fractions measured inside the production executable, achievable
speedup promises, or a new comparison with Wild. Sums of medians need not equal
the median of a sum. Missing frontend routing/runtime work is not included.

When exactly the same arguments are supplied via one GNU response file, the
process has one argument besides argv[0], although ELF parsing still sees the
full expanded list. Median first-call frontend copies fall to 0.56, 0.87, 3.18
and 1.05 us, respectively. Response expansion itself costs additional work;
these observations do not establish that response-file invocation is faster.

Warm repeated calls were also retained in the JSON. For chain-9, warmed loading
was 7.13 us, the copy 0.22 us and parsing 4.67 us. For direct chain-2000 they
were 283.27, 28.92 and 612.28 us. Warm numbers can differ in either direction
because of allocator state, locality and timing conditions. They characterize
mechanisms, not fresh-process linker performance; no warm-loop performance
claim is substituted for an end-to-end measurement.

## Method and limitations

`probe.rs` links unchanged cached release libraries directly with Rust 1.99,
optimization level 3, ThinLTO, one codegen unit and Bald's global allocator.
It configures the same one-shot allocator policy as the native frontend.
The standalone executable is static PIE: ELF ET_DYN, no interpreter and no
DT_NEEDED. Standard Rust bundled static CRT is used; this is not the production
package's SDK-built executable. Exact compiler, library and binary hashes are
in `receipts.json`. The relevant first-party sources match `3c708a33`.

Each of four real corpus commands was measured both directly and through
a response file, with 32 fresh processes per case/mode: 256 processes total.
Each fresh process records its first load, copy, reference collection and parse,
then averages 128 repetitions of loading, copying and parsing. The parsed result
must be a successful link request, and expanded argument counts are checked.
No output linking is performed by the probe. Every sample is retained.
The first-call sequence is fixed; earlier phases can initialize facilities used
by later phases. Production initialization order, whole-program code layout,
and other frontend activity may change the exact costs. The probe's executable
name is not a MinGW or WebAssembly alias; alias correctness was checked in the
earlier candidate trial, not re-established by this timing probe.

After phase measurements, 16 fresh, verified retained-baseline links per case
ran using the existing `bench_exec` ready/go boundary, no fork, one linker
thread, disabled link caches and fresh output files. Outputs passed expected
exit codes or ripgrep version/search checks. This totals 64 verified links.
All runs inherited a two-CPU affinity mask, leaving room beneath the host's
four-core quota. Do not pool these timings with prior four-core measurements.
There is no competing linker arm, A/A calibration or confidence-interval claim
in this diagnostic.

All 12 phase/full-link blocks passed the existing no-compiler, quiet-host and
unchanged `nr_throttled` checks. Free output space exceeded the 20 GiB guard.
No observations were discarded or retried. A reporting-only Python error
occurred after the first completed full-link block: a nonexistent formatting
helper was called. The saved 256 probe observations and first 16 verified links
were preserved. `--resume-full-links` continued the three unrun cases and
skipped the already completed case; no timing block was repeated.

## Reproduction

Sources and raw observations are archived here. The executable and response
files remain outside Git at `/workspace/bench-cloud/args-2026-10-11/`.
`build.sh` compiles using the receipt-pinned existing cached library paths.
If those artifacts are unavailable, rebuild the unchanged libraries with the
repository release toolchain and update the explicit paths and receipts;
do not silently use other cached source versions. `measure.py` uses the existing
cloud corpus/run helpers and recreates the response files. Adapt absolute
workspace paths when moving this diagnostic to another environment.

Run `bash build.sh`, then `python measure.py` after activating
`/workspace/tooling/bald-env.sh`, with no concurrent builds or profilers.
Copy the diagnostic scripts to their documented external root first if working
solely from this archive. A normal invocation creates a new report; the resume
flag is only for a report with completed phase measurements and entire saved
full-link blocks. Reproduction is not expected to reproduce exact timings.

No source optimization or benchmark win is accepted by this report.
