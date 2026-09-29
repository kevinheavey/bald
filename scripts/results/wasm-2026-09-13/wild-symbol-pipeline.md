# Parallel symbol resolution and large-workload wins against Wild

Bald at `0a2736ea` beats the pinned Wild build on the large single-object
workload at eight workers: **54.066 versus 55.999 ms** in the four-arm screen,
and **54.065 versus 57.016 ms** in the separate direct comparison. That is
3.5–5.2% less elapsed time than Wild and 42.4% less than the previous Bald
build's 93.804 ms in the primary screen. This fixture contains 64,000 functions
and their data in one partial object.

The below-threshold eager case also has slightly lower single-worker medians
in both comparisons. The above-threshold single-worker case is effectively
tied: the tiny lead changes sides between runs. Wild still wins the eager
cases at eight workers, the archive tail, and ripgrep. This establishes
specific workload/worker wins, not large-workload leadership overall.

## Optimized comparison

Whole-process medians in milliseconds. The baseline is the
[previous large-workload build](wild-large-workloads.md) at `8d0b8730`.

| Workload | Workers | Previous Bald | New Bald | Wild | LLD22 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Large eager code, below threshold | 8 | 43.193 | 31.924 | 24.205 | 84.699 |
| Large eager code, above threshold | 8 | 60.460 | 40.883 | 30.015 | 114.017 |
| Large export-only archive | 8 | 73.910 | 53.922 | link failed | 122.752 |
| Large single partial object | 8 | 93.804 | 54.066 | 55.999 | 143.710 |
| Large archive tail | 8 | 75.515 | 54.924 | 31.555 | 122.944 |
| rust-ripgrep | 8 | 47.441 | 46.275 | 26.989 | 100.356 |

The primary screen has lower Bald medians than its baseline in 35 of 56
conditions, than Wild in 30 of the 54 conditions Wild completes, and than
LLD in all 56. These are counts of screen medians, not independent statistical
conclusions. All large conditions use fewer instructions. The maximum primary
instruction increase stays below 1.25%, within the unchanged 3% guard.

Eight-worker peak RSS rises from 57.7 to 62.6 MiB for large eager code,
65.2 to 69.0 MiB for the partial object, and 70.1 to 75.4 MiB for archive tail.
Wild uses 49.5, 45.0, and 47.4 MiB respectively. The single-worker partial
object falls from 65.2 to 59.2 MiB. The parallel speed gains have a real memory
cost; Bald is not the memory winner in these comparisons.

Additional worker settings:

| Workload | Workers | Previous Bald | New Bald | Wild |
| --- | ---: | ---: | ---: | ---: |
| Large eager code, above threshold | 2 | 64.005 | 53.302 | 43.618 |
| Large eager code, above threshold | auto | 62.251 | 43.864 | 30.303 |
| Large single partial object | 2 | 93.910 | 63.883 | 57.269 |
| Large single partial object | auto | 97.667 | 54.015 | 57.000 |
| Large archive tail | 2 | 79.034 | 66.482 | 44.108 |
| Large archive tail | auto | 75.791 | 57.513 | 30.945 |

## Direct confirmation and small-link tradeoffs

The direct comparisons use only the frozen final Bald and Wild executables,
with 16 samples per metric. Automatic workers also produce a lower Bald
median, but the 1.1% confirmation margin is narrower than the primary screen.

| Workload | Workers | Bald | Wild |
| --- | ---: | ---: | ---: |
| Large eager code, below threshold | 1 | 43.193 | 44.037 |
| Large eager code, below threshold | 8 | 31.544 | 24.089 |
| Large eager code, above threshold | 1 | 61.308 | 61.470 |
| Large eager code, above threshold | 8 | 41.227 | 30.587 |
| Large single partial object | 1 | 65.180 | 57.388 |
| Large single partial object | 8 | 54.065 | 57.016 |
| Large single partial object | auto | 55.396 | 56.006 |

A separate 26-condition Bald-only confirmation repeats the large gains and
checks ordinary controls, including an added sparse-archive pair after that
case looked slower in the primary screen:

| Workload | Workers | Before | After |
| --- | ---: | ---: | ---: |
| Large eager code, above threshold | 1 | 70.261 | 58.671 |
| Large eager code, above threshold | 8 | 60.486 | 41.998 |
| Large single partial object | 1 | 95.174 | 61.356 |
| Large single partial object | 8 | 94.061 | 53.493 |
| Large archive tail | 1 | 84.032 | 72.264 |
| Large archive tail | 8 | 75.029 | 55.427 |
| wasi-zlib | 1 | 4.035 | 4.010 |
| wasi-zlib | 8 | 5.482 | 5.772 |
| tls-single-thread | 1 | 1.589 | 1.567 |
| tls-single-thread | 8 | 1.598 | 1.572 |
| shared-memory | 1 | 1.108 | 1.106 |
| shared-memory | 8 | 1.107 | 1.105 |
| rust-ripgrep | 1 | 70.278 | 68.277 |
| rust-ripgrep | 8 | 47.277 | 46.060 |
| archive-sparse | 1 | 3.067 | 3.035 |
| archive-sparse | 8 | 4.810 | 4.363 |

The apparent TLS, shared-memory, and sparse-archive regressions do not repeat.
Eight-worker zlib is 0.290 ms (5.3%) higher in this confirmation, despite a
lower median in the primary screen. That tradeoff and the original samples
remain visible. Surrounding arm mix affects these small timings; confirmation
does not erase the primary results, and small differences should not be
extrapolated to other hosts.

## Source changes

The round consists of `f26d6d97`, `4bcae690`, `b2297656`, and `0a2736ea`:

- Seed the resolution cache from selected definitions, then populate remaining
  entries in parallel. Signature checking and GC reuse the cache. Wrapping
  and local mismatch stubs keep their existing selection rules.
- Build independent definition buckets in parallel for large links. Candidates
  within each bucket retain input order and the serial winner policy. Cases
  needing variant handling or diagnostics fall back to the original serial
  pass. This draws on the independent-bucket idea in
  [Wild's symbol database](https://github.com/davidlattimore/wild/blob/bfc64fd6da2812351e9b4047613cb2dbadcfa936/libwild/src/symbol_db.rs#L1656),
  while preserving Bald's own symbol and LTO rules.
- Reuse a worker pool for a single large eager object and sort large data
  classes in parallel with the same total order. Reserve large serial
  definition tables to avoid repeated growth.
- Use hash tables for metadata that only needs lookup. After validating name
  indices, compact large dense maps into direct-index rows. Build increasing
  name lists without intermediate hashing; arbitrary ordering and duplicates
  use the hash fallback. Small and sparse maps remain sparse, and hostile
  indices cannot force an unbounded dense allocation.
- Skip unused literal-name tracking when demangling is disabled. Hoist the
  relocation-list target selection out of its record loop, and avoid discard
  scans for objects with no COMDAT groups.

Bald's before/after output bytes match throughout the measured pairs. Output
validation remains enabled, including for the winning partial-object case.
Duplicate-name rejection, borrowed strings, invalid-index diagnostic order,
COMDAT behavior, symbol precedence, and local mismatch stubs have focused
regression coverage.

## Method and scope

The primary matrix has 56 conditions: five large and 19 ordinary cases at
one/eight workers, plus the above-threshold eager case, partial object, archive
tail, and ripgrep at two/automatic workers. The unchanged runner alternates
arms, uses eight samples per metric and two RSS samples, and checks runtime
and structure before timing. The direct Wild comparison and Bald-only
confirmation each use 16 samples per metric and two RSS samples.

Independent audits recompute medians, verify sample counts and complete
instruction counters, and compare Bald's before/after output hashes. Wild
and LLD must meet the runtime/structure contract but need not produce
byte-identical layout or metadata. Wild's existing export-only archive link
failures are untimed and are never counted as speed wins.

This is a warm-file, fresh-output, whole-process comparison on one host,
pinned to CPUs 24–31 with the performance governor restored to schedutil
at the end. Builds, correctness tests, diagnostic profiles, and compression
do not overlap acceptance timing. No 128-sample campaign was used.
The native wasm32 fixtures, strip-debug/stack-first flags, and competitor
binaries are unchanged. Bald and LLD use their normal merged-data layout;
Wild uses its supported unmerged layout.

Wild is pinned to `bfc64fd6da2812351e9b4047613cb2dbadcfa936`, verified against
upstream HEAD during this round. LLD is 22.0.0. Reld was freshly built from
its current upstream HEAD, `92436c0a983b0828de445ddc86945cf35c90831f`, but
rejects the WebAssembly flavor before linking. Its
[capability report](reld-wasm-coverage.md) and [raw probes](reld-wasm-probes.json)
record all five large fixtures plus ripgrep; this says nothing about its
supported native formats.

The fixed PGO training corpus is unchanged. It includes the existing native
corpus and Wasm C/Rust fixtures, Lua, zlib, and regex full/ThinLTO. The exact
large acceptance fixtures, ripgrep, and pulldown-cmark remain held out.
The final retention step keeps 29,747 unchanged and 17,869 fresh function
records. The repository-wide profile is not replaced.

## Intermediate experiments

All ordinary attribution pairs and all three optimized campaigns remain in
the records. The first optimized campaign, `4bcae690`, reduces the eight-worker
partial object from 93.592 to 60.106 ms but still loses to Wild's 57.711 ms.
Its separate direct comparison also loses, 61.206 versus 56.140 ms.

The dense-name follow-up, `b2297656`, reaches 57.172 versus Wild's 57.055 ms
in the direct comparison. Its four-arm screen happens to put Bald ahead by
0.134 ms. Those inconsistent tiny margins were treated as a tie and led to
the ordered-input follow-up, rather than a claim of leadership.

The initial cache-only ordinary candidate exceeded the unchanged 3%
instruction guard on eight-worker mostly-dead (3.13% higher). Seeding selected
definitions resolved that regression. Broader overlap between name writing
and validation did not establish a clear gain and was reverted before
`4bcae690`; the existing overlap for substantial C++ demangling remains.

The accepted parallel-definition attribution reduces ordinary eight-worker
eager time from 53.303 to 48.334 ms, the partial object from 72.929 to 67.891 ms,
and archive tail from 69.124 to 64.158 ms, against the preceding reserve-only
candidate. It costs roughly 4–6 MiB of peak RSS on these large cases.
A later ordinary pair reduces the partial object from 68.113 to 64.120 ms
with dense names; ordered construction reduces it from 65.268 to 61.824 ms
in a separate pair. Do not combine measurements from different attribution
runs into a competitor speedup.

Final build identities:

- Source/toolchain key: `60db90513561041a66b2266bf31a8a1b647daa0e45d3c4da6e2330856b6e1705`.
- Executable SHA-256: `d16da59a7f43f9b8ceaa81f7f7c2d57f01191222d8f6e3002ed7bcd712b82a11`.
- Retained profile SHA-256: `919f5b38d4d62e7b4007173b91b8055a0e0a0b887c6990d0bcae12df32e1bf04`.

## Profiles and correctness

Separate diagnostic traces put partial-object input work at 26.929 ms before
and 14.676 ms after, resolution at 11.874 and 2.329 ms, and layout at 10.648
and 5.708 ms. The final trace includes 7.519 ms of core output validation.
Its baseline path did not label validation as a separate phase, so the name
phase totals should not be compared directly across those two traces.

For archive tail, resolution falls from 17.870 to 6.548 ms and layout from
10.746 to 5.814 ms. Final input work is still 10.663 ms and validation
6.926 ms. These individual in-process traces are diagnostics, not acceptance
medians. Sampled self cycles still concentrate in linking, parsing, sorting,
and validation; their parallel CPU proportions are not wall-time savings.

The final source passes 58 Wasm unit tests. Both the final ordinary executable
and the final optimized executable pass 182 integration tests with nine
dependency skips, 46 GC/type-reference tests for each memory width, and all
2,694 malformed-input cases with zero failures. The first optimized candidate
also passed these integration, GC, and malformed suites. Intermediate ordinary
and focused-test logs are retained. All final measurement-integrity audits,
runtime preflights for timed arms, and before/after instruction guards pass.

## Records

[Measurements, builds, profiles, patches, and test logs](https://github.com/kevinheavey/bald/blob/f01900a060dbe18e276ce9aeecb3c88bb66ac09e/scripts/results/wasm-2026-09-13/wild-symbol-pipeline-records.tar.gz)
retain all ordinary attribution pairs and three optimized campaigns:
`bald-wasm-symbol-pgo.Xgl28W`, `bald-wasm-symbol-final.jmcl7m33`, and the final
`bald-wasm-ordered-final.jtrj8hwi`. Ordinary and Reld experiments are under
`bald-wasm-wild-reld.yWr6YE`. The bundle includes per-sample reports, manifests,
audits, runner commands, retained profiles, build identities, and the combined
source patches. Raw sampled stacks and executables remain local.
Inputs remain the [ordinary corpus](https://github.com/kevinheavey/bald/blob/f01900a060dbe18e276ce9aeecb3c88bb66ac09e/scripts/results/wasm-2026-09-13/wild-inputs.tar.gz) and
[large-code corpus](https://github.com/kevinheavey/bald/blob/f01900a060dbe18e276ce9aeecb3c88bb66ac09e/scripts/results/wasm-2026-09-13/wild-routing-inputs.tar.gz).
