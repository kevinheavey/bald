# Reduce large-link validation contention and data sorting

This follows the [archive-parsing comparison](wild-frontier-comparison.md).
The baseline source is `114938d2` (same production source as `1ca7ffcc`).
Two independently screened changes target the remaining large native links.

## Borrow validator resources across worker jobs

Function validation now borrows each function's module resources. The owning
handles remain alive until all jobs finish and are dropped on the caller.
Workers previously dropped an Arc referring to the same module after every
function, writing a shared reference count near metadata they also read.
Borrowing avoids those competing writes while retaining the same wasmparser
validator, features, type/index context and allocation reuse for every body.

All job paths keep their original first-error precedence. The two-lane and
scoped paths borrow slices rather than moving the function vectors; scoped
spawn failure still falls back to serial work. Large jobs finish all ranges
before consuming results. The existing validator regression covers serial,
two-lane, wide-pool and malformed-body/structure error cases.

The hypothesis came from the large-link cycle profile: the validation wrapper
accounted for 26% of self cycles, with sampled stalls around module/type reads
and atomic handle drops. Those samples are not a direct cache-coherence proof;
the multithreaded timing improvements below support the contention explanation.

## Group data storage classes before comparing names

The old sort repeatedly loaded chunk TLS flags and checked the BSS name prefix
while comparing data-section names. It now groups the four storage classes first,
then sorts each group by name and original object/segment coordinates. This is
the same total order, including ties, with no new allocation. It avoids accessing
a separate chunk record on each comparison in the large name sort.

## Ordinary-release attribution

Both arms use ordinary release builds without Rust PGO. The data-sort screen's
baseline already contains borrowed validator resources. Eight-worker elapsed
medians in milliseconds and instruction changes:

| Change | Workload | Before | After | Instructions |
| --- | --- | ---: | ---: | ---: |
| Borrow validation | large-code-above | 76.075 | 71.401 | -0.34% |
| Borrow validation | large-code-partial | 109.047 | 103.828 | -0.29% |
| Borrow validation | large-code-archive-tail | 97.394 | 92.347 | -0.29% |
| Borrow validation | dense | 19.187 | 18.192 | -0.37% |
| Borrow validation | rust-ripgrep | 55.731 | 55.460 | -0.04% |
| Group data | large-code-above | 71.293 | 68.860 | -5.71% |
| Group data | large-code-partial | 103.813 | 101.905 | -4.51% |
| Group data | large-code-archive-tail | 92.165 | 90.861 | -4.87% |
| Group data | dense | 18.216 | 17.437 | -4.82% |
| Group data | rust-ripgrep | 54.416 | 54.907 | -1.26% |

Borrowing saves roughly 5 ms on the large eight-worker cases while leaving
single-worker results essentially unchanged. Its largest instruction increase
across 28 conditions is 0.35%. Data grouping lowers instructions at least 4.5%
in all ten large conditions; all ten elapsed medians improve. On the other 18
conditions its maximum instruction ratio is effectively unchanged. Ripgrep's
data-sort screen is mixed (slightly better serial, slightly worse at eight
workers); it does not establish a ripgrep speedup.

Every before/after output hash matches. Both independent audits pass, including
sample counts, counters, medians and the unchanged instruction guard. The
existing runner uses eight samples per metric, two RSS samples, alternating
arms, runtime/structure checks and fingerprints. CPUs 24–31 run pinned under
the performance governor and are restored to schedutil. Builds and tests do
not overlap acceptance timing. These attribution results are not a refreshed
optimized comparison against Wild.

Borrowed validation passes 51 unit tests, 182 integration tests with nine
dependency skips, 46 GC/type-reference tests per memory width and 2,694 malformed
cases with zero failures. Data grouping then passes the 182-test integration
suite, both 46-test GC suites and six focused TLS/BSS/alignment/merge tests.

[Raw records](wild-large-validation-layout-records.tar.gz) retain both screens,
manifests, patches, logs, audits and the earlier validator assembly annotation
under `bald-wasm-borrowed-validator.EPMhta` and `bald-wasm-data-order.eDq9Ly`.
Inputs remain the [ordinary](https://github.com/kevinheavey/bald/blob/715e18aaa8ceda45b9c44fb422f972f864b3ed17/scripts/results/wasm-2026-09-13/wild-inputs.tar.gz) and [large](https://github.com/kevinheavey/bald/blob/715e18aaa8ceda45b9c44fb422f972f864b3ed17/scripts/results/wasm-2026-09-13/wild-routing-inputs.tar.gz)
acceptance corpora. The next optimized comparison assesses the combined changes.
