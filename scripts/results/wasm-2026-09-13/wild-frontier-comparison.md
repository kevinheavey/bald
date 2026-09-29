# Flat storage and parallel archive parsing versus Wild

The optimized build at `d13990c5` reduces ripgrep's eight-worker median from
62.382 to 48.933 ms (21.6%) and the large archive tail from 102.172 to 86.121 ms
(15.7%). Wild still leads these cases at 26.070 and 29.273 ms. This is measurable
progress, not comprehensive WebAssembly leadership.

## Source changes and build

Relative to the [previous optimized build](wild-name-storage.md) at `b17ba5ab`:

- [Select ordinary definitions in one pass](wild-definition-selection.md),
  retaining the existing variant/diagnostic fallback.
- [Store object relocations in flat arrays](wild-flat-relocations.md), replacing
  per-chunk allocations with ranges and preserving relocation order/validation.
- [Parse native archive frontiers in parallel](wild-archive-frontier.md) on the
  existing worker pool. Selection, errors and reports remain serial. A conservative
  size bound skips frontier collection when no bounded batch can meet the existing
  parsing threshold.

The final PGO experiment retrains the same separate native, Wasm and LTO corpus,
including the existing native Wasm families at one/four workers. Ripgrep and
pulldown-cmark are held out. The unchanged retention helper keeps 29,747 unchanged
function records and 17,741 fresh records. The repository-wide profile is not
promoted or replaced. Ordinary-release attribution and regression tests are in
the linked source reports.

## Final optimized comparison

Eight-worker medians, milliseconds:

| Workload | Previous optimized Bald | New optimized Bald | Pinned Wild dev | LLD22 |
| --- | ---: | ---: | ---: | ---: |
| dense | 17.797 | 17.472 | 10.977 | 31.545 |
| mostly-dead | 14.567 | 12.601 | 9.394 | 49.015 |
| many-small | 12.243 | 11.897 | 13.126 | 23.292 |
| debug-stripped | 19.597 | 18.129 | 10.221 | 38.620 |
| comdat-final | 3.342 | 3.354 | 4.513 | 11.678 |
| rust-pulldown-cmark | 17.037 | 16.108 | 10.856 | 34.246 |
| rust-ripgrep | 62.382 | 48.933 | 26.070 | 98.787 |
| Large eager code | 70.676 | 62.588 | 31.094 | 114.311 |
| Large single partial | 109.434 | 104.031 | 56.334 | 143.274 |
| Large archive tail | 102.172 | 86.121 | 29.273 | 120.351 |

Bald has lower medians than the previous optimized build in 38 of 62 primary
conditions and than LLD in all 62. Wild is lower in 30 of the 60 conditions it
completes. Its two existing export-only archive failures are recorded separately
and do not count as speed wins. These are screen-median counts, not 62 independent
statistical conclusions.

Eight-worker ripgrep RSS falls from 108.7 to 101.3 MiB; the large archive tail
falls from 77.2 to 73.5 MiB. Wild remains lower at 63.0 and 46.5 MiB respectively.
The largest instruction increase in the final primary screen is 1.94%, below the
unchanged 3% audit guard. Before/after output hashes match in every condition.

The native wasm32 runtime contract, strip-debug/stack-first flags, manifests and
competitor builds are unchanged. Wild is pinned to
`bfc64fd6da2812351e9b4047613cb2dbadcfa936` in the retained source checkout. Bald/LLD
use their normal merged-data layout; Wild uses its supported unmerged layout.
Outputs are not byte/layout/metadata-equivalent across competing linkers. Bald's
output validation remains enabled. This is a warm-file, fresh-output,
whole-process comparison on one host.

The runner alternates arms, takes eight samples per metric and two RSS samples,
checks runtime/structure and fingerprints all inputs/binaries. CPUs 24–31 are
pinned under the performance governor, then restored to schedutil. Builds,
tests and profiles do not overlap acceptance timing. The audit recomputes
medians and verifies sample counts, hashes and complete instruction counters.

## Rejected overhead and timing confirmation

The first PGO refresh at `459b3e49` increased dense-archive instructions by 4.0%.
Archives of tiny members repeatedly searched for batches too small to parse.
The size-bound follow-up removed this overhead; its ordinary-release attribution
shows 4.7% fewer instructions and 4.9% lower elapsed time than that first batching
version. The final PGO build and all 62 primary conditions were rerun with the
fix. Both optimized campaigns are retained rather than replacing the first one's
records.

The final four-arm screen also suggests several small-link timing regressions,
including about 7.5% on single-worker zlib. A targeted Bald-only confirmation
uses the same executables and inputs with 16 samples per metric:

| Workload | Workers | Before ms | After ms |
| --- | ---: | ---: | ---: |
| data-segments | 1 | 1.298 | 1.294 |
| data-segments | 8 | 1.270 | 1.282 |
| wasi-zlib | 1 | 4.071 | 4.077 |
| wasi-zlib | 8 | 5.708 | 5.672 |
| rust-pulldown-cmark | 1 | 14.876 | 14.418 |
| rust-pulldown-cmark | 8 | 16.546 | 15.848 |
| tiny | 1 | 1.058 | 1.057 |
| tiny | 8 | 1.067 | 1.058 |
| archive-sparse | 1 | 3.814 | 3.800 |
| archive-sparse | 8 | 5.767 | 5.405 |

The larger apparent regressions do not repeat. Data-segments remains about
0.9% higher at eight workers; single-worker zlib differs by 0.006 ms. Timing
sensitivity to the surrounding arm mix remains a limitation. The confirmation
does not turn the primary counts into statistical victories, and the roughly
1–4% higher unconfirmed small/data controls remain visible in the raw results.
No 128-sample campaign was used.

## Profiles and remaining work

Separate diagnostic traces show ripgrep resolution falling from 25.393 to
11.916 ms and large-archive resolution from 29.423 to 16.548 ms. These individual
in-process traces are not the whole-process acceptance medians above.

Sampled self-cycle profiles still put ripgrep object parsing near 28% and body
validation/its wrapper near 21%. On the large archive, validation/wrappers are
about 43%, the main link routine about 19%, and symbol-order sorting about 3%.
These CPU-cycle proportions include parallel work and are not wall-time savings
estimates. Input metadata/resolution, layout and validation remain substantial
places to investigate; the new archive schedule alone cannot erase Wild's lead.

Final optimized validation passes: 51 unit tests, 182 integration tests with
nine dependency skips, 46 GC/type-reference tests at each memory width, and
2,694 malformed-input cases with zero failures. The final archive-order
regression runs as part of that integration suite. Both preceding ordinary
source changes also passed the full suites before being committed.

## Identity and records

- Final source/toolchain key: `2461fb9cf3139fb9d2bfb9e12cc3a9562ce62d3044cc381be8f4491d346ccd6f`.
- Optimized executable SHA-256: `0756960c7b0fe5034c165cbbee1774ab732dcee383c27e8c3475f4afb7762497`.
- Retained profile SHA-256: `0c21c6ac904c14196e4ccc1b803626bde48c353cb333da4dc88f0c1d028ad40f`.

[Raw measurements and validation records](wild-frontier-comparison-records.tar.gz)
retain both optimized campaigns, manifests, sample arrays, independent audits,
training/build identities, retained profiles, logs, the combined patch and
symbol-only cycle reports. Raw sampled stacks and executables stay local.
The original scratch roots are `bald-wasm-frontier-pgo.pQ3GH4` (before the size
bound) and `bald-wasm-frontier-final.WbOQLk` (final). Acceptance inputs remain the
[ordinary corpus](https://github.com/kevinheavey/bald/blob/a785bf7d3112000fecccceb79a2ab2ba9b111aa9/scripts/results/wasm-2026-09-13/wild-inputs.tar.gz) and [large-code corpus](https://github.com/kevinheavey/bald/blob/a785bf7d3112000fecccceb79a2ab2ba9b111aa9/scripts/results/wasm-2026-09-13/wild-routing-inputs.tar.gz).
