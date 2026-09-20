# Large-workload optimization versus Wild

The optimized build at `66f83de6` reduces the eight-worker large archive tail
from 86.174 to 74.661 ms (13.4%) and the large single-object link from 102.838
to 94.136 ms (8.5%). Wild remains faster at 31.384 and 55.697 ms. The changes
close part of the gap; they do not establish large-workload leadership.

## Source changes

The baseline is the [previous optimized build](wild-frontier-comparison.md)
at `1ca7ffcc`. This batch contains:

- Borrow validation resources while workers run, then drop the owning handles
  on the caller, reducing contention on shared module state. Large explicit
  single-worker links also use borrowed resources.
- Group data by storage class before comparing names. Find the sorted class
  boundaries with binary searches instead of scanning every chunk again.
- Index archive providers directly by existing dense symbol IDs, sharing the
  original member-order policy with the generic name-keyed adapter. Fill the
  provider rows without a second temporary claim array.
- Try the adjacent CODE chunk before binary search when a relocation leaves
  its previous function body. Preserve the fallback and all range checks.

[Validation and data-order attribution](wild-large-validation-layout.md) and
[provider/parser attribution](wild-large-indexing.md) record the ordinary
release experiments, source tradeoffs, and regression tests. No output
validation is disabled, and before/after output hashes match throughout.

## Optimized comparison

Eight-worker whole-process medians, milliseconds:

| Workload | Previous Bald | New Bald | Pinned Wild dev | LLD22 |
| --- | ---: | ---: | ---: | ---: |
| Large eager code, below threshold | 48.948 | 44.062 | 22.756 | 85.606 |
| Large eager code, above threshold | 62.128 | 61.489 | 29.813 | 115.327 |
| Large export-only archive | 86.636 | 76.191 | link failed | 123.139 |
| Large single partial object | 102.838 | 94.136 | 55.697 | 143.817 |
| Large archive tail | 86.174 | 74.661 | 31.384 | 121.850 |
| rust-ripgrep | 48.407 | 48.163 | 25.133 | 99.150 |
| dense | 17.556 | 16.029 | 10.260 | 32.438 |
| archive-sparse | 5.563 | 4.555 | 5.234 | 15.554 |

Additional large-workload worker settings:

| Workload | Workers | Previous Bald | New Bald | Wild |
| --- | ---: | ---: | ---: | ---: |
| Large eager code, above threshold | 2 | 71.227 | 64.578 | 43.833 |
| Large eager code, above threshold | auto | 68.064 | 61.549 | 30.744 |
| Large single partial object | 2 | 103.040 | 94.482 | 56.916 |
| Large single partial object | auto | 114.851 | 98.523 | 55.995 |
| Large archive tail | 2 | 93.301 | 79.626 | 43.771 |
| Large archive tail | auto | 83.941 | 75.693 | 30.323 |

The primary screen has 56 conditions: five large and 19 ordinary cases at
one/eight workers, plus three large cases and ripgrep at two/automatic workers.
This focuses the extra worker settings on large workloads; it is not the prior
report's 62-condition matrix. Bald has lower medians than its baseline in
27 of 56 conditions and than LLD in all 56. Wild has lower medians in 30 of
the 54 conditions it completes. Its two existing export-only archive failures
are recorded separately, never counted as speed wins. These counts summarize
screen medians, not independent statistical conclusions.

Eight-worker large-archive RSS falls from 73.5 to 70.1 MiB; Wild uses 48.2 MiB.
Ripgrep RSS is essentially unchanged at 101.6 versus 102.2 MiB, with Wild at
63.8 MiB. Every large condition uses fewer instructions. The maximum primary
instruction increase is 2.60% on single-worker rust-collections, below the
unchanged 3% guard.

## Rejected overhead and timing confirmation

The first combined PGO build at `815499e5` exceeded the guard on TLS, using
3.51% more instructions than the baseline. After class sorting, a linear
group scan reread every chunk's flags, even for homogeneous inputs. The
boundary-search follow-up at `66f83de6` preserves the same total data order.
Its separate ordinary-release screen saves about 1% of TLS instructions and
0.4–0.6% on the large controls, with mixed elapsed changes and identical hashes.
Six focused TLS/BSS/alignment tests pass. The final PGO build reduces the
combined TLS increase to 2.32%; both optimized campaigns remain in the records.

The final four-arm screen again suggests several small-link and single-worker
timing regressions. A separate Bald-only confirmation uses the same frozen
executables and inputs, with 16 samples per metric across 24 conditions:

| Workload | Workers | Before ms | After ms |
| --- | ---: | ---: | ---: |
| Large eager code, above threshold | 1 | 71.432 | 70.433 |
| Large eager code, above threshold | 8 | 62.915 | 61.987 |
| Large single partial object | 1 | 98.207 | 95.423 |
| Large single partial object | 8 | 103.062 | 93.488 |
| Large archive tail | 1 | 91.772 | 83.974 |
| Large archive tail | 8 | 86.260 | 75.256 |
| dense | 1 | 16.507 | 16.244 |
| debug-stripped | 1 | 19.523 | 19.367 |
| wasi-zlib | 1 | 4.087 | 4.020 |
| wasi-zlib | 8 | 5.597 | 5.724 |
| tls-single-thread | 1 | 1.577 | 1.594 |
| tls-single-thread | 8 | 1.579 | 1.599 |
| rust-ripgrep | 1 | 71.347 | 70.699 |
| rust-ripgrep | 8 | 48.345 | 47.372 |

The large gains repeat and the larger apparent single-worker regressions do
not. Small tradeoffs remain: eight-worker zlib is 2.3% higher, TLS about
1.1–1.3% higher, and shared-memory eight-worker time 1.2% higher. Unconfirmed
small/data controls remain visible in the primary records. Sensitivity to the
surrounding arm mix limits timing conclusions; the confirmation does not erase
the original samples. No 128-sample campaign was used.

## Method and build identity

The unchanged runner alternates arms, uses eight samples per metric and two
RSS samples in the primary screen, checks runtime/structure, and fingerprints
inputs and binaries. The independent audit recomputes medians, verifies
sample counts and complete instruction counters, and checks output hashes.
All final primary and confirmation audits pass, including the instruction
guard. CPUs 24–31 are pinned under the performance governor and restored to
schedutil afterward. Builds, tests, profiles and compression do not overlap
acceptance timing.

This is a warm-file, fresh-output, whole-process comparison on the same host.
The native wasm32 runtime contract, strip-debug/stack-first flags, corpus and
competitor builds are unchanged. Wild is pinned to
`bfc64fd6da2812351e9b4047613cb2dbadcfa936`; LLD is 22.0.0. Bald/LLD use their
normal merged-data layout and Wild its supported unmerged layout. Competitor
outputs are not byte/layout/metadata-equivalent.

The fixed PGO training corpus is unchanged; ripgrep and pulldown-cmark remain
held out. The retention helper keeps 29,747 unchanged function records and
17,759 fresh records. The repository-wide profile is not replaced.

- Source/toolchain key: `1aaccaa0c6e9d56691a7b1652e62e201c0e1996bdd176e9acfe052468ff2e1fa`.
- Optimized executable SHA-256: `c08f3f6a5299f78d7a7ed7a695cf9f12f01aea03c56a8baebfdc1ef1bb48e319`.
- Retained profile SHA-256: `5ef5d29cd4c62e81f2806f87677e667736a34c7f77ccc814c1d53a30707dadf3`.

## Profiles and validation

Separate diagnostic traces show large-archive input/index work falling from
18.503 to 10.623 ms and core validation from 12.590 to 7.500 ms. Resolution
remains about 16.4 ms and layout about 10.8 ms in the final trace. Ripgrep's
validation falls from 2.613 to 2.118 ms. These individual in-process traces
are not the whole-process acceptance medians.

Sampled self-cycle profiles put the large archive's main link routine near
31%, byte comparisons near 9%, and name sorting near 6%. Ripgrep parsing is
about 27% and the function validator about 15%. These proportions include
parallel CPU work and are not estimates of wall-time savings. Symbol
resolution, layout, and input parsing remain targets for closing Wild's lead.

The source changes pass 15 shared extraction and 51 Wasm unit tests. The
combined ordinary executable passes 182 integration tests with nine dependency
skips, 46 GC/type-reference tests per memory width, and 2,694 malformed cases
with zero failures. The boundary-search follow-up's focused tests are recorded
above.
The final optimized executable also passes the integration suite (182 tests,
nine dependency skips), both 46-test GC/type-reference suites, and all 2,694
malformed cases with zero failures.

## Records

[Raw measurements and validation records](wild-large-workloads-records.tar.gz)
retain both optimized campaigns, the boundary-search attribution, manifests,
samples, audits, build/training identities, retained profiles, patches and logs.
The scratch roots are `bald-wasm-large-pgo.k3tmTz` (before the boundary fix),
`bald-wasm-class-boundaries.Fiwv39` (ordinary attribution), and
`bald-wasm-large-final.Snplyr` (final). Raw sampled stacks and executables stay
local. Inputs remain the [ordinary corpus](https://github.com/kevinheavey/bald/blob/715e18aaa8ceda45b9c44fb422f972f864b3ed17/scripts/results/wasm-2026-09-13/wild-inputs.tar.gz) and
[large-code corpus](https://github.com/kevinheavey/bald/blob/715e18aaa8ceda45b9c44fb422f972f864b3ed17/scripts/results/wasm-2026-09-13/wild-routing-inputs.tar.gz).
