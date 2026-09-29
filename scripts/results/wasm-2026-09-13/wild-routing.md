# Parser storage and existing-worker scheduling

This follows [the relocation/code-writing round](wild-relocations.md). The
purpose is comprehensive performance leadership, but the measurements do not
yet establish it. Enlarging the corpus exposed an archive shape where even
LLD22 beats the ordinary-release Bald build; that failure is retained.

## Retained changes

- `77d8388c`: reserve parser record storage from declared counts, capped by
  the available encoded bytes and minimum record width. Replace the hash set
  for one-byte linking-subsection IDs with a fixed 256-entry table. Oversized
  malicious counts still reject without requesting billions of records.
- `4403661d`: large-code validation can reuse more than two existing workers.
  With at least 1 MiB of function bodies, use at most four byte-balanced ranges
  per worker. Do not start another executor; retain small, single-worker and
  dominant-function routes, ordered errors and complete output validation.
- `1ab7abdc`: scan native lazy-archive metadata in the existing pool above the
  existing 256 KiB input threshold. Bound subdivision to four groups per
  worker and reuse `bald_input_storage::par_collect_ok` for ordered results.
  Actual extraction stays serial and unchanged. Mixed/bitcode archives retain
  their producer-matched path, and ignored Rust metadata remains ignored.

Wild's pinned source (`bfc64fd6da2812351e9b4047613cb2dbadcfa936`) processes
archive members in parallel in `libwild/src/input_data.rs`. Bald's Mach-O
loader already has the analogous independent native scan. This change reuses
Bald's machinery; it does not copy Wild's source or speculate about extraction
winners.

## Attribution with ordinary release builds

These are isolated source-change screens, not optimized-build comparisons.
Eight-worker medians in milliseconds:

| Change | Workload | Before | After |
| --- | --- | ---: | ---: |
| Parser storage | Dense | 23.306 | 22.922 |
| Parser storage | Mostly dead | 18.410 | 18.076 |
| Parser storage | ripgrep | 85.556 | 83.938 |
| Wider validation | ripgrep | 83.459 | 78.714 |
| Bounded archive scan | ripgrep | 78.623 | 77.068 |

Parser storage lowers dense peak RSS from 21,468 to 18,016 KiB and mostly-dead
from 30,302 to 26,082 KiB at eight workers. Its 16-row screen has fewer
instructions in every row. Pulldown-cmark has a small higher elapsed median;
that is not hidden or called a win.

The 16-sample Bald-only wider-validation confirmation finds no material change
in the larger archive and single-partial-object controls. The first archive
scan, without bounded subdivision, adds 3.48% instructions on zlib for a small
elapsed improvement. Bounding the jobs reduces that cost: the follow-up's
largest instruction increase is 1.86%. Its ripgrep gain repeats, but the small
dense-archive elapsed gain does not. Close differences remain unresolved.

## Larger, reusable archive and code fixtures

`wasm-backlog-corpus.py --prepare` now honors `--case` and accepts `--scale`
for C object counts. The defaults are unchanged. This avoids compiling the
unrequested Rust fixture when preparing a C-only test and grows breadth,
not call-stack depth. The acceptance fixtures use 24 and 32 objects of 2,000
functions each, on either side of the 1 MiB code-validation boundary.

The same runtime oracle checks eager inputs, a single partial object, an
archive-only input, and an eager entry object plus the remaining archive
members. Wild fails the export-only archive with `symbol exported via --export
not found: result`. A retained probe using `--undefined=result` fails because
that spelling is unsupported; the pinned Wasm option parser does not expose
the ELF undefined-root option. Neither failure counts as a performance win.
The conventional eager-entry/archive-tail fixture runs on all three linkers.

On that new fixture, the initial ordinary-release eight-worker screen is
134.821 ms for Bald, 29.165 ms for Wild, and 120.436 ms for LLD22. Parallel
metadata scans bring Bald to 131.712 ms in that screen. The older 52-row LLD
clean sweep therefore cannot be generalized to every workload or build.

## Rejected experiments

Two small parser fast paths were screened and removed, not layered into the
production implementation:

- A checked five-byte signed-LEB shortcut passes its unit/property checks but
  adds 1.23% instructions on ripgrep without an elapsed gain.
- Trying the next consecutive relocation chunk before binary search helps
  generated dense/mostly-dead and large partial objects, but adds about 1.8%
  instructions on ripgrep, whose elapsed medians are also higher. The bounded
  screen was sufficient to reject it; no full correctness campaign was spent
  on this discarded candidate.

The initial unbounded archive scan and both rejected parser patches, their
checks, and their original measurements are preserved with the records.

## Refreshed optimized comparison

The existing native/LTO training and the separate-sized native Wasm training
families were rerun once for the retained changes, including the earlier
borrowed definition-name change. The compiler backend is unchanged. Source
`1ab7abdc` includes the independently merged native-LTO commit `7a834fcd`.
The repository-wide installed PGO profile is not promoted by this experiment.

Eight-worker medians, milliseconds:

| Workload | Previous optimized Bald | New optimized Bald | Wild dev | LLD22 |
| --- | ---: | ---: | ---: | ---: |
| Dense | 21.689 | 19.837 | 11.541 | 31.456 |
| Mostly dead | 19.086 | 16.593 | 10.845 | 50.555 |
| Many small | 13.891 | 13.479 | 13.074 | 23.427 |
| Debug-stripped | 22.696 | 21.774 | 10.746 | 39.025 |
| ripgrep | 72.048 | 67.031 | 27.390 | 99.678 |
| Large eager code | 88.411 | 83.656 | 28.877 | 114.253 |
| Large single partial | 132.826 | 129.660 | 56.235 | 143.293 |
| Large archive tail | 127.832 | 115.863 | 29.265 | 119.146 |

Across the 19-case one/eight-worker screen and seven-case two/default-worker
follow-up, Wild has lower medians on 26 of 52 rows; LLD22 on none. The ten
additional large-fixture rows change those counts to Wild 36/62 and LLD22
1/62. The sole higher Bald median against LLD is the one-worker large archive:
117.321 versus 117.062 ms, a 0.22% difference, not a resolved loss or win.
Wild's large gaps, however, are not close calls.

The default-worker ripgrep median improves from 73.516 to 67.095 ms. Large
archive medians improve from 125.942 to 118.299 ms at two workers and from
128.169 to 118.252 ms at default. Bald output hashes match on all 62 rows;
the largest instruction increase is 2.05%.

A separate 16-sample Bald-only confirmation removes the multi-arm screen's
large apparent startup regressions. For example, tiny at eight workers is
1.043 to 1.050 ms, not the screen's 10% difference. One-worker zlib is
4.207 to 4.203 ms and pulldown-cmark is 16.211 to 15.838 ms. The eight-worker
sparse-archive median is still 2.9% higher in this confirmation; collections
and shared-memory are about 1.5–1.7% higher. These small differences remain
unresolved, not erased by averaging them with the larger wins.

The final optimized executable passes 47 unit tests, the full 180-test LLVM18
suite (nine dependency skips), both 46-test GC suites, and 2,694 malformed
cases with zero failures.

## Profiles and identity

Cycle profiles and phase traces use the same large-archive and ripgrep inputs
outside acceptance timing. In one large-archive Bald trace, input loading and
index construction take about 24 ms, resolution 32 ms, layout 12 ms, names
6 ms, and validation 14 ms. These are diagnostic samples, not benchmark
medians. Selected-member parsing is only part of the problem: symbol lookup,
table growth, ordering and layout also remain material. The ripgrep cycle
profile still puts input parsing first, at roughly 29% of sampled user cycles.
Wild's profiles and source show distributed symbol/layout work; just adding
workers to our initial parse does not make the rest parallel.

Optimized build SHA-256:
`627d34c9301300725cb501fed36ce178f0b8e15e2ce4b944151a4596b69fe7d0`.
Source/toolchain key:
`dc83dac0b48d78878cab66f1659a8bb59cf9c9ebf8bcd02f3ba32911e2756082`.
Retained-profile SHA-256:
`db4b772d0d061af1a2b6abffd38aaedd60dc6f9cde8e145ad0d6058ec9a1464b`.
The previous optimized build is the `6b383392` executable recorded in the
[preceding report](wild-relocations.md).

## Method and correctness

Reuse `bench-wasm-linkers.py` and `wasm_measure`: eight samples per ordinary
screen, sixteen only for targeted confirmation, two independent RSS samples,
alternating arm order, fresh output files, runtime/section preflights, and
separate instruction and elapsed measurements. CPUs 24–31 use the performance
governor during timing and are restored to schedutil afterward. No builds,
tests or profiles overlap acceptance timing. Cross-arm CPU-state carryover
remains a limitation even with the controlled governor.

All successful before/after Bald cases preserve output hashes. The initial
unbounded scan exceeds the existing 3% instruction guard on zlib; the bounded
follow-up passes. Passing that guard is not itself evidence of a speedup.

The parser-storage and validation changes each pass 47 unit tests, 179 LLVM18
integration tests with nine dependency skips, both 46-test GC/type-reference
suites, and the 2,694-case malformed-input campaign. The initial archive scan
passes the expanded 180-test integration suite; the bounded scan also passes
the new archive-order/error test, both GC suites, and all 2,694 malformed
cases. The new regression covers ordinary/thin archives, duplicate providers,
ignored `.rmeta`, first-error ordering and preservation of an existing output.

Massif was used only as an allocation diagnostic. Bald's small-object allocator
uses mmap magazines, so default Massif misses those allocations. Its roughly
35 MiB tracked peak is not the whole process heap; RSS and the independent
benchmark measurements are the appropriate process-memory evidence.

## Records

[Measurements, profiles, checks and rejected patches](wild-routing-records.tar.gz)
include the raw sample arrays, immutable manifests, independent `audit.jq`,
profile identity and retained profile, build/test logs, and symbol-only perf
reports. Raw perf recordings are not included. Archive SHA-256:
`6125b1ae706b48f4565e72e5bcaadda833da002fe0eccc859ece5af91d21759f`.

[Additional large-code inputs](https://github.com/kevinheavey/bald/blob/a785bf7d3112000fecccceb79a2ab2ba9b111aa9/scripts/results/wasm-2026-09-13/wild-routing-inputs.tar.gz) contain the generated
C sources/objects, ordinary and partial archives, and their manifests. Reuse
[the previous input bundle](https://github.com/kevinheavey/bald/blob/a785bf7d3112000fecccceb79a2ab2ba9b111aa9/scripts/results/wasm-2026-09-13/wild-inputs.tar.gz) for the original corpus.
Archive SHA-256:
`ace0dca2453e0e107f6ea6084425c4fef30694a168e9e1d7306de55d282d0630`.
Scratch paths in manifests identify the original runs; the bundles preserve
those directory names relative to `/tmp`. Executables are fingerprinted, not
bundled. This is one host and a bounded native Wasm corpus, not a global
fastest-linker certification.
