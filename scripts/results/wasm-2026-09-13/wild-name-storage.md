# Name storage and ordered entity lookup

This follows [the parser/scheduling comparison](wild-routing.md). Bald still
does not lead comprehensively: Wild has substantially lower latency on the
large code-heavy inputs.

## Changes

The measured source includes `e8317d87` through `4b86ce96` and the borrowed
debug/COMDAT-name change:

- Avoid comparing a definition's signature with itself after resolution.
- Visit dense live marks in output order, avoiding a separate sort.
- Intern native archive names from retained input bytes and flatten ordered
  provider lists, preserving archive/member selection order.
- Share retained symbol/import names. On 64-bit hosts, symbols shrink from
  56 to 48 bytes and imports from 56 to 40 bytes.
- Index output names by laid-out entity IDs, preserving aliases, holes,
  explicit debug overrides and canonical serialization order.
- Borrow debug and COMDAT names from validated input bytes; COMDAT records
  shrink from 48 to 40 bytes. Selection and partial links share those names.

The final change's ordinary-release attribution screen saves about 10% of
instructions on COMDAT links. Large partial links fall from 119.471 to
114.859 ms at one worker and from 121.009 to 117.015 ms at eight workers,
with about 2.45% fewer instructions and roughly 3–4 MiB lower peak RSS.
The archive-tail control is essentially unchanged. The largest instruction
increase among the 20 rows is 0.47%. Every before/after output hash matches.
An eight-worker zlib median about 3% higher repeats in a separate 16-sample
ordinary-release confirmation; that limitation is retained in the records.

## Refreshed optimized comparison

The PGO build retrains the existing native/LTO corpus and the same separate-sized
native Wasm families used in the preceding report. Ripgrep and pulldown-cmark
are not training inputs. The existing retention helper preserves unchanged
function records. This experiment does not promote the repository-wide profile.

Eight-worker medians, milliseconds:

| Workload | Previous optimized Bald | New optimized Bald | Wild dev | LLD22 |
| --- | ---: | ---: | ---: | ---: |
| Dense | 19.994 | 18.694 | 11.322 | 31.890 |
| Mostly dead | 16.120 | 14.696 | 10.803 | 50.718 |
| Many small | 13.426 | 12.309 | 13.122 | 22.896 |
| Debug-stripped | 21.302 | 18.905 | 11.040 | 38.629 |
| COMDAT | 4.052 | 3.617 | 4.809 | 12.486 |
| pulldown-cmark | 18.464 | 16.803 | 11.359 | 35.253 |
| ripgrep | 66.796 | 63.172 | 26.840 | 99.977 |
| Large eager code | 83.218 | 70.268 | 31.660 | 114.822 |
| Large single partial | 128.590 | 109.916 | 55.687 | 143.938 |
| Large archive tail | 116.257 | 102.209 | 28.740 | 120.445 |

The 62-condition screen has lower Bald medians than the previous optimized
build in 44 conditions and than LLD in all 62. Wild has lower medians in 33
of the 60 conditions it completes. Its existing export-only archive failures
are recorded separately and do not count as speed wins. These counts describe
screen medians, not independently established statistical victories.

A 12-condition, 16-sample Bald-only confirmation removes the larger apparent
small-link regressions. Zlib improves from 4.222 to 4.108 ms at one worker and
5.988 to 5.940 ms at eight. Tiny links remain about 15–19 microseconds slower
(1.4–1.8%); other confirmed controls are within about 0.7%. The 16 MiB data
control's roughly 2% higher eight-worker median was not separately confirmed.
It remains slightly slower than Wild.

All 62 primary rows preserve output hashes, with complete instruction counters;
the largest instruction increase is 0.40%. Measurements reuse the existing
runner: alternating arm order, eight samples per metric, two RSS samples,
fresh outputs, runtime/structure preflights, CPUs 24–31 under the performance
governor, restored to schedutil afterward. Builds, tests and profiles do not
overlap acceptance timing. Cross-arm CPU-state effects remain a limitation.

## Correctness and remaining work

The ordinary release passes 51 unit tests, 180 integration tests with nine
dependency skips, 46 GC tests per memory width, and 2,694 malformed cases.
The refreshed optimized executable also passes the integration, both GC and
malformed-input suites with the same counts.
The new parser regression checks borrowed UTF-8 names and duplicate-name errors.
Its initial assertion inspected only the outer error context; the corrected
assertion checks the diagnostic chain. Production diagnostics are unchanged.

Diagnostic traces, outside acceptance timing, put resolution at 25.25 ms for
ripgrep and 29.47 ms for the large archive tail. Ripgrep parsing accounts for
about 26% of sampled user cycles. Definition-table construction and growth
remain visible, as do function validation and layout. The next experiment is
to avoid the separate signature-variant definition pass on ordinary inputs.
That [follow-up experiment](wild-definition-selection.md) now has its own
ordinary-release measurements and correctness record.

## Identity and records

- Optimized binary SHA-256:
  `1d3d439008410d5db0e0f2c5857c1e6f831b03ef900cf9ee187096f53516c4c1`.
- Source/toolchain key:
  `c30a146b9d9b4738d533dabf3f4c0c1a1fd98fb5507cf6f693769408c87a63ec`.
- Retained profile SHA-256:
  `d249175ae6ef0cb8d0c30f77cd25ae9ce2dde5d01e949fadb16450902ddc130a`.

[Raw measurements and validation records](wild-name-storage-records.tar.gz)
include manifests, sample arrays, independent audit, build/training identities,
the retained profile, logs and symbol-only cycle reports. Raw sampled stacks
and executables remain local. Acceptance inputs are unchanged from the
preceding [input bundle](https://github.com/kevinheavey/bald/blob/a785bf7d3112000fecccceb79a2ab2ba9b111aa9/scripts/results/wasm-2026-09-13/wild-inputs.tar.gz) and
[large-code bundle](https://github.com/kevinheavey/bald/blob/a785bf7d3112000fecccceb79a2ab2ba9b111aa9/scripts/results/wasm-2026-09-13/wild-routing-inputs.tar.gz). Scratch manifest paths identify
the original runs under `/tmp/bald-wasm-compact-pgo.O1DbzO` and
`/tmp/bald-wasm-borrowed-metadata.pvdS0V`.
