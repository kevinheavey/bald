# Select ordinary definitions without a separate variant table

This follows [the name-storage comparison](wild-name-storage.md). Profiles
still show material resolution cost after those changes. Ordinary inputs
previously built a name table for signature-variant detection and another
for final definition selection.

The shared definition-selection loop now also checks that competing function
definitions have equivalent signatures. If it completes without a variant or
a diagnostic, its table is final. Otherwise it discards the provisional table
and runs the existing variant analysis before the same selection loop.
Weak/common ranking and LTO winner precedence stay in that shared loop.

The fallback preserves diagnostic precedence, including a later signature
variant's duplicate error preceding an earlier ordinary duplicate. No warnings
are emitted during the provisional pass. The new integration test checks this
ordering, warning order, existing-output preservation and runtime selection for
wasm32/memory64 and final/partial links. It also passes on the previous binary.
Exceptional inputs may pay for part of an extra pass; this change does not
claim a speedup for conflicting-signature workloads.

## Ordinary-release attribution

Baseline is `e3dfb64b`, before this change. Both binaries use the same ordinary
release profile, without Rust PGO. Eight-worker medians, milliseconds:

| Workload | Before | After | Instruction change |
| --- | ---: | ---: | ---: |
| Dense | 20.794 | 19.844 | -2.9% |
| Mostly dead | 15.703 | 14.882 | -8.8% |
| Many small | 13.835 | 13.454 | -3.0% |
| Debug-stripped | 22.355 | 21.594 | -2.4% |
| pulldown-cmark | 19.317 | 18.832 | -0.9% |
| Large single partial | 116.614 | 114.377 | -2.3% |
| Large archive tail | 114.768 | 112.714 | -2.5% |

All 28 screened conditions use fewer instructions and preserve identical
output hashes; 21 have lower elapsed medians. Ripgrep is essentially unchanged
(72.864 versus 73.104 ms at eight workers). RSS is also essentially unchanged.

The initial eight-worker sparse-archive median rises 5.8%, but a 16-sample
confirmation improves from 5.659 to 5.492 ms. Zlib's confirmed median remains
2.2% higher (5.987 to 6.121 ms), while 9 of its 16 paired samples improve and
the median paired difference is -0.175 ms. Paired variation is about 0.788 ms
standard deviation. The timing result establishes neither a zlib speedup nor
a reliable regression. No 128-sample campaign was used.

The existing runner alternates arm order with eight samples per metric,
separate counters/time/RSS, two RSS samples, fresh outputs, runtime checks and
input/binary fingerprints. CPUs 24–31 use the performance governor during
measurement and are restored to schedutil afterward. Builds and tests do not
overlap timing. The independent audit verifies sample counts, recomputes
medians, checks counter coverage and compares output hashes.

The preceding report's optimized Bald/Wild/LLD comparison remains tied to
`e3dfb64b`. This follow-up is a source-change attribution screen; it does not
relabel that earlier optimized executable or establish comprehensive leadership.

## Records

Validation passes: 51 unit tests, 181 integration tests with nine dependency
skips, 46 GC/type-reference tests per memory width, and 2,694 malformed cases
with zero failures. The focused signature/diagnostic tests also pass.

[Raw measurements and checks](wild-definition-selection-records.tar.gz)
retain manifests, samples, logs, the patch and audit under the original scratch
directory name `bald-wasm-fused-definitions.I2cx4K`. Acceptance inputs are the
unchanged [ordinary corpus](https://github.com/kevinheavey/bald/blob/fc16800948cddf8e9fa167b141d95cf937d56dd5/scripts/results/wasm-2026-09-13/wild-inputs.tar.gz) and
[large-code corpus](https://github.com/kevinheavey/bald/blob/fc16800948cddf8e9fa167b141d95cf937d56dd5/scripts/results/wasm-2026-09-13/wild-routing-inputs.tar.gz).
