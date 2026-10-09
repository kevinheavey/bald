# Flat object-owned relocation storage

Following [definition selection](wild-definition-selection.md), each parsed
object now owns one relocation array. Function, data, global and custom chunks
hold ranges into it, avoiding a separate allocation for each nonempty chunk
and shrinking each chunk record by eight bytes. Ordinary relocation sections
append directly to the final array. Discontiguous revisits use a run-based
fallback which preserves original within-chunk ordering, including diagnostic
precedence. Field bounds, symbol checks and overlap validation remain enabled.

Wild's pinned source uses flat code relocations and function ranges. This change
applies that general storage approach to Bald's existing parser and all chunk
kinds; no Wild implementation was copied.

## Ordinary-release attribution

Baseline is `e689e0f0`. Both arms use ordinary release builds without Rust PGO.
Eight-worker medians (elapsed milliseconds, RSS MiB):

| Workload | Before | After | Instructions | RSS before → after |
| --- | ---: | ---: | ---: | ---: |
| dense | 20.500 | 19.816 | +0.2% | 16.1 → 15.7 |
| mostly-dead | 14.704 | 13.774 | -2.9% | 23.2 → 21.7 |
| rust-ripgrep | 73.739 | 71.270 | +1.2% | 110.0 → 103.7 |
| large-code-partial | 113.273 | 108.139 | +0.2% | 70.1 → 66.0 |
| large-code-archive-tail | 112.031 | 107.949 | +0.2% | 78.0 → 76.1 |

24 of 28 screened conditions have lower elapsed medians. Mostly-dead inputs
improve 6–9% across one/eight workers, ripgrep about 3%, and large partial/archive
links save roughly 4–5 ms at eight workers. Instruction counts are not uniformly
lower: ripgrep rises about 1.2% while using several MiB less memory.

The first prototype staged a chunk index beside every relocation, then sorted
and copied the array. That regressed ripgrep time and memory and was rejected.
The accepted version avoids those staging costs on ordinary inputs. Both
versions' measurements are retained. A sparse-archive eight-worker slowdown in
the initial accepted screen disappears in a targeted 16-sample recheck:
5.715 → 5.575 ms. Tiny links remain effectively unchanged.

The unchanged runner alternates arm order, uses eight samples per metric and
two RSS samples, and records runtime checks, counters, fingerprints and output
hashes. CPUs 24–31 are pinned to performance during timing and restored to
schedutil afterward; tests/builds do not overlap measurements. The audit passes
and all outputs match the baseline byte for byte. This is source attribution,
not a refreshed optimized comparison against Wild or a claim of leadership.

Validation: 51 unit tests, 181 integration tests with nine dependency skips,
46 GC/type-reference tests per memory width, and 2,694 malformed cases with
zero failures. Existing parser tests cover unordered/interleaved relocation
groups, bad offsets and overlapping fields.

[Raw records](wild-flat-relocations-records.tar.gz) retain measurements,
manifests, logs, both patches and the audit under the scratch directory name
`bald-wasm-flat-relocs.wc1IJU`. Acceptance inputs remain the
[ordinary corpus](https://github.com/kevinheavey/bald/blob/fc16800948cddf8e9fa167b141d95cf937d56dd5/scripts/results/wasm-2026-09-13/wild-inputs.tar.gz) and [large corpus](https://github.com/kevinheavey/bald/blob/fc16800948cddf8e9fa167b141d95cf937d56dd5/scripts/results/wasm-2026-09-13/wild-routing-inputs.tar.gz).
