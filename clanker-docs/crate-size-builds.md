# Crate size and build times

`scripts/check-crate-size.py` caps every first-party crate at 1,000 lines of
`src/**/*.rs`. These experiments ask whether bigger crates would build
faster. The tools and how to rerun them are in `scripts/README.md`
("Crate-size build experiments").

Merge modes:

- **absorb-only** folds a crate into its only dependent (normal and build
  edges) while the merged crate stays under the limit. It adds no
  dependency anywhere; it only removes per-crate overhead.
- **greedy** also folds crates with several dependents into the smallest
  one, so the other dependents wait on a bigger crate.

Measures: a clean `cargo build --workspace` (dev), then
`cargo build --release -p bald` (ThinLTO, one codegen unit) in the same
target directory; and, warm, the rebuild of `bald` and of the edited
crate's tests (`cargo test -p <owner> --no-run`) after appending a function
to one crate. The four edited crates are chosen by how many crates depend
on them: `bald-input-name`, `bald-elf-x86-64`, `bald-elf-replace-spaced`
and `bald-lto-common-order`.

## 2026-12-19, main at 125d7b8202, 7950X3D (32 threads)

1,586 crates; 95 cannot be moved by the tool. Medians of three runs,
repeats within 1.5 s (clean) and 0.3 s (incremental). The baseline's first
clean round overlapped a large deletion and is left out.

| Tree | Crates | Clean dev | Clean release | Rebuild `bald` after edit | Owner test rebuild |
|---|---|---|---|---|---|
| base | 1,586 | 64.8 s | 84.2 s | 7.5–15.8 s | 0.8–2.5 s |
| absorb-only 1,500 | 1,258 | −5% | −3% | −8% to −15% | −26% to +18% |
| absorb-only 2,000 | 1,186 | −6% | −4% | −7% to −17% | −28% to +14% |
| absorb-only 3,000 | 1,123 | −7% | −6% | −8% to −20% | −34% to +12% |
| absorb-only 5,000 | 1,080 | −8% | −8.5% | −9% to −21% | −33% to +12% |
| absorb-only 10,000 | 1,024 | −10% | −12% | −9% to −22% | −39% to +10% |
| greedy 2,000 | 599 | +4% | +1% | −15% to +16% | −39% to +397% |

- Under absorb-only every step up in the limit was faster, on every
  measure, through 10,000. The largest gains are rebuilds after editing a
  widely used crate (`bald-input-name`, 1,014 dependents: 15.8 s to 12.3 s).
- The one slower test rebuild is `bald-lto-common-order`, absorbed into
  `bald-lto-symbols`, whose tests then rebuild with it (+0.3–0.45 s).
- Greedy loses: more crates wait on merged crates, and test rebuilds of
  crates that absorbed many others reach 5x.

Higher limits, a second campaign the same day with base and 10,000 rerun
for pairing (both reproduced the first campaign within a point):

| Tree | Crates | Largest crate | Clean dev | Clean release | Rebuild `bald` after edit | Owner test rebuild |
|---|---|---|---|---|---|---|
| base | 1,586 | 1,000 | 64.6 s | 83.9 s | 7.5–15.7 s | 0.8–2.5 s |
| absorb-only 10,000 | 1,024 | 10k | −10% | −11.5% | −8% to −22% | −39% to +12% |
| absorb-only 20,000 | 989 | 20k | −11% | −2% | −7% to −24% | −39% to +10% |
| absorb-only 50,000 | 916 | 50k | −11% | +77% | −21% to +15% | −46% to +6% |
| absorb-only, no limit | 823 | 138k | +26% | +210% | −6% to +57% | −53% to +6% |

- Release is best at 10,000 and turns between 10,000 and 20,000: the
  `*-frontend` crates grow to 20k–138k lines, and with one codegen unit
  each compiles on one thread on the critical path. Dev builds (many
  codegen units) stay ahead through 50,000.
- Rebuilds after editing a crate that lands inside a big merged crate get
  slower from 50,000 (`bald-elf-replace-spaced`: +15% at 50,000, +57% with
  no limit), since the whole merged crate recompiles.
- No edit site's owner absorbed hundreds of crates here, so the test
  rebuild column does not show the no-limit test blowup seen in November.
- On this graph a 10,000-line limit with absorb-only merging is the best
  point measured: −10% clean dev, −11.5% clean release, −8% to −22% on
  rebuilds after an edit.

## 2026-11-26, main at 16eccb6de5, 96-core host

1,249 crates, same method. Absorb-only gave −3% to −9% on clean dev builds
up to 5,000. Release was flat to 2,000 but +40% from 3,000: absorbing
`bald-elf-archive-prepare` (24.5 s in release) into `bald-elf-prepare`
(32 s) serialized two compiles that had overlapped, and the ThinLTO step
grew from 31 s to 45 s. With no limit, clean dev was +164% and release
+462%, because one 202k-line crate sat on everyone's critical path. A
line-weighted schedule simulation failed to predict that cliff; per-crate
compile times vary too much. The recommendation then was to plan merges
from a `cargo build --timings` profile, not from line counts.

## Reading the two runs together

Merging only helps by removing per-crate overhead, and it hurts only when it
puts two large compiles that used to run in parallel onto one path. Whether
a given limit does that depends on the crate graph, not on the limit: the
3,000 cliff of November does not occur on the December graph. A limit is a
proxy; a merge that keeps an expensive crate off the critical path is the
real condition.
