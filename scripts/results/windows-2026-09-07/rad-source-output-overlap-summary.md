# RAD source-inspired Windows output and symbol experiments

Source review used RAD v0.9.28-alpha, commit
[`bf7e2f7655e43bd09b4589924e5f5cf83a673aa3`](https://github.com/EpicGames/raddebugger/blob/bf7e2f7655e43bd09b4589924e5f5cf83a673aa3/src/linker/lnk.c#L6523). Its linker starts executable
output before debug generation, retains a global symbol table, and tracks
per-library search cursors. These are architectural references, not evidence
that the same implementation choices improve Bald.

## Executable output overlap

The Windows PE driver schedules the completed image write in the existing
Rayon pool while the calling thread builds the PDB. The image stays immutable.
The concurrent writer creates a fresh file, so an existing image cannot be
overwritten while PDB generation still reads it as
an input mapping. Rollback restores any displaced predecessor.
The scope joins both operations before returning or unwinding, so rollback
cannot race an outstanding writer. PDB errors retain precedence over image
write errors. Conventional EXE/DLL plus PDB filenames and multiple workers
select overlap; unusual names, alternate data streams, single-worker links
and other hosts retain serialized output. Images over 256 MiB also retain the
existing late-write path: unrestricted overlap was slower on Chromium. This
is a conservative cutoff between tested moderate images (up to 141 MiB) and
the 451 MiB Chromium DLL, not a precisely tuned crossover point.
No additional global pool is created.

Regressions check actual overlap, join-before-error, single-worker completion,
cleanup with and without previous artifacts when either native output is
blocked by an existing directory, and preservation of a live mapping of the
previous image through replacement and rollback.
The original in-memory and PDB-only writer APIs remain available.

## Final bounded-candidate confirmation

Baseline is `4728c3dc`. The final tool adds only the 256 MiB cutoff to the
fresh-output implementation. One warmup pair and four AB/BA pairs per app
use the same native harness and all-sample reporting described below.

| Application | Baseline median | Final median | Median gain | Mean gain |
| --- | ---: | ---: | ---: | ---: |
| blender | 2.119085 s | 2.119302 s | -0.01% | -0.19% |
| clang | 1.226732 s | 1.221780 s | 0.40% | 0.41% |
| lld | 0.756931 s | 0.738725 s | 2.41% | 2.02% |

All 30 outputs passed fresh native runtime and debugger validation and audited
reclamation. All 12 measured PDB pairs are byte-identical. Clang wins all four
pairs and LLD wins three; Blender splits two wins/two losses and is effectively
flat. Earlier Blender gains are therefore not a confirmed final-tool speedup.
These measurements are not pooled with the earlier uncapped tool. No new
RAD score or large margin is claimed.

## Moderate-image comparisons before adding the size cutoff

Baseline is `4728c3dc`. Each application/condition has one warmup pair and
four measured AB/BA pairs. Full-process elapsed time includes output completion;
builds, hashes, quiet-host checks and validation are outside the timer. Inputs,
source inventory and immutable tool identities are checked. These are Bald-only
development diagnostics with as-is OS caches, not updated RAD scores.
Positive gains mean less time; negative gains mean more time.

### Fresh outputs

| Application | Baseline median | Candidate median | Median gain | Mean gain |
| --- | ---: | ---: | ---: | ---: |
| blender | 2.136558 s | 2.103592 s | 1.54% | 1.82% |
| clang | 1.235731 s | 1.223838 s | 0.96% | 0.99% |
| lld | 0.758551 s | 0.749939 s | 1.14% | 1.43% |
| ripgrep | 0.110327 s | 0.110749 s | -0.38% | -0.10% |
| godot | 1.088578 s | 1.083595 s | 0.46% | 0.33% |
| sqlite | 0.042672 s | 0.042538 s | 0.31% | 0.60% |

### Existing-output relinks

| Application | Baseline median | Candidate median | Median gain | Mean gain |
| --- | ---: | ---: | ---: | ---: |
| blender | 2.159635 s | 2.132068 s | 1.28% | 2.01% |
| lld | 0.785492 s | 0.768779 s | 2.13% | 2.55% |

Blender and LLD improve in both output conditions; LLD wins all eight measured
pairs across the two conditions. Ripgrep is effectively flat (mean 0.10% slower,
median 0.38% slower in four pairs). Godot and SQLite show small changes that
should not be treated as established speedups. All 80 outputs passed fresh
native runtime and live debugger validation. All 32 measured PDB pairs are
byte-identical. No measured samples are trimmed. Existing outputs are rehashed
before replacement; final outputs are rehashed before audited reclamation.

## Chromium overlap was not promoted

The first correctness screen completed in 78.549674 s, including a 56.183218 s
archive extraction stall before image output starts. It passed native runtime
and debugger checks; the stall did not recur in the following checks.

| Order | Baseline | Uncapped overlap |
| --- | ---: | ---: |
| baseline, candidate | 18.112209 s | 19.384428 s |
| candidate, baseline | 16.623654 s | 17.823760 s |
| baseline, candidate (extended check) | 15.842881 s | 17.486076 s |

These are as-is-cache sanity checks, not competitive scores. PDB writing and
time outside the phase timer both varied, so the exact cause is unresolved.
They do not support enabling overlap for Chromium-sized images.

The extended check's next candidate completed in 18.826043 s, but its final
baseline failed while writing the PDB with Windows error 112 (insufficient
disk space). That incomplete pair is not scored. Its three successful links
were freshly executed/debugged, independently rehashed and reclaimed with an
audit. The failed baseline and all logs remain recorded. Subsequent checks
limit retained outputs to fit the available space.

The final bounded tool's Chromium sanity pair completed in 16.502705 s for
baseline and 15.313135 s for the candidate. Both passed fresh runtime/debugger
validation; all six artifacts were independently rehashed before audited
reclamation. The candidate trace confirms there is no `pe-image-write-wait`
and image output remains in the late `pe-write` phase. This one pair validates
the fallback, not a claimed Chromium speedup.

## Symbol-table experiments

The first prototype retained ordered ICF candidates beside each GC binding.
It preserved the distinct definition rules, including later surviving section
candidates and an earlier absolute definition. The shared map eliminated the
second symbol scan/build but increased retained entry size and lookup work.
Four paired Blender trials changed median 2.110432 -> 2.119206 s and mean
2.126578 -> 2.106803 s; Clang median 1.215936 -> 1.218910 s and mean
1.217103 -> 1.221727 s. This mixed result did not justify promotion.

A second prototype transforms the shared table to compact ICF targets once
GC has finished, retaining cached hashes instead of re-hashing/re-bucketing
all names. Four pairs changed Blender median 2.121710 -> 2.104633 s and mean
2.117373 -> 2.099990 s; Clang median 1.219934 -> 1.215150 s and mean
1.222016 -> 1.216736 s. Blender split two wins/two losses, and Clang won
three pairs. These small, unconfirmed gains were not enough to promote the
larger rewrite; both prototypes remain unpromoted.

## Archive cursor diagnostic

For each newly added Blender library that invalidated extraction, a private
probe recorded the earliest formerly missing lookup that gained a provider,
measured in prior member-load callbacks:

| Unchanged prefix | Previous member loads |
| ---: | ---: |
| 0 | 10084 |
| 93 | 10144 |
| 10141 | 10153 |
| 35 | 10154 |
| 1 | 10385 |
| 8 | 10412 |
| 4590 | 10667 |

Five of seven invalidations occur in the first 93 callbacks. A simple cursor
continuation is unsafe: new providers can change earlier selection order,
fallback activation and later duplicate diagnostics. A prefix replay design
would have to reconsider most of the traversal on those passes. The prefix
counts total 20.65% of prior load callbacks; this is not a time-saving estimate.
A larger persistent resolver needs dependency invalidation and ordered replay,
not just resuming previously unresolved names. The instrumentation is removed.

Raw reports, immutable tools and failed experiments stay private. No compiled
Windows workload artifacts leave Windows. Successful diagnostic outputs are
freshly executed/debugged, independently rehashed, and reclaimed with an audit.

## Validation scope

The uncapped fresh-output source passed the Linux and native Windows PE integration suites
(89/91 reported cases respectively, including six/seven explicit skips for
unavailable cross-architecture or GNU-toolchain prerequisites). Output/link
unit tests passed on both hosts, including the Windows mapped-artifact test.
Clippy and formatting passed on both hosts. After adding the size cutoff,
output/link unit tests, output transaction tests, the PE options/debug suite,
Clippy and formatting passed again on both hosts. Application comparisons use native
x64 runtime and live debugger checks, independently of those suite skips.

The initial output-overlap prototype used the old reusable output inode policy
and was not shipped.
Final review changed concurrent output to a fresh inode so input aliases remain
immutable and predecessor restoration survives PDB errors. Fresh-output measurements are reported separately rather than pooled with
the earlier reusable-inode tool. A later 256 MiB cutoff preserves this path
for all six moderate applications; its confirmation is reported separately.

Two earlier aborted moderate-app harness starts contain no measured links; their validated
warmup artifacts are independently rehashed before audited reclamation.

## Retained identities

- Final bounded build/screen: `runs/20260907-142210-987733`.
- Final bounded fresh-output pairs: `pairs/20260907-142341-464908`.
- Uncapped fresh-output build/screen: `runs/20260907-133418-854773`.
- Uncapped fresh-output pairs: `pairs/20260907-134507-019390`.
- Uncapped existing-output pairs: `pairs/20260907-134130-917141`.
- First shared-table pairs: `pairs/20260907-131441-708346`.
- Compacted shared-table pairs: `pairs/20260907-132126-604996`.
- Archive prefix probe: `runs/20260907-131922-491574`.
- Final Chromium fallback: `D:\bald-workloads\perf-validation\rad-output-overlap-chromium-capped`.
- Uncapped Chromium checks are beside it under `rad-output-overlap-chromium`,
  `rad-output-overlap-chromium-recheck`, `rad-output-overlap-chromium-reverse`
  and `rad-output-overlap-chromium-confirm`.

The relative run/pair paths are under `D:\bald-workloads\.bald-iteration` on the
Windows host. Private local source patches and reports are in
`/tmp/bald-rad-lessons`; the actual native tools and compiled workloads remain
on Windows.

Tool SHA-256 identities:

- Baseline: `eb7c5fc69d963900a3188284c3f89c0ccc16420bfa85ce18e4d4dfce1981b3c2`.
- Uncapped fresh-output: `6dbac1c5eae84a23e38d504310cc25b44dcb35eecc62f7437654ba2e4ed7d796`.
- Final bounded tool: `9d4f5f9e095e0a8a063f18c0a5181aca28e93f99c9ec21d55a3cbb26de741ffd`.
