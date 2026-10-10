# Script and COMMON correctness fixes, 2026-10-11

Baseline: `ee4ec15f3feb117dbdab4763c2ca3d8b7dcf458a` (the preceding round).
Plain release control: `/tmp/bald-next/before`, SHA256
`9b24ef8b438938fec380792b66e8575d359693d8d343c2c36eaee3049002b899`.
Candidate built with `scripts/build-release.sh -p bald`, SHA256
`4f26720fcc3eac679d84e1378459a6c71beeba26362f822cf192ba2fafb31fb8`.

## Confirmed bugs

1. Script object-symbol lookup used raw `st_shndx`, including `SHN_XINDEX`,
   rather than the extended section index. With more than 65,000 input sections,
   a successful partial link associated an alias with an unrelated section. A
   GNU ld final consumer produced a crashing executable. Lookup and convergence
   refresh now use the real input section. The regression exercises direct
   links and both GNU/Bald partial producers and final consumers.
2. Script expressions rejected allocated COMMON symbols as undefined. The
   script environment now includes only COMMON names actually referenced, with
   values and section associations that track COMMON-block placement. Covers
   INSERT, replacing scripts, custom output sections, and `-r -d` scripts.
3. Replacing scripts rebased COMMON offsets in both provisional binning and
   final layout. For example, a one-byte prefix could put an 8-byte COMMON beyond
   its section's allocated storage. Replacing scripts now retain block-relative
   offsets until layout settles. Convergence also checks COMMON-block placement;
   forced-allocation partial links rebase once before output planning.
4. `-r -d` allocated COMMON storage but emitted `SHN_COMMON` symbols anyway,
   allowing a subsequent link to allocate them again. Allocated symbols now
   name their real output section and offset; ordinary tentative COMMON output
   retains its existing representation.

Eight regression tests fail on the saved control and pass with the fix. They
compare GNU ld behavior and execute outputs, with section-index checks where
needed. See `regressions-before.log.gz` and `integration.log.gz`.

## Search and validation

Four semantic suites ran for 120 seconds each against the saved control, seed
10112026, and completed without additional findings:

| Suite | Completed cases |
|---|---:|
| SECTIONS layout | 1,236 |
| MEMORY/LMA, byte-identical GNU binary images | 2,163 |
| Symbol options | 2,869 |
| Resolution, including GC and partial links | 961 |
| Total | 7,229 |

A further 200 randomized COMMON layouts against the fixed release (seed
10112027; 102 final and 98 forced-allocation partial links) matched GNU ld symbol
values and runtime reads. Partial objects were consumed by both GNU ld and Bald.
`reproduce-common.py` regenerates these cases. These are semantic tests, not
merely crash checks. The four bugs came from targeted inspection and probes;
the broader suites did not uncover a larger batch.

75 integration tests passed across `elf_linker_script_semantics`,
`elf_relocatable`, and `elf_symbols_versions`, plus the changed crates' unit/doc
checks. Workspace Clippy with warnings denied, formatting, crate-size (599
first-party crates), wildcard-import, and diff checks passed. This round did
not rerun the entire workspace test suite; the previous round's full run is
recorded in its audit.

## Performance

Performance results below compare the two plain release artifacts above. All
compiler, test, and search processes finished before the recorded measurements.
The initial gate run overlapped verification and was discarded; only the
subsequent isolated run is retained.

The standard seven-workload instruction-count gate passed. Paired wall timings
and additional instruction counts are in `timings.json`, with opened-input
identities in `inputs.json`. `reproduce-perf.py CONTROL [CANDIDATE]` reruns the
same measurements, requiring the existing machine-local 500-object corpus
recorded by `target/earlier-bug-perf/manifest.json` and `target/bug-batch-2x`.

Measurements use one Rayon worker and `--no-fork` for Callgrind, default fork
for wall time, disabled link cache, warm inputs, fresh ext4 outputs, four warmup
pairs, and balanced AB/BA ordering. Small workloads use 1,000 balanced rounds;
larger workloads use 240. Both binaries' timed outputs must have identical
SHA256 hashes, and input/binary identities must remain unchanged. The corrected
paths on which the control failed or produced wrong output are tested for
correctness separately. Timing a failed or incorrect baseline would not be a
valid performance comparison.

Wall confidence intervals are paired-log-ratio Student-t 95% intervals,
conditional on these artifacts, inputs, and host. They do not establish a
speedup across machines or on the full linker scorecard.

Standard gate results (`perf-gate.log.gz`; tolerance +1.50%):

| Workload | Control instructions | Candidate instructions |
|---|---:|---:|
| w1 | 49,270,505 | 49,268,646 |
| w5 | 53,456,227 | 53,454,179 |
| w6 | 462,224,169 | 462,221,872 |
| w8 | 577,559,386 | 577,558,904 |
| w10 | 658,676,688 | 658,687,011 |
| musl | 5,266,878 | 5,264,453 |
| w6 null incremental | 2,474,713 | 2,474,021 |

Initial timing attempts completed no workloads and were interrupted because
scanning this host's large process table before every sample dominated harness
overhead. Their partial logs are excluded. The recorded run checks for competing
compilers/searches before every workload and instruction measurement, every 64
idle-check calls during sampling, and at completion. No other heavy work ran
concurrently. The timed exec boundary and sample counts are unchanged.

Completed timing results (before/after ratio; values above 1 favor the candidate):

| Workload | Instruction delta | Ratio [95% CI] |
|---|---:|---:|
| defsym-numeric-1000-small | -0.0615% | 1.0019 [0.9981, 1.0057] |
| defsym-alias-1000-small | -0.4551% | 1.0019 [0.9982, 1.0057] |
| elf | +0.0003% | 1.0082 [1.0004, 1.0160] |
| elf-include | -0.0015% | 1.0082 [1.0001, 1.0164] |
| defsym-single | -0.0002% | 1.0034 [0.9949, 1.0119] |
| defsym-numeric-1000 | -0.0003% | 0.9993 [0.9902, 1.0084] |
| defsym-alias-1000 | +0.0009% | 0.9976 [0.9931, 1.0021] |
| partial-script | -0.0336% | 1.0102 [0.9908, 1.0300] |
| common-insert-small | -0.1311% | 1.0068 [1.0036, 1.0100] |
| common-replace-small | -0.1696% | 1.0042 [1.0007, 1.0077] |

All ten workloads exclude slowdowns greater than 1% at the per-workload
95% confidence level on this host. The initial 240-round large-link
1,000-alias interval was too wide for that conclusion; it is retained in
`timings.json`. A fixed, independent 1,000-round repeat established parity
(`confirmation-timings.json`). The table uses that confirmation for this
one workload. Intervals are conditional per-workload results, not a joint
95% guarantee across all workloads. All timed output pairs were identical.
