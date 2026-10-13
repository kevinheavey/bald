# Main allocation isolation

Baseline: current main 76e239391. Candidate: 3c4117f78, just dropless same-layout
indexed-result collection reuse and wide ordinary output reservation. No ordinal
header change, no rejected packing order or forced-inline prototypes. Both use
ordinary release builds, same PIE and ThinLTO settings/toolchains.

The preceding independent ordinal comparison qualified a wide-case gain but
left the dense archive inconclusive; see the ordinal-allocation experiment branch
0a11f353b. It does not establish this current-main source contrast.

Plans fixed before measurement: independent 48-preparation qualification with
27,648 links, and an 18-preparation full corpus study with 20,736 links across
16 workloads at one/four workers, including relative-path cases. Four and 64
simultaneous source/control contrasts, respectively. Worst same-source confidence
interval bias corrects source bounds; gain/loss requires a 1% practical margin.
Inconclusive does not establish equivalence/noninferiority. Technical interference
excludes whole cohort; no valid statistical retry, pooling or sample trimming.

Space-constrained storage uses verified lossless gzip archives. All primaries
expand to independent ordinary files on the same tmpfs before timing. Each
source's buddy is hardlinked identically across its arms. Decompression and
verification are outside link clocks but inside whole-campaign quota guards.
Generated release cache executables are reclaimed only after archive SHA checks.
The benchmark source code, build modes and linker outputs are unchanged by this
archival operation.

Results and functionality checks will be appended when complete.

## Completed results

Qualification: all 27,648 links verified; broad study: all 20,736 links verified
across 32 cells. Both have zero quota delta in each block and across their
complete campaigns, including preparation. A staging failure before any timing
samples is preserved separately. Reclaimed generated development CLI files have
a path/SHA manifest; measured release images are preserved losslessly.

| Qualification case | Main/candidate point | Simultaneous interval | Bias-corrected interval | Verdict |
| --- | ---: | --- | --- | --- |
| Dense archive, one worker | 1.015689 | [0.998843, 1.032819] | [0.984367, 1.048008] | Inconclusive |
| 12,288 custom sections, one worker | 1.050763 | [1.039625, 1.062020] | [1.024558, 1.077639] | Qualified gain |

Worst qualification control bias: 1.014706. Wide-case elapsed reduction 4.8311%;
corrected lower bound exceeds the predeclared 1% margin. Dense point reduction
1.5447% is **not a qualified win**.

All 32 broad cells remain inconclusive after 64 simultaneous comparisons and
worst control bias 1.152828. No qualified regression; no uncorrected simultaneous
source upper bound below .99 either. These bounds cannot establish 1%
noninferiority. Broad dense-archive point .973355 leans slower despite the
independent qualification leaning faster; selecting the favorable cohort would
not resolve it. Chain-201 one-worker point .970012 remains uncertain too.
Every cell/control/preparation and raw sample is archived. No pooling, trimming
or valid statistical retry.

Comparing to the other baseline copy moves smallest-link four-worker point
.965872 to .996200 and shared-library one-worker point .967905 to 1.004492.
These arithmetic diagnostics are not new qualifications and do not prove other
slow points are noise.

## Mechanism diagnostics

Fixed 120 native paired rounds on four cases: 960 verified links, zero quota
delta, both source pairs on the same tmpfs. Main-process CPU counters exclude
untimed cleanup. Instruction counts use three paired Callgrind repetitions.

| Case | Instructions before/candidate | Reduction | Native total CPU median ms before/candidate | Minor faults before/candidate |
| --- | --- | ---: | --- | --- |
| Dense archive | 20,313,504 / 20,232,120 | 0.4006% | 7.2215 / 6.8955 | 843 / 831 |
| Chain-201 | 4,479,653 / 4,474,293 | 0.1197% | 5.1025 / 5.0155 | 499 / 498 |
| Chain-9 | 987,243 / 986,908 | 0.0339% | 3.2450 / 3.0425 | 414 / 414 |
| Shared-library-400 | 7,846,061 / 7,826,471 | 0.2497% | 6.9665 / 6.3655 | 618 / 617 |

Native libc uses AVX-512 while Valgrind selects different library implementations.
Instruction/CPU diagnostics do not qualify native latency wins. CPU totals sum
user+system per process before taking the median, not separate component medians.

## Correctness and disposition

Actual release candidate passes 13 collection tests, 8 policy tests, 35 cached
core fixtures against the new image, LTO decline/fat/slim smoke, Clippy for changed
crates, 8 clock tests and size/import guards. Untimed corpus: 56 verified links,
all 28 baseline/candidate output pairs byte-identical, at one/four workers.

Retain the two allocation fixes: the qualified wide-case gain and no qualified
loss in the complete corpus satisfy the declared retention gate. Do not claim
every ordinary workload is within 1%; the broader bounds cannot support that.
The ordinal rewrite remains unmerged. Its 112-byte header crosses the 128-KiB
allocator routing threshold at 1,201 files (134,512 bytes), while main's 96-byte
header stays below (115,296 bytes). Huge-page routing requires a sufficiently
large ELF link with at least 64 direct inputs. This is a suspected mechanism for
the ordinal dense-archive signal, not proof of causal latency cost. These fixes
preserve main's 96-byte layout.

Latest main 224070e88 adds experiment documentation only relative to tested
baseline 76e239391; Rust sources, manifests and lockfile are identical.

The raw native diagnostic's scope string inherited the previous runner's
three-image/two-case wording. Its structured binary/sample fields record the
actual two-image/four-case run (960 links); archived runner documentation is
corrected. Measurements are unchanged.

After studies, diagnostic image copies were removed and the verified candidate
release pair restored; both CLIs return their version successfully. Artifact
SHA restoration is recorded in restored-release.json.
