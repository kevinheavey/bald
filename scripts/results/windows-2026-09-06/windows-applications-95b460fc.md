# Windows performance update — 2026-09-06

For the current result, see the [Godot win and counterbalanced comparison](windows-applications-d6ba0d76.md).
This historical report used the earlier cyclic execution order; the new report
balances both run position and preceding linker.

Bald `95b460fcacb4e68f49a184b661c6bd9a61d13cbd` beats ordinary RAD on SQLite
and ripgrep in this completed comparison. Godot remains **6.11% slower than
ordinary RAD**. The changes improve Godot over the previous Bald revision in a
separate, fully validated paired comparison; they do not establish a Godot win.

## Completed application comparison

[Result metadata, samples, and artifact hashes](windows-applications-95b460fc-summary.json)
record eight measured rounds after one warmup per arm, rotating Bald, ordinary
RAD, RAD large pages, and LLD. The existing harness built Bald from a clean
checkout, checked input/tool identities, and validated every executable and PDB.
The run took 10 minutes 18 seconds, including its fresh build and validation.

The machine is the same Ryzen 7950X with 32 logical processors and 128 GiB RAM,
running Windows Server 2025. RAD is the pinned 0.9.28-alpha binary and LLD is
22.1.8; binary SHA-256 identities are retained in the metadata. Workloads and
capture recipes are unchanged from the [application suite](windows-applications.md)
and [runbook](../../windows-perf.md#public-application-suite-beyond-chromium).
These are warm-cache, full-PDB, GC/ICF links without LTO or incremental linking.

| Application | Bald median | RAD median | RAD large pages median | LLD median |
| --- | ---: | ---: | ---: | ---: |
| SQLite 3.50.4 | **40.265 ms** | 57.908 ms | 156.763 ms | 69.391 ms |
| ripgrep 15.1.0 | **122.015 ms** | 130.669 ms | 278.016 ms | 178.557 ms |
| Godot 4.4.1 editor | 1.412547 s | **1.331208 s** | 2.309853 s | 2.329543 s |

Bald's median time is 30.47% below ordinary RAD on SQLite and 6.62% below it on
ripgrep. Ordinary RAD is the fastest RAD arm on every application in this run.
The slower large-page samples are retained; they are not used to claim a Godot
win. No samples were discarded and no Defender exclusions were added.

Paired competitor/Bald ratios above 1 favor Bald. These 95% bootstrap intervals
resample whole measured rounds, using the existing harness's fixed seed.

| Application | RAD/Bald | RAD large pages/Bald | LLD/Bald |
| --- | --- | --- | --- |
| SQLite | 1.441 [1.424, 1.482] | 3.888 [3.610, 4.678] | 1.722 [1.700, 1.809] |
| ripgrep | 1.076 [1.066, 1.090] | 2.283 [2.061, 2.655] | 1.467 [1.442, 1.513] |
| Godot | 0.944 [0.927, 0.972] | 1.669 [1.464, 2.659] | 1.652 [1.613, 1.708] |

All **108 outputs** passed application execution and live LLDB source, typed
local/value, and stack checks. A final retention audit rehashed all **216 EXE/PDB
files**, totaling 30,674,861,568 bytes, and found every identity unchanged.
Binaries and SDK/object/archive inputs remain on Windows; the repository holds
result metadata. These checks cover the tested runtime/debugging behaviors,
not exhaustive application or PDB equivalence.

## Paired check against previous Bald

The [earlier clean baseline](windows-applications-23621879-summary.json) measured
`23621879` before this session's optimizations. Sustained iteration later changed
the unchanged binary's performance too, especially in mapped PDB output. Its
earlier median must not be compared directly with a later candidate median to
attribute a code improvement.

A separate [paired confirmation](windows-applications-95b460fc-paired.json)
alternated the immutable binaries from the two completed clean-build reports.
It used one warmup per version and eight measured rounds, waited for the same
CPU-idle check before each sample, checked input/binary hashes, and validated
**all 18 outputs** with the same runtime and typed LLDB probes.

| Godot version | Median |
| --- | ---: |
| Before: `23621879` | 1.614466 s |
| After: `95b460fc` | 1.447288 s |

The paired before/after ratio is **1.0697**, with a 95% bootstrap interval of
**[1.0383, 1.1343]**. That corresponds to a **6.51% median paired time reduction**.
The ratio of the two unpaired medians gives a different reduction, 10.36%; the
paired estimate is the primary improvement claim. Neither result is substituted
for the RAD comparison above.

## Changes and checks

- Merge substantial PDB type graphs concurrently with PE section planning.
  Prepared maps are accepted only for the same module order, names, immutable
  type storage, and type-server directory. Existing exact collision checks and
  malformed-type validation remain in place. Main-thread phase timings can
  include concurrent type work and are not exclusive type/section CPU costs.
- Collect PDB section contributions in ordered parallel groups, emit fixed-size
  records without a heap allocation per contribution, and sort contributions
  and exception records stably in parallel.
- Copy contiguous MSF page runs together and limit Windows PDB copy work to four
  simultaneous batches. A diagnostic sweep of 1/2/4/8/16/32 writers favored four;
  increasing the whole-link worker count to 32 still helped the rest of Godot.
  Other platforms retain independently scheduled copy chunks.
- Allocate the combined public/global PDB symbol-record stream once, eliminating
  the temporary public-record buffer and its copy. Preserve record offsets,
  terminators, padding, and PSI/GSI references.
- Create a resource-conversion temporary directory only when conversion needs
  files. The standalone manifest path remains in memory.

Native PE integration suites and affected unit tests passed. After the final
PDB changes, all 32 PDB tests and six PE orchestration tests passed again on
Windows. Targeted Linux PE/unit checks, Clippy with warnings denied, formatting,
and diff checks also passed. New regressions cover prepared-type byte identity
and mismatched inputs, stable exception ordering, and public/global record
boundaries; existing MSF tests cover parallel/scalar identity across free-page
map boundaries.

Buffered PDB output, disabling large pages, and an ICF child-allocation
experiment were measured and rejected. An intermediate scored run was stopped
before completing its suite and contributes no competitive claim here.

Godot still needs improvement before Bald beats the faster RAD arm. Input
loading, archive extraction, section planning, and PDB construction remain
material costs; the completed results above are the current checkpoint.
