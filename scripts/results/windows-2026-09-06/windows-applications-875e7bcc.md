# Windows Godot performance — 2026-09-06

Bald `d6ba0d76000063d22ec432faa03f691c55dfa926` links the captured Godot 4.4.1 editor in **1.286992 s**, versus **1.320992 s** for ordinary RAD: **2.57% less wall time**. This is a completed full-PDB comparison on the same Windows host and unchanged captured inputs.

## Comparison

[windows-applications-d6ba0d76-summary.json](windows-applications-d6ba0d76-summary.json) contains all timings, paired confidence intervals, input/tool identities and retained artifact hashes. Every arm has eight measured rounds plus a warmup. No measured samples were removed.

| Application | Bald | RAD | RAD large pages | LLD | Bald time reduction vs RAD |
| --- | ---: | ---: | ---: | ---: | ---: |
| Godot 4.4.1 editor | 1.286992 s | 1.320992 s | 2.829552 s | 2.331874 s | 2.57% |
| ripgrep 15.1.0 | 0.117663 s | 0.130193 s | 0.204752 s | 0.178421 s | 9.62% |
| SQLite 3.50.4 | 0.040321 s | 0.058881 s | 0.173785 s | 0.072637 s | 31.52% |

Paired ratios above 1 favor Bald. The 95% bootstrap intervals resample whole measured rounds.

| Application | RAD/Bald paired ratio | 95% interval |
| --- | ---: | --- |
| godot | 1.0328 | [1.0087, 1.0397] |
| ripgrep | 1.1014 | [1.0979, 1.1170] |
| sqlite | 1.4686 | [1.4484, 1.4836] |

The host is a Ryzen 7950X with 32 logical processors, 128 GiB RAM and Windows Server 2025. RAD is the pinned 0.9.28-alpha binary; LLD is 22.1.8. Binary hashes are retained because version-command output alone is incomplete. The workload recipes are unchanged from the [application suite](windows-applications.md). Links use warm inputs, full PDBs, GC/ICF, no LTO and no incremental linking. The fastest RAD mode in this run is ordinary pages; the slower large-page measurements remain in the report.

## Balanced execution order

The previous harness rotated a fixed cyclic order. That balanced positions but repeatedly gave an arm the same predecessor. Diagnostic iteration exposed substantial timing differences depending on the preceding linker, so this run uses a new eight-round schedule. Each arm appears twice in each position and follows each of the four arms exactly twice, including itself, the warmup boundary and round boundaries. The schedule is tested and recorded in the result metadata.

Earlier reports retain their historical measurements. Their cyclic-order comparisons should not be used as equivalent evidence for this counterbalanced run. Changes in host state also make comparisons between separate runs unsuitable for attributing a code improvement.

## Implementation

- Share recycled Windows allocations from 32 KiB upward between workers, reducing memory stranded on the thread that freed a buffer.
- Balance the four Windows PDB copy batches by payload bytes instead of job count. Keep stream/block ownership disjoint and preserve reserved MSF free-page-map gaps.
- Reduce parsed type records from 32 to 24 bytes and type references from 8 to 4 bytes on x64. Preserve wire bounds, namespace checks, graph validation and exact deduplication checks.
- Resolve object-local COMDAT associations and discover section contributions in parallel. Merge output-section names in input order so layout, alignment, characteristics and diagnostics remain deterministic.
- Convert ordinary numeric and named resources directly to COFF, preserving UTF-16 names and payloads. Extended resource metadata and duplicate keys retain the SDK converter path; explicit XML manifest merging still uses the SDK tool.

Production changes are in `e988b063`; the benchmark correction is in `d6ba0d76`.

## Validation

All **108 outputs** passed application execution and live LLDB source, typed-value and stack probes. A post-run audit rehashed all **216 EXE/PDB files**, totaling **30,674,862,080 bytes**, and found every identity unchanged. The immutable candidate was built by the harness from a clean checkout. Input and tool identities passed before/after checks.

Native checks passed: 53 affected unit tests, 58 PE integration tests and 11 benchmark tests. Linux PE/unit checks, Clippy with warnings denied, formatting and diff checks also passed. New checks cover skewed PDB copy sizes, maximum type-reference offsets, cross-worker buffer reuse, numeric/named resource ordering and fallback cases. All nine Godot resource leaves—including icons, the named icon group, manifest and version data—matched the previous output in keys, sizes, code pages and SHA-256 payload hashes.

The runtime/debugger probes cover the exercised behaviors; they do not establish exhaustive application or PDB equivalence. Native binaries, object files, libraries and SDK inputs remain on Windows; this repository contains source and result metadata.
