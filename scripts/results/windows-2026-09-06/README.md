# Native Chromium Windows linker work

The application target is the public `chrome.dll` workload from RAD's benchmark
chart. The chart does not publish its input revision; these measurements use a
new pinned Chromium build on the same Windows machine for every linker.

Candidate implementation: `9caf62e004994ae9189236f9dfe1963ea29cf367` on
`codex/windows-perf`. Chromium: `775573f259685e606bca03d8e1fea309ec1c9f58`.
The configuration is Windows x64, non-component release, full debug information,
REF+ICF, no ThinLTO, and no incremental linking. The server has a Ryzen 9 7950X,
32 logical CPUs and 128 GiB RAM. The input response file names 20,936 objects,
2,221 libraries, 208 Rust libraries and four resource files.

## Completed six-round comparison

[Raw results and validation](chromium-9caf62e0-comparison.json) contain one warmup
and six balanced measured links per arm. Every DLL/PDB was validated before
replacement. The report is complete: all 21 samples match their native runtime
and live-debugger evidence. Bald and LLD each produced one repeated DLL/PDB
identity; RAD produced seven, all individually validated.

| Linker | Median external link time | Paired linker/Bald ratio | 95% interval |
| --- | ---: | ---: | ---: |
| Bald `9caf62e0` | 62.562 s | 1.000 | — |
| RAD 0.9.28-alpha | 30.088 s | 0.483825 | [0.475480, 0.486642] |
| Chromium LLD | 22.441 s | 0.358628 | [0.356480, 0.361292] |

**Bald has not beaten RAD:** it takes about 2.1 times as long on this workload.
The intervals use paired rounds; hashes, tool versions, build flags, raw times,
commands and host settings are retained in the JSON. The candidate was rebuilt
in a fresh experiment directory from the clean recorded commit.

## Implementation and verification

- Resource conversion excludes cvtres invocation metadata containing random
  temporary paths. Application types, locals and source records are preserved.
  Repeated native resource links now produce identical DLL/PDB bytes.
- Archive indexes and interned symbol summaries survive default-library
  discovery restarts. Every pass still resolves a fresh ordered graph, including
  first-definition selection, weak aliases and live embedded directives.
- PDB type records and reference lists use packed storage. Remapping reuses
  buffers; full-record comparisons still guard hash collisions. TPI and IPI
  streams match the earlier implementation byte-for-byte on Chromium.
- Public symbols live in the shared public stream instead of being duplicated
  in every module. Module symbols and global-index names reuse existing storage.
  Chromium's PDB shrank from 8,416,493,568 to 8,089,600,000 bytes.
- The Windows magazine allocator reserves up to 64 GiB of virtual address space,
  committing 2 MiB chunks only as needed. This avoids small-allocation overflow
  into the serialized Windows heap on this workload. It does not use large pages
  or change account privileges. The non-Windows reservation is unchanged.
- Independent ICF and PDB hash work and PDB index sorts run in parallel. Section
  representatives, stream order and emitted records remain deterministic.
- The harness builds from a clean commit into a fresh run-owned directory,
  records linker hashes and commands, checks the input inventory, and requires
  a quiet host. Every warmup and measured output passes headless execution plus
  a live LLDB source breakpoint, initialized typed locals, pointer equality and
  stack inspection before replacement. Validation runs outside the link timer.

All 1,065 workspace tests passed, with one ignored test. Native Windows PDB,
archive, COMDAT, GC, resource, delay-import, CFG/CET, debug-option and ICF unit
checks passed. The final optimization profile produced exactly the same DLL
and PDB hashes as the preceding natively validated candidate.

## Diagnostic history

[Earlier six-round timings](chromium-diagnostic-baseline.json) are retained as
**diagnostic only**. Bald and RAD generated different identities on each replay,
and the old harness validated only the final retained artifacts. Those earlier
nonidentical files were overwritten before validation; the report deliberately
remains incomplete. Its diagnostic medians were Bald 131.320 s, RAD 29.880 s and
LLD 22.409 s. They are not a completed competitive comparison.

Single-run profiles guided the changes: archive discovery fell from roughly
27.7 s to 12.0 s, type merging from 30.2 s to 19.1 s, module-symbol writing from
7.3 s to 1.0 s, and stream assembly from 7.9 s to 0.45 s. Explicit cleanup
instrumentation found a 20 s temporary-debug-data free phase; avoiding allocator
overflow reduced it to about 0.10 s. The final diagnostic external link time was
62.406 s. These phase observations are not confidence intervals or a RAD win.

## Limits of the comparison

RAD 0.9.28-alpha omits requested CFG tables and CET metadata; Bald and LLD retain
both. RAD's command removes the unsupported `/OPT:NOLLDTAILMERGE` and uses RAD's
equivalent environment/timestamp settings. This capability difference is recorded
in the report. RAD large pages require a separate account privilege and are not
enabled by the standard harness. No Defender exclusions were added.

Headless execution uses a temporary SYSTEM task because the original reference
Chromium also fails DPAPI initialization in the SSH logon context. Live debugging
uses LLDB 22.1.8's native PDB reader; the SDK CDB reader cannot inspect the complex
application types even in the original reference PDB. These checks establish
specific runtime/debug behaviors, not exhaustive Chromium correctness.

UE5 Editor and Fortnite need their corresponding build inputs, which are not
available on this host. No results for those applications are claimed.
