# Native Windows linker work

The latest [full-suite verification](windows-full-suite-92bbb94d.md), together
with the [same-implementation Blender/Clang/LLD comparison](windows-consistency-87b9e1df.md),
confirms median **and mean wins on all seven public workloads**. The fresh
`92bbb94d` measurements save **38.26% on SQLite, 20.35% on ripgrep, 11.70% on
Godot and 37.66% on Chromium** versus ordinary RAD. Chromium also saves
36.60% versus RAD with large pages. Every scored artifact remains on Windows.

The [optimisation follow-up](windows-optimization-followup.md) records two tested
prototypes that were not promoted, including all diagnostics and the restored
production implementation.

The [later archive-resolution trial](../windows-2026-09-07/archive-resolution-candidate.md)
completed natively after an SSH retry. Its cache was not promoted; the
independently tested default-library loop fix is retained.

The [alias-continuation optimisation](../windows-2026-09-07/archive-alias-summary.md)
then reduced Blender and Clang median times by 2.77% and 2.21% against the
preserved Bald baseline, winning all eight measured pairs. The same candidate
passed native runtime/debugger validation on all seven workloads. These are
optimisation diagnostics; the scored RAD comparisons above remain separate.

The earlier three median wins are **7.81% on Blender, 10.06% on Clang and
7.45% on LLD**. These are separate runs of the same Rust implementation,
with their own artifact identities and cache/storage state. Blender and Clang
still have occasional slower individual links. Chromium's first Bald warmup
was 98.68 seconds; the scored wins establish warm-link performance, not a
balanced cold-start result.

The allocator backs off sustained expensive large-page allocations while
tolerating isolated delayed calls. The [earlier investigation](windows-consistency-a090674d.md)
and [single-call cutoff regression](windows-consistency-397e022e.md) retain
all samples and scored artifacts, including the approaches that did not win.
The [public workload expansion](windows-public-expanded-42b8a14c.md) originally
added Clang, LLD and Blender, where RAD led all three. The Chromium results
below document the earlier development milestone and remain a separate run.

The application target is the public `chrome.dll` workload from RAD's benchmark
chart. The chart does not publish its input revision; these measurements use a
new pinned Chromium build on the same Windows machine for every linker.

Earlier measured Chromium candidate: `ac43e7a0f6dd40115786e2455fc2374aaabf796c` on
`codex/windows-perf`. Chromium: `775573f259685e606bca03d8e1fea309ec1c9f58`.
The configuration is Windows x64, non-component release, full debug information,
REF+ICF, no ThinLTO, and no incremental linking. The server has a Ryzen 9 7950X,
32 logical CPUs and 128 GiB RAM. The input response file names 20,936 objects,
2,221 libraries, 208 Rust libraries and four resource files.

## Earlier validated Chromium comparison

[The complete comparison](chromium-ac43e7a0-comparison.json) rebuilt clean commit `ac43e7a0`,
then ran one warmup and six balanced measured links per arm on the pinned
Chromium inputs. All 21 outputs passed native execution, typed-local,
source-breakpoint and stack checks. All nine final artifacts were independently
copied and hash-checked into the report's artifact archive.

| Linker | Median external link time | Paired linker/Bald ratio | 95% interval |
| --- | ---: | ---: | ---: |
| Bald `ac43e7a0` | 25.746 s | 1.000 | — |
| RAD 0.9.28-alpha | 29.982 s | 1.164843 | [1.147919, 1.186769] |
| RAD with large pages | 31.029 s | 1.194298 | [1.100120, 1.251204] |

Both paired confidence intervals favor Bald. Its median link time is
14.13% below ordinary RAD and 17.02% below
RAD with large pages. Bald is 8.17% below the first
winning candidate's median and 42.31% below the prior
44.631 s baseline; those cross-revision differences are not paired intervals.
Every Bald DLL/PDB/import library remains byte-identical to the earlier baseline.
RAD omits requested CFG/CET metadata, which Bald retains. LLD was not rerun.
This establishes a lead on this Chromium configuration, not on every Windows
workload. The exact commands, host settings, input/tool hashes, raw samples,
validation and final artifact identities are retained in the report.

Final artifacts are retained under
`C:\Users\Administrator\bald-results\chromium-link\comparison-20260906-095027\artifacts`.

## First validated win over RAD

[The six-round comparison](chromium-1ed48ad1-comparison.json) rebuilt the clean
`1ed48ad1` commit and measured all three arms on the same pinned inputs. Every
warmup and measured DLL/PDB passed native runtime, typed-local, source and stack
checks before replacement. All nine final artifacts were independently archived.

| Linker | Median external link time | Paired linker/Bald ratio | 95% interval |
| --- | ---: | ---: | ---: |
| Bald `1ed48ad1` | 28.038 s | 1.000 | — |
| RAD 0.9.28-alpha | 29.933 s | 1.065988 | [1.040253, 1.086554] |
| RAD with large pages | 31.144 s | 1.091589 | [1.007569, 1.152090] |

Both paired intervals favor Bald. Its median link time is 6.33% below ordinary
RAD and 9.97% below RAD with large pages. This is a measured win on this Chromium
configuration, with a modest lead. Bald's median is also 37.18% below the prior
44.631 s Bald baseline; that cross-revision difference is not a paired interval.
Bald retains identical DLL/PDB/import-library bytes to the previous baselines.
RAD still omits requested CFG/CET metadata, which Bald retains. LLD was not rerun.

Final artifacts are retained under
`C:\Users\Administrator\bald-results\chromium-link\comparison-20260906-090537\artifacts`.
The comparison started at 09:05 UTC and completed measurement and validation at
09:30 UTC, followed by the independent artifact archive.

## Development of the latest candidate

The [follow-up development series](chromium-perf-followup-iterations.json) adds
parallel CFG collection, runtime SIMD hashing, mapped DLL output and parallel
hashing of PDB type/constant records. Every step retains identical outputs.
The final two diagnostic links took 25.658 s and 26.482 s; the latter performed
[fresh native validation](chromium-perf-followup-candidate.json). The
[final profile](chromium-perf-followup-profile.log) records a 58 ms DLL write,
compared with roughly 2 s through the previous buffered writer. A 2 MiB
large-page allocation threshold did not improve iteration time and was dropped.
These diagnostic observations are not a paired competitive result.

Validation: 1,076 workspace tests passed with one ignored test; unavailable
platform/runtime checks retain their explicit skips. Release and fuzz builds
passed. All 55 native Windows unit tests passed, including mapped-output
replacement/truncation/hardlink rollback and forced PDB hash collisions. Fresh
Chromium runtime, typed-local, source-breakpoint and stack checks passed.

## Development of the first winning candidate

The [candidate diagnostic](chromium-perf-candidate-iteration.json) linked in
**26.513 s**, with fresh native runtime, typed-local, source-breakpoint and stack
validation. Its DLL/PDB/import-library hashes are identical to all earlier Bald
comparisons. The [profile](chromium-perf-candidate-profile.log) and
[15-step development series](chromium-perf-iterations.json) retain the measured
source/binary identities and timings. The series starts at 44.939 s. These
single-run observations do not establish a paired competitive speedup; the
full optimized comparison above establishes the competitive result.

Validation before comparison: release build and fuzz harness compile passed;
1,075 workspace tests passed with one ignored test. The initial Linux census
recorded 105 body skips for unavailable platform/runtime tools. Its uv-dependent
ELF target was then rerun with the repository-pinned uv and all six tests passed.
Other platform-specific skips remain explicit. All benchmark/routing harness
checks passed. On Windows, 54 native unit tests passed, including the mapped-PDB
rollback, parallel MSF, exact collision handling and large-page allocation paths.

## Earlier comparison: `1fa019de`

[Raw results and validation](chromium-1fa019de-comparison.json) contain one warmup
and six balanced measured links per arm. Every DLL/PDB was validated before
replacement. The report is complete: all 21 samples match their native runtime
and live-debugger evidence. Bald and LLD each produced one repeated DLL/PDB
identity; RAD produced seven, all individually validated.

| Linker | Median external link time | Paired linker/Bald ratio | 95% interval |
| --- | ---: | ---: | ---: |
| Bald `1fa019de` | 44.927 s | 1.000 | — |
| RAD 0.9.28-alpha | 29.921 s | 0.666958 | [0.663412, 0.671441] |
| Chromium LLD | 22.417 s | 0.499743 | [0.495507, 0.504628] |

At `1fa019de`, Bald took about 1.5 times as long as RAD on this workload.
The intervals use paired rounds; hashes, tool versions, build flags, raw times,
commands and host settings are retained in the JSON. The candidate was rebuilt
in a fresh experiment directory from the clean recorded commit.

The [preceding fully validated comparison](chromium-9caf62e0-comparison.json)
measured Bald at 62.562 s, RAD at 30.088 s and LLD at 22.441 s. Bald's median is
28.19% lower in the new experiment, with byte-identical DLL/PDB/import-library
outputs. This is a comparison of two experiment medians, not a paired
cross-revision confidence interval. Both raw reports remain available.

## Completed comparison including RAD large pages

The [large-page report](chromium-97476df9-large-pages-comparison.json) measures
`97476df9`, whose Rust implementation is unchanged from `1fa019de`. It ran from
07:20 to 07:49 UTC on September 6, including build, all native checks and archiving
(about 29 minutes). All 21 outputs passed and all nine final artifacts were
independently archived. Bald again produced identical DLL/PDB/import-library
bytes to the preceding comparison. Both RAD arms produced seven distinct
DLL/PDB identities, each checked before replacement.

| Linker | Median external link time | Paired linker/Bald ratio | 95% interval |
| --- | ---: | ---: | ---: |
| Bald `97476df9` | 44.631 s | 1.000 | — |
| RAD 0.9.28-alpha | 30.003 s | 0.672242 | [0.670606, 0.840852] |
| RAD with large pages | 31.142 s | 0.697848 | [0.634925, 0.737216] |

The user authorized granting Administrator `SeLockMemoryPrivilege`. A fresh SSH
login enabled it without a reboot, and the recorded preflight successfully
allocated, wrote, read and freed a native 2 MiB large page before measurement.
The large-page arm ran with `/rad_large_pages`; the ordinary arm explicitly used
`/rad_large_pages:no`. No Defender exclusions were added.

The large-page median is higher in this run, so it does not establish a
large-page advantage. Ordinary RAD's final measured link took 46.746 s; that
sample is retained, widening its paired interval. Bald's cold warmup took
107.804 s and is excluded from measured medians, as specified before running.
The six measured Bald links ranged from 44.436 to 44.807 s. LLD was not rerun;
its numbers above belong to the preceding experiment. That earlier Bald implementation still lost to RAD.

Final artifacts are retained under
`C:\Users\Administrator\bald-results\chromium-link\comparison-20260906-072005\artifacts`.
The complete report includes their hashes, allocation evidence, all commands,
raw samples, successful native checks and archive manifest.

## Fast iteration measurements

The candidate-only [iteration command](../../bench-iterate-chromium-windows.py)
replays one full Chromium link with phase statistics, retains its measured
linker and reports, and reuses successful native checks for identical output
bytes and validation context. It shows the completed RAD baseline as a
historical reference. These are workflow-duration observations, not repeated
competitive link-time claims.

| Final harness exercise | Build | Link | Complete workflow | Validation |
| --- | ---: | ---: | ---: | --- |
| [Fresh native checks, compiler cache populated](chromium-iteration-fresh-validation.json) | 1.053 s | 44.707 s | 101.092 s | Fresh |
| [Source edit with preserved timestamp](chromium-iteration-source-edit.json) | 21.657 s | 45.407 s | 82.892 s | Reused for identical output bytes |

The source-edit workflow is about **21 times shorter** than the 28 min 47 s full
comparison, including its archiving. The [native provenance test](chromium-iteration-source-edit-validation.json)
appended a harmless Rust comment, restored the file's original mtime, and ran
the command. Source-content fingerprints changed and forced all local packages,
including patched Rayon, to rebuild while retaining registry dependencies.
The [build log](chromium-iteration-source-edit-build.log) records that rebuild.
The emitted DLL/PDB/import library stayed byte-identical to the preceding quick
run, so native validation was reused. The source was then restored byte-for-byte.
The [link profile](chromium-iteration-source-edit.log) retains every phase.

Initial bring-up runs measured [146.428 s with empty caches](chromium-iteration-cold.json)
and [62.588 s with populated caches](chromium-iteration-cached.json). Those two
reports preceded adding launcher-PDB, source-breakpoint and Python-harness hashes
to the validation context. The final-harness measurements above include those
additional checks. Diagnostic outputs use a separate directory; all three output
hashes also match the completed full comparison.

All 17 comparison/iteration harness regressions pass on Linux and native Windows.
They cover validation-cache hits, each output/context changing, failed or
mismatched validation, forced fresh checks, preserved source mtimes, local patched
dependencies, runtime content changes, compatible completed reference selection,
process-lock exclusion, and artifact retention. An iteration report cannot be
finalized as a competitive comparison. Full comparison validation is unchanged.

## Implementation and verification

- Resource conversion excludes cvtres invocation metadata containing random
  temporary paths. Application types, locals and source records are preserved.
  Repeated native resource links now produce identical DLL/PDB bytes.
- Archive indexes, interned symbol summaries and immutable parsed COFF objects
  survive default-library discovery restarts. Every pass still resolves a fresh
  ordered graph, including
  first-definition selection, weak aliases and live embedded directives.
- PDB type records and reference lists use packed storage. Remapping reuses
  buffers; full-record comparisons still guard hash collisions. TPI and IPI
  streams match the earlier implementation byte-for-byte on Chromium. Large
  type DAGs are grouped in parallel in scalar first-encounter order, then every
  remapped record is checked exactly. A structural hash collision falls back to
  the scalar merger. Tests compare complete maps and streams with that merger.
- Public symbols live in the shared public stream instead of being duplicated
  in every module. Module symbols and global-index names reuse existing storage.
  Chromium's PDB shrank from 8,416,493,568 to 8,089,600,000 bytes.
- The Windows magazine allocator reserves up to 64 GiB of virtual address space,
  committing 2 MiB chunks only as needed. This avoids small-allocation overflow
  into the serialized Windows heap on this workload. It does not use large pages
  or change account privileges. Large Windows buffers use independent virtual
  reservations, avoiding Windows heap contention in parallel allocation and
  freeing. Native tests cover zeroing, alignment and resizing across allocation
  routes. The non-Windows allocator behavior is unchanged.
- Independent ICF and PDB hash work and PDB index sorts run in parallel. Section
  representatives, stream order and emitted records remain deterministic.
- The harness builds from a clean commit into a fresh run-owned directory,
  records linker hashes and commands, checks the input inventory, and requires
  a quiet host. Every warmup and measured output passes headless execution plus
  a live LLDB source breakpoint, initialized typed locals, pointer equality and
  stack inspection before replacement. Validation runs outside the link timer.

All 1,068 workspace tests passed, with one ignored test. Native Windows PDB,
archive, COMDAT, GC, resource, delay-import, CFG/CET, debug-option and ICF unit
checks passed. All eight artifact-validation/retention regressions pass on Linux
and Windows, including interrupted copies, replaced outputs and conflicting
archives. The completed candidate produces the same DLL, PDB and import library
as the preceding validated implementation.

The final DLL, PDB and import library for each arm are independently archived
under `C:\Users\Administrator\bald-results\chromium-link\comparison-20260906-010419\artifacts`.
The report records their paths and verified hashes. The
[retention validation](chromium-1fa019de-retention-validation.json) records a
second successful runtime/debug check for each final arm using the updated
isolated probes, together with the exact tested probe source hashes. Deliberate
in-place replacement of each generated check DLL left its runtime copy intact;
each measured file was restored from its verified archive. Revalidation of the
retained comparison then passed. Future comparisons perform this archiving
automatically, outside all link timers.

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
overflow reduced it to about 0.10 s. That earlier diagnostic external link time was
62.406 s. These phase observations are not confidence intervals or a RAD win.

The next diagnostic iterations measured 55.355 s after parallel structural type
merging and parsed-object caching, and 46.003 s after large Windows allocations
moved out of the shared heap. The latter profile attributed 9.857 s to input
parsing/extraction, 10.735 s to sections, 5.176 s to type grouping and exact
validation, 0.603 s to module symbols, 3.694 s to symbol indexes, and 5.950 s to
output writing. All three emitted artifacts matched the preceding validated
candidate byte-for-byte. These phase timings guide further work; the repeated
comparison above is the competitive result.

## Limits of the comparison

RAD 0.9.28-alpha omits requested CFG tables and CET metadata; Bald and LLD retain
both. RAD's command removes the unsupported `/OPT:NOLLDTAILMERGE` and uses RAD's
equivalent environment/timestamp settings. This capability difference is recorded
in the report. RAD large pages require the separately authorized account
privilege and the explicit `--rad-large-pages` arm. No Defender exclusions were added.

Headless execution uses a temporary SYSTEM task because the original reference
Chromium also fails DPAPI initialization in the SSH logon context. Live debugging
uses LLDB 22.1.8's native PDB reader; the SDK CDB reader cannot inspect the complex
application types even in the original reference PDB. These checks establish
specific runtime/debug behaviors, not exhaustive Chromium correctness.

UE5 Editor and Fortnite need their corresponding build inputs, which are not
available on this host. No results for those applications are claimed.
