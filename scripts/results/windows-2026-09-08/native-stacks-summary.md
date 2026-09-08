# Native CPU profiling and PDB experiments

Native CPU/page-fault profiling and headless stack export are now available through
`scripts/windows-cpu-stacks.md`. Two scheduling prototypes were measured and
removed. Streaming embedded CodeView records removes a temporary pointer table
and improves Blender and Clang in repeated native comparisons. Godot remains flat.

## Native evidence

Captured one fresh Godot link and one fresh Blender link after separate warmups,
using Windows Performance Recorder with sampled CPU stacks, all page faults,
process/thread and image events. Release executable and PDB GUID/age matched.
Both links passed the existing native runtime/debugger checks; their output
artifacts were independently rehashed before reclamation. Full-stack exports
reported zero lost events for both traces.

PerfView resolved linker and Windows kernel symbols. A small private extension
exported full sampled stack ancestry after the built-in stack XML export failed
in headless mode. The working CSV and event exporters were unaffected.

Godot had 14,227 sampled CPU milliseconds and Blender 14,533. These are aggregate
CPU samples across workers, not elapsed link time. On Blender, the old `records`
helper accounted for 772 exclusive samples (5.31%) and 1,155 inclusive samples
(7.95%). These attributed samples motivated removing its temporary table from
embedded-type parsing; they are not a prediction of elapsed-time improvement.

The traces also confirmed PDB type processing beneath section-planning waits:
32 sampled milliseconds beneath Godot COMDAT selection, and 108 beneath Blender
COMDAT selection plus 65 beneath Blender ICF. Those counts only include type work
identified near the top of each sampled stack and are not complete phase costs.

Page-fault counts were 221,228 transition faults and 12,505 hard-fault events for
Godot, and 519,458 transition faults and 17,937 hard-fault events for Blender.
Almost all hard-fault events occurred during image/PDB output. The event counts and
kernel stacks do not imply that the linker was waiting on storage for the sum
of those events; this investigation does not attribute them to SSH.

## Rejected scheduling experiments

Both alternatives were screened against the published COMDAT baseline with one
warmup pair and four balanced measured pairs per application. All 40 links passed
native validation and reclamation audits; all 16 measured PDB pairs matched.

| Experiment | Application | Before mean (ms) | Candidate mean (ms) |
| --- | --- | ---: | ---: |
| Split the existing worker budget into separate type/section pools | Godot | 1022.441 | 1025.599 |
| Same split | Blender | 2067.426 | 2155.480 |
| One finite type-parse job per source in the shared pool | Godot | 1023.850 | 1035.593 |
| Same finite jobs | Blender | 2040.769 | 2032.061 |

The fixed split reduced available parallel throughput. Finite jobs did not
establish a target-wide improvement. Both implementations were removed, with all
samples retained. Neither experiment is pooled with the streaming parser results.

## Retained streaming parser

The candidate reuses the existing validated CodeView record iterator in both
embedded-type parsing paths, avoiding a temporary `Vec<&[u8]>` before building
parsed type records. Type-server parsing, structural fingerprints, exact equality
checks, remapping and output ordering are unchanged.

Two complete balanced batches used the same immutable baseline and candidate
binaries. The first covered all six applications; the second repeated the four
larger applications. Each batch used one warmup pair followed by four AB/BA measured
pairs per application. All 100 links passed native validation and independent
artifact-rehash/reclamation audits; all 40 measured PDB pairs matched byte-for-byte.

| Application | Pairs | Before mean (ms) | Candidate mean (ms) | Mean reduction | Faster pairs | 95% paired difference interval (ms) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Godot | 8 | 1028.714 | 1028.431 | 0.03% | 4/8 | -14.617 to +14.050 |
| Blender | 8 | 2052.686 | 2004.777 | 2.33% | 8/8 | -70.094 to -25.724 |
| SQLite | 4 | 32.856 | 32.841 | 0.05% | 1/4 | -0.779 to +0.749 |
| ripgrep | 4 | 97.749 | 97.597 | 0.16% | 2/4 | -3.736 to +3.431 |
| Clang | 8 | 1180.248 | 1162.611 | 1.49% | 8/8 | -24.240 to -11.034 |
| LLD | 8 | 711.088 | 703.677 | 1.04% | 6/8 | -16.648 to +1.826 |

Intervals are Student-t intervals on candidate-minus-baseline paired times;
negative values favor the candidate. They describe these samples, not guaranteed
future performance. Blender improved in both batches (1.51% and 3.14%), as did
Clang (1.19% and 1.80%). The other intervals include zero: no speedup or regression
is established for those applications. No timing samples were trimmed. A single
read-only progress inspection occurred near the end of the first batch; its LLD
samples are retained and no LLD improvement is claimed.

Timings have statistics and ETW disabled, full
PDBs and fresh output paths, with as-is OS caches. Audit, quiet-host checks, native
runtime/debugger validation and output reclamation are outside measured link time.
No RAD competitive score is inferred from a Bald-versus-Bald comparison.

### Recovery and evidence identity

The earlier interrupted batch was recovered after repeated SSH retries. It had
stopped after 12 saved, validated and reclaimed links with an `Invalid argument`
error; no benchmark process remained. That entire incomplete batch is excluded
from the table. Subsequent progress output was redirected to a private Windows
log to avoid a failed SSH console write interrupting progress reporting. This does
not establish the cause of the underlying SSH resets.

Private paths below are relative to `D:\bald-workloads\.bald-iteration`:

- Baseline: source `3e3e8806`, build `runs\20260908-095914-099095`;
  executable SHA-256 `8159a83033b49d29af1e93731a9616a7d2e24178e51eff153a200d91cbaead63`.
- Candidate: build `runs\20260908-112545-238293`;
  executable SHA-256 `a6ffac4ca5312ba15a698bfaf878f8aa5eec2c3b3befb632cef52d57a6017432`.
- Complete first report: `pairs\20260908-121950-300166\paired.json`;
  SHA-256 `979a49d3139577e595027c06dd69d59a8e004de97c7bb58ba53003a461c94db3`.
- Complete confirmation: `pairs\20260908-122755-843685\paired.json`;
  SHA-256 `abdd211697583116bb7bf23d260e405649ef156c9768b43992f36feb8e7a6006`.
- Excluded interrupted report: `pairs\20260908-112638-352697\paired.json`.

## Validation and retention

Local PDB tests compare parallel and scalar type stream bytes and remapping tables.
Malformed/truncated records, namespace errors, collisions, record padding and
cross-record references are covered. The candidate passed 36 PDB unit cases both
locally and on Windows, 40 reported local PE integration cases, formatting and
Clippy with warnings denied.
Some integration cases are gated by platform/tool availability.
All 670 measured source files matched the local working tree after line-ending
normalization. The release build and native SQLite runtime/debugger smoke passed.

One fresh Chromium correctness pair also passed native runtime/debugger probes.
DLL, PDB and import-library hashes matched across the two binaries. All six output
artifacts (17,124,850,620 bytes total) were independently rehashed and reclaimed.
The single diagnostic links, with phase statistics enabled, took 16.234 seconds
before and 16.547 seconds after; this is not a Chromium performance comparison.
The private report is
`D:\bald-workloads\perf-validation\pe-stream-chromium-ab\diagnostic.json`, SHA-256
`8b526111f8a10864be7ed63b4bf5270083b5cd46cc296447c4aa1070d462548b`.

Raw ETL/XML/CSV/JSON data, logs, binaries and temporary profiler helpers remain
private. Only the parser source edits, recorder profile, headless exporter, usage
instructions and this compact note are published.
