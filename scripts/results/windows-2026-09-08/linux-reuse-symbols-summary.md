# Reuse PE symbol definitions from GC in ICF

Retained: GC definitions and cached name hashes now feed ICF target construction. This
removes another whole-object symbol scan and repeated name-table construction.
Conflicting names retain ordered histories so GC and ICF can apply their respective
winner rules. No PGO or persistent-cache changes are included.

The same immutable retained candidate was screened twice across all six applications,
followed by one ripgrep/SQLite repeat. The table pools **all** measured samples from
those batches; other candidate binaries are excluded.

| Application | Pairs | Baseline mean | Candidate mean | Improvement | Pair wins |
| --- | ---: | ---: | ---: | ---: | ---: |
| blender | 8 | 2.063536 s | 2.029888 s | +1.631% | 6/8 |
| godot | 8 | 1.059367 s | 1.051592 s | +0.734% | 6/8 |
| clang | 8 | 1.201015 s | 1.195551 s | +0.455% | 5/8 |
| lld | 8 | 0.738780 s | 0.731307 s | +1.012% | 6/8 |
| ripgrep | 12 | 0.108588 s | 0.108180 s | +0.376% | 7/12 |
| sqlite | 12 | 0.042488 s | 0.043037 s | -1.293% | 5/12 |

Blender, Godot, Clang, and LLD improved in both six-app batches. Blender saves 33.65 ms
on average; Godot 7.78 ms; Clang 5.46 ms; LLD 7.47 ms. Pair outcomes remain mixed, so
these are modest observed mean gains, not a claim of universally faster links or
improved worst-case latency.

Ripgrep changed direction across batches (+0.37%, -0.23%, +0.97%) and has only a small
pooled mean improvement. SQLite is an explicit tradeoff: its pooled mean worsens by
**1.29%, about 0.55 ms**, and its median worsens by about 0.14 ms. Its batch gains are
+0.16%, -1.15%, and -2.91%. Candidate samples of 0.044263 s and 0.047729 s remain
included; they are not trimmed away or used to claim the regression is solved. The
retained change is selected for the repeated larger-application gains despite this
small-application cost.

Follow-up: [SQLite timing investigation](sqlite-follow-up-summary.md) breaks down
these samples and repeats the same binaries with and without statistics. The original
0.55 ms difference is concentrated in startup and time outside the phase timer; the
larger rerun does not establish a steady GC/ICF regression. The table above preserves
the original observations.

Confirmation: `pairs/20260908-074344-625418/paired.json`. Small-app repeat:
`pairs/20260908-075214-116693/paired.json`.

Baseline runtime source: `e680eca0a5038b757989ce5dd5d7b71f9e5fd8a4`.

## Parsed COMDAT name partitions — rejected

The candidate computed external COMDAT name hashes during COFF symbol parsing, retained
compact symbol/section IDs, and partitioned them into 32 shards. Selection consumed
these partitions without rebuilding staging name groups. Section order and first-error
precedence were preserved; GNU section-name keys used the established fallback. Small
selections retained their previous path.

| Application | Baseline mean | Candidate mean | Improvement | Pair wins |
| --- | ---: | ---: | ---: | ---: |
| blender | 2.057489 s | 2.051091 s | +0.311% | 3/4 |
| godot | 1.049885 s | 1.060674 s | -1.028% | 1/4 |
| clang | 1.206986 s | 1.212013 s | -0.416% | 1/4 |

The small Blender mean gain did not compensate for regressions on Godot and Clang. No
confirmation was run; the implementation was removed. Isolated phase changes are not
treated as full-link gains because PDB work overlaps these phases.

Private build: `runs/20260908-071317-271242/iteration.json`. Private pairs:
`pairs/20260908-071344-596355/paired.json`. Candidate SHA-256:
`2437bd98ca486f81da2f1232880427f674a34a953c3ce40827e4af28c7d32557`.

## Whole-link duplicate guard — superseded

This version carried section identities, symbol offsets, and absolute values from GC
into ICF, but rebuilt the ICF table whenever any name had distinct definitions. It also
released ICF definition storage after relocation-target preparation. All three screened
applications took the rebuild path, so their small mean gains are not evidence that
shared definitions helped.

| Application | Baseline mean | Candidate mean | Improvement | Pair wins |
| --- | ---: | ---: | ---: | ---: |
| blender | 2.065701 s | 2.048848 s | +0.816% | 2/4 |
| godot | 1.048850 s | 1.041825 s | +0.670% | 3/4 |
| clang | 1.211449 s | 1.205802 s | +0.466% | 3/4 |

This was replaced with ordered histories only for conflicting names, preserving GC’s
first-section precedence and ICF’s first-surviving-section-or-absolute precedence
without a whole-link fallback.

Private build: `runs/20260908-072023-571166/iteration.json`. Private pairs:
`pairs/20260908-072050-205201/paired.json`. Candidate SHA-256:
`129cb4b93e176bfca3c38f515d6f562ceee22ff2b59752241a94fb8f215ae192`.

All 30 outputs validated and were reclaimed; all 12 measured PDB pairs matched. Native
unit/integration tests and the SQLite build smoke passed. Local unit/integration tests,
formatting, and Clippy with warnings denied passed.

## Direct shared-definition lookup — superseded

Conflicting names now retain ordered histories. GC chooses the first section-backed
definition; ICF chooses the first surviving section or absolute and skips commons. This
permits sharing the existing name table even when some definitions conflict. ICF
resolves shared input-section identities to candidate IDs at lookup time. Native traces
confirm this shared path runs on the screened applications.

| Application | Baseline mean | Candidate mean | Improvement | Pair wins |
| --- | ---: | ---: | ---: | ---: |
| blender | 2.058603 s | 2.032442 s | +1.271% | 3/4 |
| godot | 1.061287 s | 1.049337 s | +1.126% | 4/4 |
| clang | 1.206461 s | 1.203519 s | +0.244% | 2/4 |

Private build: `runs/20260908-072740-984820/iteration.json`. Private pairs:
`pairs/20260908-072802-218366/paired.json`. Candidate SHA-256:
`1dfce02ecd19a7eb86be77accbdb571022074f702cc4af5e7b94f3ee846b1130`.

All 30 outputs validated and were reclaimed; all 12 measured PDB pairs matched. Native
unit/integration checks and the SQLite build smoke passed. Local tests cover duplicate
ordering, common-versus-strong definitions, absolute values, dropped earlier sections,
and identical serial/parallel images with GC enabled or disabled. Formatting and Clippy
with warnings denied passed locally.

## Hash-preserving conversion

The final candidate shares GC’s table through ordered definition histories, then
converts its values to ICF targets once. `NameMap::filter_map` preserves the name hashes
and shard assignment while dropping definitions that ICF does not use. It avoids
rescanning every COFF symbol, hashing names again, and repeating
section/candidate/liveness lookups for each external ICF relocation. GC-disabled links
retain the existing ICF construction path. Definition storage is released after ICF
relocation targets have been prepared.

Private build: `runs/20260908-073437-642350/iteration.json`. Initial six-app pairs:
`pairs/20260908-073459-095213/paired.json`. Candidate SHA-256:
`574af2d50a2da734da1616481287b66cd5cf894a772bb2414e78af179447793b`.

The native timing trace confirms reuse on all six applications. The full-process
comparison includes the extra GC metadata/history work and conversion cost; isolated ICF
phase timings are not treated as an independent speedup claim.

## Method

Baseline SHA-256: `c803b6363def786a51591b0aa768600dcc85e04f01b146cc19d162e79f1db12e`
(the immutable build from `runs/20260907-233938-502817/iteration.json`).

Each application received one warmup pair and four measured AB/BA pairs. These are
fresh-output, full-process Bald-versus-Bald links with full PDBs and as-is OS caches.
Builds, input audits, quiet-host checks, and runtime/debugger validation are outside
link timing. Every measured sample is included. Source inventories and immutable tools
are checked; every output is independently rehashed before audited reclamation. These
are not new competitive RAD scores.

COMDAT screen: 30 outputs validated and reclaimed; all 12 measured PDB pairs matched.
Linux unit and PE integration tests passed, including ordered winner/diagnostic
equivalence for prepartitioned selection and the GNU fallback. Formatting and Clippy
with warnings denied passed locally. Native unit and PE integration checks passed before
building and screening.

Only compact Markdown evidence is intended for Git. Full JSON, logs, patches, and
binaries remain private. Persistent PE caching, fast relinking, and PGO are outside
these experiments.

## Final validation and publication provenance

Across the four implementation variants and six paired batches, all **230 suite links**
passed fresh native runtime/debugger checks and their artifacts were independently
rehashed before reclamation. All **92 measured PDB pairs** were byte-identical. These
counts exclude build-smoke links and the separate Chromium correctness pair.

The retained source passed local PE integration tests and focused GC/name-table unit
tests, including table remapping across scalar and sharded paths, duplicate precedence
after GC, common-versus-strong definitions, absolute values and section offsets. Native
unit/integration tests and the SQLite build smoke passed. The retained revision reported
21 focused local unit tests, 63 Linux PE integration cases, 41 native unit tests, and 64
native PE integration cases; some cases are platform/tool gated. Formatting and Clippy
with warnings denied passed locally and on Windows, including the PE ICF integration
test target.

The final provenance check verifies all 670 native source files byte-for-byte against
the measured inventory. Local contents match after normalizing Windows CRLF line
endings. The first cross-host check compared raw LF and CRLF hashes and stopped; the
corrected check retains strict native-versus-measured byte equality and separately
checks normalized local-versus-native contents. The measured source never changed.

The first Chromium attempt stopped at the existing 15 GiB free-space preflight before
linking. 2,737,876,992 bytes of disposable Cargo debug incremental data were removed to
restore the reserve; benchmark evidence and immutable release tools were preserved. The
retry uses the opposite arm order and remains a correctness-only pair.

Chromium’s candidate-first retry completed successfully. Both native runtime and
live-debugger checks passed, and DLL/PDB/import-library bytes matched in all three
pairs. All six files (17,124,850,620 bytes) were independently rehashed and reclaimed.
The serialized large-image write path remained selected. The single full-process links
took 16.272287 s for the candidate and 16.778314 s for baseline; **this is correctness
evidence, not a Chromium speedup claim**. Private report:
`D:\bald-workloads\perf-validation\pe-symbol-reuse-chromium-ba\diagnostic.json`.

Only source, regression coverage, and this compact Markdown note are published on
`codex/windows-perf`. Raw logs, JSON reports, private experiment patches, inputs, and
immutable measured binaries remain on Windows. The default native release build cache
contains the measured retained source. These experiments do not implement persistent
COFF caching or a global symbol-ID pipeline through final image relocation.
