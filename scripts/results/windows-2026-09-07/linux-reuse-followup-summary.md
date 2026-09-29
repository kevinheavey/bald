# Remaining ELF techniques evaluated for PE

Retain size-based output-job discovery with per-object base-relocation buffers.
The reason is the repeated Godot gain: all eight pairs improved, with a 16.663 ms
(1.561%) mean reduction. Blender's pooled mean improved by 12.315 ms (0.590%),
but its second batch was nearly flat. There is a measured tradeoff: ripgrep's
mean increased by 0.890 ms (0.829%), and its median also worsened. This is not a
claim of improvement on every application or of better tail latency.

Only the two batches of the identical retained binary are pooled here:

| App | Baseline mean | Retained mean | Mean improvement | Pair wins |
| --- | ---: | ---: | ---: | ---: |
| blender | 2.087405 s | 2.075090 s | +0.590% | 6/8 |
| godot | 1.067161 s | 1.050498 s | +1.561% | 8/8 |
| clang | 1.207259 s | 1.201183 s | +0.503% | 5/8 |
| lld | 0.732936 s | 0.730281 s | +0.362% | 5/8 |
| ripgrep | 0.107372 s | 0.108261 s | -0.829% | 3/8 |
| sqlite | 0.042349 s | 0.042342 s | +0.016% | 6/8 |

Clang and LLD have modest favorable means with mixed pair outcomes. SQLite's
mean is effectively unchanged. The COMDAT index and both target-cache attempts
are removed. The narrower discovery-only follow-up is also removed. New small/
large-image regressions and the cache-reuse assessment below are retained.

Baseline production source: `e5e744dc5b0c2c439e05f3a27af35e84a51464a3`.
Unless stated otherwise, experiments use the saved immutable baseline tool
`4845ba312cf6c08ef8579917a641ac1a08878c32387d9466876c74a78b2ad8fa`.
PGO remains deferred. These are Bald-only development comparisons, not new RAD
scores. Raw evidence, binaries and compiled workloads remain private on Windows.

Each application/batch has one warmup pair and four measured AB/BA pairs,
fresh outputs, as-is OS caches and full PDB generation. Full-process elapsed
includes output completion. Builds, input audits, quiet-host checks and native
runtime/debugger validation are outside the timer. All samples are included.
Tools are immutable and source inventories are checked before and after runs.

## Referenced relocation-target indexing

Adapt ELF's indexed external-symbol routing to PE relocation application. The
prototype scans live, unfolded, raw-backed sections and resolves each referenced
nonlocal symbol once per object. A four-byte symbol index addresses a compact
resolved-target vector. Local symbols keep their existing RVA lookup.

The initial prototype exposed the existing diagnostic-order regression test:
early resolution must not report a later undefined symbol before an earlier
unsupported relocation. The screened version caches successful resolutions only;
failed lookups remain on the original application path. Object-qualified indices
preserve weak auxiliary bindings, including same-name absolute fallbacks.

| App | Baseline mean | Candidate mean | Mean improvement | Pair wins |
| --- | ---: | ---: | ---: | ---: |
| Blender | 2.076786 s | 2.110245 s | -1.611% | 0/4 |
| Godot | 1.076731 s | 1.077442 s | -0.066% | 2/4 |
| Clang | 1.208259 s | 1.215307 s | -0.583% | 2/4 |

Rejected. The measured relocation phase grew from 28.419 to 46.486 ms for
Blender and from 25.489 to 30.681 ms for Godot. The additional scan and storage
failed to pay for their cost. Every measured sample is included, including the
2.025569 s Blender baseline. All 30 outputs validated and were independently
rehashed before audited reclamation; all 12 measured PDB pairs matched.

Candidate SHA-256:
`2cf7fbfcf58347ecd8c0ffec3bbcc74d22749cbb9d1b9dcd06fb9bd4087a26c8`.

Private build: `runs/20260907-220859-536135/iteration.json`.
Private screen: `pairs/20260907-220918-667362/paired.json`.
Paths are relative to `D:\bald-workloads\.bald-iteration`.

## COMDAT metadata recorded during parsing

The second candidate records typed section-definition symbol IDs in the existing
validated COFF symbol scan. COMDAT classification then visits only those symbols
instead of scanning the complete table again. Auxiliary decoding, leader lookup,
selection, association checks and error order remain in their original phase.
This is a narrow adaptation of ELF's parse-time preparation; it does not yet
prehash or partition PE COMDAT leader names during parsing.

| Initial screen | Baseline mean | Candidate mean | Mean improvement | Pair wins |
| --- | ---: | ---: | ---: | ---: |
| Blender | 2.101100 s | 2.071447 s | +1.411% | 4/4 |
| Godot | 1.073977 s | 1.063138 s | +1.009% | 3/4 |
| Clang | 1.211187 s | 1.200051 s | +0.919% | 3/4 |

All 30 outputs validated and were independently rehashed before audited
reclamation; all 12 measured PDB pairs matched. The 2.150585 s Blender baseline
is retained. The unchanged-binary six-app confirmation was:

| Confirmation | Baseline mean | Candidate mean | Mean improvement | Pair wins |
| --- | ---: | ---: | ---: | ---: |
| blender | 2.069140 s | 2.092424 s | -1.125% | 1/4 |
| godot | 1.061637 s | 1.075037 s | -1.262% | 1/4 |
| clang | 1.211477 s | 1.208256 s | +0.266% | 3/4 |
| lld | 0.732788 s | 0.730984 s | +0.246% | 3/4 |
| ripgrep | 0.108922 s | 0.108370 s | +0.507% | 2/4 |
| sqlite | 0.042882 s | 0.042287 s | +1.386% | 3/4 |

Rejected. Blender and Godot reversed direction, losing three of four confirmation
pairs each. Clang improved in both batches, but that modest benefit did not
establish a broadly useful change. LLD's median worsened; the small-app means
have only one batch and do not establish repeatable gains.

Pooled blender: +0.153% mean improvement.
Pooled godot: -0.120% mean improvement.
Pooled clang: +0.593% mean improvement.

Phase timers overlap type merging and scheduling; they are not isolated
microbenchmarks. All 90 outputs across the two batches validated and were
independently rehashed/reclaimed; all 36 measured PDB pairs matched.

Private build: `runs/20260907-221620-464368/iteration.json`.
Private screen: `pairs/20260907-221641-386409/paired.json`.
Private confirmation: `pairs/20260907-222226-162389/paired.json`.
Candidate SHA-256:
`6ab496abf1c361263eb310ccf5d585ff914b69a0512e09036b373fb9d5d89885`.

## Fused output-job discovery

Adapt ELF's fresh-output discovery to the PE copy/relocation pass. Each worker
walks an object's surviving sections and immediately copies and relocates their
disjoint output ranges, without first materializing the global section-job list.
Base relocations accumulate in one vector per object rather than one per section.
Ordered result collection and per-section relocation order are preserved.

| Initial screen | Baseline mean | Candidate mean | Mean improvement | Pair wins |
| --- | ---: | ---: | ---: | ---: |
| Blender | 2.085694 s | 2.076452 s | +0.443% | 2/4 |
| Godot | 1.065353 s | 1.048953 s | +1.539% | 3/4 |
| Clang | 1.207804 s | 1.204953 s | +0.236% | 2/4 |

Copy/relocation phase means fell from 28.637 to 20.617 ms for Blender,
25.414 to 18.545 ms for Godot, and 16.384 to 11.224 ms for Clang. Phase
reductions are supporting diagnostics, not substitutes for whole-link repeat
results. All 30 outputs validated and were independently rehashed/reclaimed;
all 12 measured PDB pairs matched.

The identical binary's six-app confirmation was:

| Confirmation | Baseline mean | Candidate mean | Mean improvement | Pair wins |
| --- | ---: | ---: | ---: | ---: |
| blender | 2.087266 s | 2.068057 s | +0.920% | 3/4 |
| godot | 1.057303 s | 1.054650 s | +0.251% | 3/4 |
| clang | 1.214965 s | 1.201434 s | +1.114% | 3/4 |
| lld | 0.734886 s | 0.734422 s | +0.063% | 3/4 |
| ripgrep | 0.108334 s | 0.109334 s | -0.923% | 1/4 |
| sqlite | 0.043225 s | 0.043209 s | +0.036% | 2/4 |

Blender, Godot and Clang improved in both batches. Their pooled mean reductions
were 0.682%, 0.898% and 0.676%, respectively. These modest gains are not a claim
of improved tail latency. LLD and SQLite were effectively flat. Ripgrep's mean
and median worsened, so the unchanged binary was repeated on the small apps:

| Small-app repeat | Baseline mean | Candidate mean | Mean improvement | Pair wins |
| --- | ---: | ---: | ---: | ---: |
| ripgrep | 0.105873 s | 0.107857 s | -1.874% | 0/4 |
| sqlite | 0.043936 s | 0.042917 s | +2.318% | 2/4 |

Ripgrep lost seven of eight pairs across its batches. The unconditional fused
implementation is not retained. SQLite's repeat mean is influenced by a
0.047143 s baseline; all samples remain included. All 110 outputs across these
three batches validated and were independently rehashed/reclaimed, with all
44 measured PDB pairs matching.

Private confirmation: `pairs/20260907-223709-736644/paired.json`.
Private small-app repeat: `pairs/20260907-224525-162942/paired.json`.

Private build: `runs/20260907-223043-878701/iteration.json`.
Private screen: `pairs/20260907-223105-062936/paired.json`.
Candidate SHA-256:
`b8c579077d1f87acc08ff492902ac9449b629aacb77d4330970e4da3e99f5a79`.

## Size-based output scheduling

The follow-up keeps section-level parallelism below an 8 MiB image size and uses
fused object-level discovery for larger images. Both paths share one checked
job builder and relocation implementation. This preserves small-image scheduling
without selecting applications by name. The cutoff is a conservative size rule,
not a claim that 8 MiB is the optimal crossover on every machine.

The new regression checks small and 9 MiB images with cross-object calls and
absolute pointer relocations, native execution, and byte-identical one/four-worker
images. The established first-relocation-error regression now exercises both
sizes, preserving its unsupported-relocation-before-undefined-symbol diagnostic.

| Initial six-app screen | Baseline mean | Candidate mean | Mean improvement | Pair wins |
| --- | ---: | ---: | ---: | ---: |
| blender | 2.100435 s | 2.077410 s | +1.096% | 4/4 |
| godot | 1.065707 s | 1.050289 s | +1.447% | 4/4 |
| clang | 1.202739 s | 1.202177 s | +0.047% | 1/4 |
| lld | 0.732193 s | 0.730674 s | +0.207% | 3/4 |
| ripgrep | 0.106415 s | 0.106758 s | -0.322% | 2/4 |
| sqlite | 0.041819 s | 0.042537 s | -1.716% | 2/4 |

All 60 outputs validated and were independently rehashed/reclaimed; all 24
measured PDB pairs matched. SQLite includes the 0.045500 s candidate; its median
is nearly flat and its pairs split. Clang's tiny mean gain with only one pair win
is not an established improvement. Ripgrep's pairs split and its mean difference
is small, unlike the repeated losses with unconditional fusion.

The unchanged-binary repeat was:

| Confirmation | Baseline mean | Candidate mean | Mean improvement | Pair wins |
| --- | ---: | ---: | ---: | ---: |
| blender | 2.074374 s | 2.072770 s | +0.077% | 2/4 |
| godot | 1.068615 s | 1.050708 s | +1.676% | 4/4 |
| clang | 1.211779 s | 1.200188 s | +0.957% | 4/4 |
| lld | 0.733680 s | 0.729888 s | +0.517% | 2/4 |
| ripgrep | 0.108328 s | 0.109765 s | -1.326% | 1/4 |
| sqlite | 0.042879 s | 0.042148 s | +1.704% | 4/4 |

Godot won all eight pairs across the batches. Ripgrep still had worse means
and medians in both batches, winning only three of eight pairs; the size cutoff
alone did not establish recovery of its earlier performance. A narrower follow-up
restores the original per-section relocation routine and buffer ownership while
keeping size-based job discovery. The cause of the remaining ripgrep difference
was not established; the follow-up tests this additional change rather than
assuming scheduling alone explained it.

All 120 outputs across these batches validated and were independently
rehashed/reclaimed, with all 48 measured PDB pairs matching. SQLite's two means
changed direction and are affected by its first-batch sample noted above.
Private confirmation: `pairs/20260907-231022-521508/paired.json`.

Private build: `runs/20260907-225130-667356/iteration.json`.
Private screen: `pairs/20260907-225149-946218/paired.json`.
Candidate SHA-256:
`914f3eac352f575cbfc3bad6ec8c01a1fb4f9bf043c50cf1f4e72908e22fede7`.

## On-demand relocation-target cache

A second target-indexing implementation removes the extra relocation scan. Each
large-object worker resolves a nonlocal target when it is first used, stores it
under its object-qualified symbol index, and releases the index and values after
that object. Small images retain the uncached section-level path. Successful
lookups alone are cached, in application order; weak bindings never cross objects.

This comparison uses the size-based writer (`914f3eac...`) as its baseline,
not the original production tool. The source inventory includes the same new
regressions in both variants.

| Incremental screen | Size-based writer mean | With cache mean | Mean improvement | Pair wins |
| --- | ---: | ---: | ---: | ---: |
| blender | 2.073133 s | 2.061070 s | +0.582% | 2/4 |
| godot | 1.066592 s | 1.061701 s | +0.459% | 2/4 |
| clang | 1.199598 s | 1.207524 s | -0.661% | 2/4 |
| lld | 0.730429 s | 0.727631 s | +0.383% | 2/4 |
| ripgrep | 0.109636 s | 0.108935 s | +0.639% | 3/4 |
| sqlite | 0.042544 s | 0.042145 s | +0.939% | 3/4 |

Rejected. All four larger applications split their pairs two/two, and Clang's
mean worsened. Targeted copy/relocation phase means were essentially flat:
Blender 21.206 -> 21.459 ms, Godot 18.680 -> 18.617 ms, Clang 11.429 ->
11.672 ms, LLD 6.400 -> 6.705 ms. The small-image path does not use this cache,
so its favorable means do not demonstrate a target-caching benefit. This screen
does not justify the extra indexing/allocation and does not establish a general
claim that target caching can never help. All 60 outputs validated and were
independently rehashed/reclaimed; all 24 measured PDB pairs matched.

Private build: `runs/20260907-230023-260884/iteration.json`.
Private screen: `pairs/20260907-230042-707905/paired.json`.
Rejected candidate SHA-256:
`b212ecd9df1da9e1cfcf570ac21bee6b4f284bf2be64f91a08418f0bda81d3d2`.

## Discovery with the original per-section relocation routine

This final follow-up preserves size-based discovery but restores the published
per-section relocation routine and its local return buffer exactly. Large-object
workers extend their accumulated results from each returned section vector.
The intent was to test whether restoring that ownership recovered small links
while keeping large-image discovery gains.

| Screen against original production | Baseline mean | Candidate mean | Mean improvement | Pair wins |
| --- | ---: | ---: | ---: | ---: |
| blender | 2.075250 s | 2.082087 s | -0.329% | 2/4 |
| godot | 1.063928 s | 1.068521 s | -0.432% | 2/4 |
| clang | 1.215723 s | 1.208793 s | +0.570% | 4/4 |
| lld | 0.735960 s | 0.738951 s | -0.406% | 2/4 |
| ripgrep | 0.109433 s | 0.110715 s | -1.171% | 2/4 |
| sqlite | 0.042638 s | 0.043076 s | -1.029% | 1/4 |

Rejected. Blender and Godot no longer improved, and ripgrep's mean still worsened.
The 0.116324 s ripgrep candidate is included; its median is only slightly worse.
Clang's four pair wins do not justify losing the repeatable Godot improvement.
All 60 outputs validated and were independently rehashed/reclaimed; all 24
measured PDB pairs matched. This follow-up does not establish the cause of the
ripgrep difference. The selected implementation accepts the measured small-link
tradeoff explicitly rather than claiming it was eliminated.

Private screen: `pairs/20260907-232251-652973/paired.json`.
Rejected candidate SHA-256:
`5b3e29f5760e41bfdfbb0629d90f56d756b3ac17b1bde51a9ad1f6c1af306ecd`.

## Final validation and evidence retention

The selected implementation passed the relevant unit suites and 84 reported Linux
PE integration cases and 86 reported native Windows PE cases, including the new
small/large-image regression and both sizes of the diagnostic-order regression.
Some integration cases are platform/tool-gated; these counts are test-run reports,
not a claim that every gated body executes on every host. Formatting and Clippy
with warnings denied passed on Linux and Windows, including the new test target.

Across the six implementation variants and their ten paired batches, all 470
suite outputs passed fresh runtime/debugger validation and independent hash
verification before audited reclamation. All 188 measured PDB pairs matched.
Build smoke tests and the separate Chromium pair are not included in those counts.

The retained `914f3eac...` binary also passed a fresh Chromium correctness pair
against the original baseline. Native runtime and live debugger checks passed,
and DLL/PDB/import-library bytes matched in all three pairs. All six artifacts
(17,124,850,620 bytes) were independently rehashed and reclaimed. The large-image
serialized output-write path stayed selected. Full-process times were 16.832920 s
and 16.588361 s; this single as-is-cache pair establishes no Chromium speedup.
Private report: `D:\bald-workloads\perf-validation\pe-linux-reuse-chromium-ab\diagnostic.json`.

The native build cache was refreshed from the retained sources and passed a
fresh SQLite runtime/debugger smoke check in
`runs/20260907-233938-502817/iteration.json`. This rebuilt executable is not
substituted for the immutable measured `914f3eac...` tool above.

The original immutable tools, source inventories, private patches, JSON, logs and
audits remain on Windows. Only source, regression coverage and this Markdown
summary are committed. PGO and competitive RAD scores are unchanged.

## Caching and fast-relink assessment

ELF's reuse machinery is not a ready-made PE cache. The PE driver calls
`CoffObject::parse` for eager objects and extracted archive members; it does not
consume ELF's cached parsed records. The current record format includes ELF
symbol/section metadata, merge fragments and unwind information. The shared
fast-relink entry points can finish an existing proof, but they do not construct
a proof for PE or track its complete output set.

The useful pieces to reuse are file identity/fingerprint infrastructure,
read/record/commit capabilities, checked cache decoding, and the rule that any
failed proof falls back to a full link. A PE implementation needs these stages:

1. Cache immutable COFF parse-derived metadata using checked offsets and typed
   indices, keyed by input content and parser/schema version. Include bigobj,
   auxiliary records, directive parsing, archive-member boundaries and relocation
   tables. Never serialize pointers or assume a mapped blob is valid.
2. Track the effective dependency set: response files, archive selection,
   `/DEFAULTLIB` and search paths, resources/manifests, type-server PDBs and Natvis,
   plus arguments and tool identity. A changed search result or archive must
   invalidate the relevant proof even if the old chosen file is unchanged.
3. Add unchanged-input reuse with a complete PE/PDB/import-library output ledger.
   Missing or altered sidecars must invalidate reuse; a successful image check
   alone cannot establish a valid PDB or import library. Preserve transactional
   publication and fall back after interrupted commits or corrupt cache data.
4. Only then add bounded edited-object patching with PE-specific proofs for
   COMDAT/GC/ICF, addresses, base relocations, imports/exports, unwind metadata,
   debug identities and PDB streams. Changes outside the proved subset full-link.

The first implementation target should be parsed COFF metadata reuse, which can
still produce a fresh image and PDB through the ordinary linker. Measure it with
separate cache-disabled, populated-parse-cache, unchanged-input, and edited-object
runs. Include same-size content changes, preserved mtimes, corrupt cache records,
changed options/dependencies and missing/modified outputs in correctness tests.
These modes must remain separate from fresh full-link RAD scores. Persistent
PE caching and patch relinking are not implemented by these experiments.
