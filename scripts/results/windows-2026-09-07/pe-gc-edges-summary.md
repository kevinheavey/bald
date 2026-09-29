# Compact PE garbage-collection relocation edges

The parallel PE GC preparation pass now builds per-object adjacency vectors of
object-qualified section IDs. It resolves local references once and memoizes
external references while building each object's graph, then drops that
temporary symbol table. Traversal consumes direct edges instead of decoding
relocations and symbols again. A small exact-match filter, borrowed from ELF
GC, removes repeated edges; hash collisions retain extra edges without losing
distinct targets. Per-section offsets isolate the filter across sections.

Malformed references are recorded during preparation and rejected only when
their source section is reached. Roots, associative sections, atomic marks,
frontier scheduling and the small-input serial path retain their existing
behavior. No new unsafe code, dependencies or PGO are involved.

## Native paired results

Baseline source is `955503556097a96638480a6a5d6de861f18a0851`; its production
code is unchanged from `c70b549c`. One immutable candidate binary was used in
all three batches, with full source-inventory equality checks. Each app in
each batch had one warmup pair followed by four AB/BA measured pairs. These
are fresh-output, full-process links including PDB generation and output
completion, with as-is OS caches. Preparation cost is included. Builds, input
audits, quiet-host checks and output validation were outside measured links.

The table pools every measured sample of this candidate, without trimming.
Positive improvement means a lower candidate mean.

| Application | Pairs | Baseline mean | Candidate mean | Mean improvement | Baseline median | Candidate median |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Blender | 12 | 2.105093 s | 2.105255 s | -0.008% | 2.099078 s | 2.096502 s |
| Godot | 8 | 1.077508 s | 1.070245 s | 0.674% | 1.078624 s | 1.069986 s |
| Clang | 4 | 1.218494 s | 1.212869 s | 0.462% | 1.217469 s | 1.214580 s |
| LLD | 8 | 0.744881 s | 0.735695 s | 1.233% | 0.740372 s | 0.735766 s |
| ripgrep | 4 | 0.107793 s | 0.107392 s | 0.372% | 0.107219 s | 0.107990 s |
| SQLite | 4 | 0.043850 s | 0.042178 s | 3.813% | 0.042831 s | 0.042251 s |

Godot's mean improved in both batches (0.34%, 1.01%), with six of eight pair
wins. LLD also improved in both (2.27%, 0.19%), with six of eight pair wins;
the initial baseline includes a 0.772885 s outlier. These are small observed
gains, not established tail-latency improvements.

Blender reversed direction across batches: +0.07%, -1.53%, then +1.43%, with
seven of twelve pair wins and an effectively flat pooled mean. The unchanged
candidate was repeated because the six-app batch showed substantial timing
shifts before graph construction as well as during GC. The exact cause is
unresolved; this does not establish a Blender speedup or consistent regression.

Clang, ripgrep and SQLite have only one batch each. SQLite's baseline includes
a 0.047683 s outlier that inflates the mean gain; ripgrep's median worsened.
No broad improvement is claimed for those apps. These are Bald-only
development comparisons, not new RAD scores.

In the initial screen, Godot's graph preparation increased from 12.247 to
15.586 ms while traversal fell from 41.084 to 20.861 ms. Blender preparation
increased from 17.893 to 19.317 ms and traversal fell from 86.722 to 81.208 ms.
Phase timers overlap PDB work and vary with scheduling, so the retention
decision uses full-process results rather than adding isolated phase gains.

## Correctness and private evidence

Ten relevant unit tests passed on each host, including new collision/section
boundary and deferred-invalid-reference regressions. Linux reported 61 PE
integration cases and native Windows reported 63; some cases are gated by
platform/tool availability. Existing coverage compares serial and parallel GC
on an 18,000-node graph with cycles, duplicate/shared targets and a wide
frontier. Clippy with warnings denied and formatting passed on both hosts.

All 100 paired-suite outputs passed fresh runtime/debugger validation and
independent hash checks before audited reclamation. All 40 measured PDB pairs
were byte-identical.

Chromium passed one fresh baseline/candidate correctness pair with pinned
inputs, source inventory and validation context. Both outputs passed native
runtime and live-debugger checks; DLL, PDB and import library were byte-identical
between variants. All six temporary artifacts (17,124,850,620 bytes) were
independently rehashed and reclaimed. The large-image serialized write path
remained selected. The single links took 16.096 s and 15.538 s; this pair is
correctness evidence, not a performance score. Its initial attempt stopped at
the free-space preflight before linking; clearing completed Cargo incremental
scratch supplied the existing reserve without deleting scored artifacts.

Raw logs, JSON reports, binaries, inputs and audits remain private on Windows;
only code, unit tests and this compact summary are committed. Under
`D:\bald-workloads\.bald-iteration`, the candidate build is
`runs/20260907-192932-985600`; the batches are
`pairs/20260907-193016-849262` (Blender/Godot),
`pairs/20260907-193501-073185` (all six apps), and
`pairs/20260907-194555-707547` (Blender/LLD repeat).
Chromium's report is
`D:\bald-workloads\perf-validation\pe-gc-edges-chromium-retry-ab\diagnostic.json`.

Tool SHA-256 identities:

- Baseline: `c50709ae64783213a418e05e3e6651bba0f888e47b92f3d62f0cee83e4066ef0`
- Candidate: `d6a7a80f1666226624aef6034678d2fc5be123f24b9a6f4c0b0c5386f4ab33ea`
