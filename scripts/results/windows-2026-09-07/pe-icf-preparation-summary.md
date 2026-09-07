# Prune PE ICF preparation for initial singleton classes

ICF now partitions section bytes and relocation layouts before preparing
resolved relocation targets. An initial singleton class can never fold or
change representative, so its outgoing targets and associative-child list
cannot affect refinement. Only nonsingleton classes receive target-vector
space and target resolution. If every class is a singleton, ICF returns
immediately. Normal image relocation application still processes live sections.

This extends the existing singleton rule to preparation. Candidate IDs, exact
comparisons, earliest representatives and refinement semantics are preserved.
Compacted target ranges retain each participating section's complete relocation
list. No new dependencies, unsafe blocks or PGO are involved.

## Native paired results

Baseline: `b2124c3bf7431ecd0a3b40b02d7c8a50f2368e36`. The same immutable pruning
candidate was used throughout, with full source-inventory equality checks.
Each application in each batch had one warmup pair followed by four AB/BA
measured pairs. Fresh-output full-process link times include preparation, PDB
generation and output completion, with as-is OS caches. Builds, input audits,
quiet-host checks and output validation were outside measured links. All
samples are included without trimming. These are Bald-only development
comparisons, not new RAD scores.

| Application | Pairs | Baseline mean | Candidate mean | Mean improvement | Baseline median | Candidate median | Pair wins |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Blender | 8 | 2.098427 s | 2.080559 s | 0.851% | 2.097555 s | 2.081438 s | 8/8 |
| Godot | 8 | 1.067355 s | 1.064207 s | 0.295% | 1.068616 s | 1.064052 s | 5/8 |
| Clang | 8 | 1.214174 s | 1.209012 s | 0.425% | 1.214129 s | 1.206154 s | 4/8 |
| LLD | 4 | 0.737023 s | 0.736226 s | 0.108% | 0.735437 s | 0.736584 s | 3/4 |
| ripgrep | 8 | 0.108308 s | 0.107979 s | 0.304% | 0.108703 s | 0.106955 s | 3/8 |
| SQLite | 8 | 0.042391 s | 0.042010 s | 0.900% | 0.041646 s | 0.041775 s | 5/8 |

Blender improved in both batches (1.06%, 0.64%), winning all eight pairs and
reducing mean full-process time by 17.87 ms. Clang's means improved in both
(0.53%, 0.32%), but pair outcomes were mixed. Godot changed direction
(-0.22%, +0.81%); its pooled gain is small. LLD had only one batch and a
slightly worse median. These results support a modest Blender improvement,
not a general improvement in tail latency or a substantial gain on every app.

Ripgrep and SQLite were repeated after mixed small-app pairs. Ripgrep's mean
improved in both batches (0.25%, 0.36%), but each batch's median was slightly
worse and only three of eight pairs improved. SQLite changed direction
(+2.29%, -0.53%); a 0.047237 s initial baseline and a 0.043946 s repeat candidate
are included. Its pooled median worsened slightly. Neither small application
has an established speedup; there is no clear consistent regression here.

Aggregate Blender ICF time fell from 266.378 to 241.003 ms in the screen and
268.474 to 182.492 ms in confirmation. Phase timings overlap PDB type work and
vary with scheduling. Moving the base partition also moves initial node setup
into `pe-icf-base`, so individual phase labels are not directly comparable.
The retention decision uses full-process links rather than isolated phases.

## Rejected overlap experiment

The first prototype ran exact byte partitioning alongside definition-table
construction and relocation resolution, retaining all targets. It passed
correctness checks but did not establish a whole-link gain: Blender mean
2.086227 -> 2.089343 s (0.15% slower), Godot 1.066164 -> 1.062980 s (0.30%
faster), and Clang 1.208815 -> 1.220774 s (0.99% slower, losing all four pairs).
All 30 outputs passed fresh runtime/debugger validation and audited reclamation;
all 12 measured PDB pairs matched. That scheduling code and its private scope
tests were removed. It is not pooled with the pruning results.

## Correctness and private evidence

The retained regression generates 34,000 COMDATs, mixing unique bytes with
foldable groups and object-specific weak absolute bindings. It checks export
addresses, applied relocation values and complete one/four-worker image-byte
equality. Existing cases cover recursive refinement, singleton dependencies,
associative unwind metadata, debug aliases and hash collisions.

Ten section unit tests passed on each host. Linux reported 62 relevant PE
integration cases and native Windows reported 64; some cases are gated by
platform/tool availability. Clippy with warnings denied and formatting passed
on both hosts.

All 110 pruning-suite outputs passed fresh runtime/debugger validation and
independent hash checks before audited reclamation. All 44 measured PDB pairs
were byte-identical.

Chromium passed a fresh baseline/candidate correctness pair with pinned input
inventory, source inventory and validation context. Both outputs passed native
runtime and live-debugger checks, and DLL/PDB/import-library bytes were identical
between variants. The large-image serialized write path remained selected.
All six temporary artifacts (17,124,850,620 bytes) were independently rehashed
and reclaimed. The single links took 15.497 s and 15.834 s; this correctness
pair does not establish a Chromium performance change.

Raw logs, JSON reports, binaries, input captures and audits remain private on
Windows. Under `D:\bald-workloads\.bald-iteration`, the pruning build is
`runs/20260907-202113-830136`; its screen and six-app confirmation are
`pairs/20260907-202200-954394` and `pairs/20260907-202823-436843`.
The ripgrep/SQLite repeat is `pairs/20260907-203646-584379`.
Chromium's report is
`D:\bald-workloads\perf-validation\pe-icf-prune-chromium-ab\diagnostic.json`.
The rejected overlap build and screen are `runs/20260907-201128-102559` and
`pairs/20260907-201237-480958`.

Tool SHA-256 identities:

- Baseline: `d6a7a80f1666226624aef6034678d2fc5be123f24b9a6f4c0b0c5386f4ab33ea`
- Retained pruning candidate: `4845ba312cf6c08ef8579917a641ac1a08878c32387d9466876c74a78b2ad8fa`
- Rejected overlap candidate: `69a3ed6fa5ce36ab63ad6ba6956f69c591f6da3b46743742a100f2a0ffb62e34`
