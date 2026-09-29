# Faster Windows development loop

The preceding Blender diagnostic comparison spent 354.3 seconds on 24 links,
of which 60.8 seconds were linker wall time. Clang spent 196.0 seconds on 24
links, with 36.2 seconds linking. Repeated validation, hashing, idle waits and
control-linker runs dominated these rounds. Fresh release builds added another
roughly 25 seconds when a new target directory was used.

`bench-iterate-windows-apps.py` now provides a separate candidate-screening path:
one link per requested application, a persistent release build cache, cached
input verification, fresh native runtime/debugger checks, and audited temporary
output reclamation. The balanced comparison remains the acceptance path for
competitive claims. These are different amounts of evidence, not equivalent
benchmarks or an improvement in Bald's link speed.

## Native measurements

Measured on the existing Windows perf host on September 7, 2026, with the Rust
implementation at `77dd0c41`. Each row is one diagnostic invocation, not a median.
Times include the native runner, but exclude SSH and shell/environment startup.

| Diagnostic invocation | Build/setup of linker | Complete invocation |
| --- | ---: | ---: |
| Blender, existing tool, first input/runtime cache population | 0.13 s | 24.80 s |
| Blender, existing tool, caches populated | 0.01 s | 13.36 s |
| Blender, first persistent release build | 24.70 s | 38.20 s |
| Blender, unchanged source and cached build | 1.75 s | 15.11 s |
| Blender, source edit with original mtime preserved | 15.27 s | 28.62 s |
| Clang + SQLite, rebuild after restoring original source | 15.17 s | 29.52 s |

The unchanged Blender build invalidated no packages. The source edit and its
reversion invalidated only `bald-archive-extract`; Cargo rebuilt its dependents.
The temporary edit appended a comment, testing rebuild detection without
changing linker behavior. The original source bytes and mtime were restored,
and the native Rust tree was verified clean afterward.

In the warm existing-tool Blender run, linking took 2.084 s, native validation
including its final output rehash took 6.064 s, idle settling took 2.001 s, and
the input metadata check took 0.070 s (versus 8.940 s for the initial content
verification). This leaves roughly 13 seconds for checking an existing tool or
29 seconds for the tested edit/build/check cycle.

All seven produced EXE/PDB pairs across five Blender links, one Clang link and
one SQLite link passed functional and live debugger validation. Reclamation
audits independently matched the validated hashes before removing the temporary
outputs. Reports, logs, source snapshots, tool binaries and audits remain private
under `D:\bald-workloads\.bald-iteration`; no compiled workload artifact left
Windows and no raw logs are included in this commit.

The six report directories are `20260907-102049-593007`,
`20260907-102114-468951`, `20260907-102303-438335`,
`20260907-102341-715986`, `20260907-102356-915133`, and
`20260907-102425-616546`, each containing `iteration.json`.

Validation: 26 application/iteration Python regression tests passed on Linux and
Windows; another 28 existing Chromium harness tests passed on Linux. Coverage
includes stale mtimes, deleted/new/local patched sources, failed-build cache
invalidation, changed inputs, timed-out link retention, post-validation output
mutation and refusal to reclaim unvalidated artifacts. The SSH connection held
through these checks; the intermittent pre-authentication resets remain
unresolved.
