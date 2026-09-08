# Native Windows application comparisons

For the current result, see the [Godot win and counterbalanced comparison](windows-applications-875e7bcc.md).
This historical report used the earlier cyclic execution order; the new report
balances both run position and preceding linker.

The [complete comparison](windows-applications-5dd09e88-comparison.json) tests
Bald commit `5dd09e8869a4c7e88e2153f04a7da599abbf3179`, RAD 0.9.28-alpha
(ordinary and large pages), and LLD 22.1.8 on the same Ryzen 7950X Windows server.
Source pins and build recipes are in each workload manifest and the
[preparation runbook](../../windows-perf.md#public-application-suite-beyond-chromium).
These three public applications extend the existing Chromium coverage; they are
not RAD's private UE5/Fortnite demonstration inputs.

Eight measured rounds followed one warmup per arm, with rotating order, identical
captured link inputs, full PDBs, GC and ICF, and no LTO or incremental linking.
All 108 attempted samples passed functional and live source/type/value/stack
validation. There were no linker warnings. The independent
[retention audit](windows-applications-5dd09e88-retention.json) rehashed all 216
EXE/PDB files after completion: 30,674,856,960 retained bytes matched their
validated identities. Binaries and captured SDK/object/archive inputs stay on
Windows under `C:\Users\Administrator\bald-results\windows-applications\20260906-110946`.
Only result metadata is checked into this repository.

| Program | Bald median | RAD median | RAD large pages median | LLD median |
| --- | ---: | ---: | ---: | ---: |
| SQLite 3.50.4 | **43.593 ms** | 58.792 ms | 104.658 ms | 71.678 ms |
| ripgrep 15.1.0 | 184.046 ms | **132.096 ms** | 175.740 ms | 183.735 ms |
| Godot 4.4.1 editor | 2.172414 s | 1.333757 s | **1.311207 s** | 2.309913 s |

Bald's SQLite median is 25.85% below ordinary RAD. Bald takes 39.33% longer
than ordinary RAD on ripgrep and 65.68% longer than the faster large-pages RAD
arm on Godot. The larger suite therefore does **not** support a general claim
that Bald is faster than RAD. Bald and LLD are effectively tied on ripgrep in
this experiment; Bald is about 6% below LLD's Godot median.

Paired median competitor/Bald time ratios and 95% bootstrap intervals follow.
A ratio above 1 favors Bald. Every interval uses whole-round pairs; all eight
rounds for both linkers passed validation. These intervals describe this warm
cache run on this host, not variation across machines or source configurations.

| Program | RAD/Bald | RAD large pages/Bald | LLD/Bald |
| --- | --- | --- | --- |
| SQLite | 1.348 [1.333, 1.356] | 2.389 [1.938, 2.423] | 1.633 [1.621, 1.659] |
| ripgrep | 0.716 [0.525, 0.720] | 0.962 [0.587, 0.984] | 0.984 [0.600, 1.003] |
| Godot | 0.614 [0.604, 0.616] | 0.603 [0.592, 0.610] | 1.063 [1.049, 1.068] |

Ripgrep rounds 5 and 6 contain slow Bald samples (339 and 363 ms), retained in
the raw data and paired intervals. No samples were discarded. Full debugging
was requested for every linker, but output files are not byte-equivalent. For
example, the final ripgrep PDB is 53,018,624 bytes for Bald, 37,490,688 for RAD,
and 39,194,624 for LLD. The live checks establish the specific tested debugging
behaviors, not exhaustive PDB equivalence or complete application correctness.

Preparation uncovered and fixed two Bald compatibility bugs in `fa7e957e`:
SQLite's `wmain` requires automatic selection of the wide CRT startup, including
when entry symbols live in archives; Godot/SCons names raw resource streams
`.obj`, so those inputs must be recognized by content. Regression tests cover
both. Godot also needed Microsoft's application compatibility component on
Server Core for `dinput8.dll`; installation and the required restart completed
before the final comparison. SCons 4.10.1 supplies Visual Studio 2026 support.

The complete three-program run, including a fresh Bald release build, input
hashing, 108 validations and measurement, took **8 minutes 36 seconds** after
one-time source preparation. Iteration can select a single application and use
`--diagnostic --bald <existing-binary>`; diagnostics are explicitly excluded
from competitive claims. Workspace Clippy, targeted PE/COFF/PDB Rust checks,
and the ten Python harness checks pass. Linux tests retain their existing
platform/tool gates; native runtime/debug evidence comes from this comparison.
The subsequent `e0c00f5e` commit only clears lint findings in the PDB output path;
the measured source revision remains explicitly `5dd09e88`.

The [earlier Chromium comparison](chromium-ac43e7a0-comparison.json) measured
Bald 25.746 s versus RAD 29.982 s and RAD large pages 31.029 s. That was a
separate run before the application compatibility installation; Chromium was
not rerun here, and no cross-run geometric mean or new Chromium claim is made.
