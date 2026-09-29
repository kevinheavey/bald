# Compact ICF definition storage: no promoted optimization

Two smaller ICF definition-table representations were tested against
`fc975424064f5a519b86a2a1928d130f778d5743`. Neither established a reliable
whole-link improvement, so the production linker implementation is unchanged.
Only the new external-definition regression and this summary are retained.
PGO remains deferred.

## Method

Each app/batch used one warmup pair and four measured AB/BA pairs, with fresh
outputs, as-is OS caches and full PDB generation. Full-process elapsed time
includes output completion. Builds, input audits, quiet-host checks and fresh
runtime/debugger validation were outside the timer. All samples are included
without trimming. One immutable binary per candidate was tied to the native
source inventory; the inline candidate was unchanged between its two batches.
These are Bald-only development diagnostics, not new RAD scores.

## Eight-byte object/symbol IDs

The first candidate stored typed object and symbol IDs, decoding the resolved
target only on lookup. It reduced definition payloads to eight bytes but added
COFF symbol-table accesses for referenced definitions.

| App | Baseline mean | Candidate mean | Mean improvement | Pair wins |
| --- | ---: | ---: | ---: | ---: |
| Blender | 2.080132 s | 2.110295 s | -1.450% | 1/4 |
| Godot | 1.067634 s | 1.055832 s | +1.105% | 3/4 |
| Clang | 1.211453 s | 1.205649 s | +0.479% | 2/4 |

Godot's favorable result did not justify the observed Blender slowdown.
Blender's aggregate ICF phase time fell from 227.856 to 204.289 ms even while
its full-process mean increased by 30.16 ms. Phase timers include overlapping
PDB work and scheduling effects; the cause of that offset was not established.
This representation was removed.

## Sixteen-byte inline resolved targets

The second candidate stored only the three resolved target variants in a
16-byte enum, keeping object-qualified sections, candidate IDs and absolute
values inline. Unresolved names still used the existing general target type.

| Initial screen | Baseline mean | Candidate mean | Mean improvement | Pair wins |
| --- | ---: | ---: | ---: | ---: |
| Blender | 2.096459 s | 2.096721 s | -0.013% | 2/4 |
| Godot | 1.056109 s | 1.057948 s | -0.174% | 2/4 |
| Clang | 1.213913 s | 1.205612 s | +0.684% | 2/4 |

Clang's initial gain warranted an unchanged-binary six-app confirmation:

| Confirmation | Baseline mean | Candidate mean | Mean improvement | Pair wins |
| --- | ---: | ---: | ---: | ---: |
| Blender | 2.089166 s | 2.084840 s | +0.207% | 3/4 |
| Godot | 1.062618 s | 1.062048 s | +0.054% | 3/4 |
| Clang | 1.199695 s | 1.213540 s | -1.154% | 0/4 |
| LLD | 0.732223 s | 0.728661 s | +0.486% | 3/4 |
| ripgrep | 0.109125 s | 0.110120 s | -0.912% | 0/4 |
| SQLite | 0.043226 s | 0.043398 s | -0.399% | 1/4 |

Clang's gain reversed, and ripgrep also lost every confirmation pair. Pooling
both inline batches gives mean changes of +0.097% for Blender, -0.060% for
Godot and -0.230% for Clang: effectively flat or slightly worse, with no
repeatable gain. LLD's single favorable batch does not establish an improvement.
The inline representation was also removed.

## Retained regression and validation

The new regression references definitions in another object with different
symbol-table slots. It checks that equal functions fold, while different
absolute values (including `u32::MAX`) and offsets within the same section
remain distinct. Seventeen thousand additional definitions exercise the
sharded table; one/four-worker links must produce identical images and correct
applied relocation values. It passes against the restored production code on
Linux and native Windows.

Both candidates passed ten section unit tests on each host and 63 reported
Linux PE integration cases. Native Windows reported 46 relevant PE cases for
the ID candidate and 65 for the inline candidate. Some cases are gated by
platform/tool availability. Local Clippy passed for both; native Clippy and
formatting passed for the inline candidate.

All 120 candidate-suite outputs passed fresh runtime/debugger validation and
independent hash verification before audited reclamation. All 48 measured PDB
pairs were byte-identical. No candidate was promoted, so no new Chromium
comparison was run. Scored artifacts and compiled workload inputs are preserved.
Raw logs, JSON, source snapshots, binaries and audits remain private on Windows.

After removing both runtime patches, the native checkout had only the regression
test diff. The refreshed release build passed SQLite runtime/debugger validation
in `runs/20260907-211922-334228`. Its build configuration matched the original
baseline, but its executable was not byte-identical: 34 bytes differed, including
PE/debug timestamps, the PDB identifier and a small register-allocation difference
in `.text`. The cause of that code-generation difference was not established.
The original immutable baseline tool remains available; the rebuilt tool is a
separate identity and is not substituted into the comparisons above.

Under `D:\bald-workloads\.bald-iteration`, ID evidence is in
`runs/20260907-205238-660791` and `pairs/20260907-205348-414068`.
Inline evidence is in `runs/20260907-210014-902085`,
`pairs/20260907-210211-410755` and `pairs/20260907-210824-804789`.

Tool SHA-256 identities:

- Baseline: `4845ba312cf6c08ef8579917a641ac1a08878c32387d9466876c74a78b2ad8fa`
- Rejected IDs: `2cf489df67681154e8e2d1523e28b317ccf05ac145f16e80f89ea6ea98878a75`
- Rejected inline: `17b3498957a82aac505c573aa598ffa8c1d2432be6aef76935d37d54e5f4f9b8`
- Restored build: `36d1703ef9757561b0be59c989275ce44cb6e8ab5d877a8c341a6c81b7f6f2ff`
