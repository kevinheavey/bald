# ARM64 PE branch addends and restored Wine validation

Commit `059eeecd` fixes ARM64 PE branch relocations that discarded their signed
instruction addends. A branch intended for a body eight bytes after a symbol
instead reached the symbol's body: the regression returns 11 on the previous
canonical release and 42 on the corrected release. B/BL, conditional/compare
branches, and test-bit branches now decode their proper signed byte offsets.
Opcode, register and TBZ bit-number fields remain intact.

Veneers use the adjusted target, and their branch routing compensates for the
original addend so it is applied once. Shared slots distinguish different
adjusted targets and share equal targets across branch forms. A mixed test
executes three far branches and obtains 127 from their independent 42/42/43
bodies. Direct and far tests also execute negative offsets and an 8 KiB offset
larger than the veneer RVA, exercising wrapped routing compensation.

The change avoids a new allocation/pass. Addends occupy spare bits in the
existing 16-byte thunk records. On 64-bit hosts the 64-byte site record caches
its addend in padding; 32-bit hosts retain their existing representation and
read it from the target record. Compile-time size checks protect these sizes.
Direct branches avoid veneer routing when none were reserved, and constant
branch-field operations inline into their three callers.

LLVM 18 ORs branch immediate fields rather than adding them. The direct positive
control is deliberately a disjoint-field case where LLVM implements the modeled
result. Negative/far cases use independent executed results rather than treating
an incorrect LLVM output as the oracle. LLVM's assembler rejects nonzero
BRANCH26 expressions, so the regression encodes that valid COFF addend directly.

The baseline is latest main `c6913e6a6e9b2b9b30fa42b2f11adeaab28d6cc6`; the
candidate is `059eeecd24fc5aaba35d46dc845145758fed0983`. Both are canonical plain
releases built with `scripts/build-release.sh -p bald -p bald-pe` in the same
worktree/target directory, without PGO. The baseline includes the previously
pushed high-SECREL fix `36a1832e`. Linker-script agent changes were merged
unchanged and are outside this audit's scope.

The host outage removed the old temporary worktree, logs and raw samples. This
directory retains fresh post-recovery evidence; earlier reported counts and
samples are not substituted for the lost artifacts. Wine 9 and both architecture
libraries were already installed. Wine works outside the command sandbox, which
otherwise blocks it with SIGSYS. Its isolated prefix enables PE runtime checks.
The fresh full PE run reports 275 passing tests; the final ARM64 subset contains
18 passing tests after adding the shared-veneer regression. Both canonical
frontends pass all 18 ARM64 tests, with exact PE payloads executed by QEMU. The
new direct regression fails on the canonical baseline. Some tests retain native
Windows-only checks, and Wine does not replace their native debugger/loader
coverage. Clippy passes for all four affected crates, all targets, warnings denied.

A fresh differential audit executes all 500 random programs and eight semantic
cases under Wine, and both Bald and LLVM return the independent expected value
in all 508 cases. Its seed is `2026101201`. It uses the initial branch-preserving
candidate saved before the later ARM64 performance refinements; the refinements
affect ARM64 paths, while the audit generates x64 programs. The final regression
and canonical frontend checks run the measured production code.

Ten benchmark workloads cover ordinary x64/ARM64 links and 4,096 BRANCH26,
BRANCH19 and BRANCH14 relocations through both universal and standalone PE
frontends. Each branch object uses an external target in a second object;
`llvm-readobj` confirms every one of its 4,096 relocations. An independent PE
reader checks all resolved branch destinations, opcode/register bits and the
42-returning body against LLVM and modeled addresses. All baseline/candidate
outputs are valid and byte-identical; zero addends make that possible. Incorrect
baseline regression outputs are checked separately and never timed as valid.

Each workload uses 3,000 fixed balanced AB/BA pairs, warm inputs, fresh outputs,
one worker, disabled cache and fixed PE timestamps. Every invocation checks
status, descendant drain and output hash. Compilation/model checks and three
Callgrind profiles per arm precede native timing. The 1% latency margin uses
Holm correction at suite alpha 0.025; an inconclusive case permits a fresh fixed
4,000-pair confirmation at alpha 0.025, without pooling or early stopping.

The initial native run used unpinned scheduling and differently sized executable
paths. It cleared standalone workloads but showed universal increases around 2%.
A same-binary copied-file control also showed an apparent increase (1.74%, 95%
interval 0.76%–2.73%); the same-inode control did not establish a path-length effect.
Resource checks found equal minor-fault counts and a system-time difference.
These diagnostics do not identify a unique cause. The stronger comparison uses
fresh matched-length paths and a single fixed CPU; all binary hashes are unchanged.
The initial samples and controls remain separate from that report. No source
change or sample pooling follows the initial native comparison.

All ten controlled workloads clear the 1% latency margin after Holm
correction; no confirmation run is needed. The largest point increase is
0.245%, with a 95% interval of 0.146% to 0.344%. Large unconditional and
conditional branch links improve by about 1%. These are Linux cross-linking
measurements, rather than native Windows latency or every possible workload.

| Workload | Candidate / baseline latency | 95% interval | Instruction change |
| --- | ---: | ---: | ---: |
| bald-x64-ordinary | 0.997937 | 0.996787–0.999088 | -0.376% |
| bald-arm64-ordinary | 0.996701 | 0.995522–0.997882 | -0.376% |
| bald-branch26-4096 | 0.989581 | 0.988593–0.990569 | -6.959% |
| bald-branch19-4096 | 0.989491 | 0.988480–0.990503 | -7.033% |
| bald-branch14-4096 | 1.000915 | 1.000096–1.001734 | +0.953% |
| bald-pe-x64-ordinary | 1.000551 | 0.999052–1.002051 | -0.000% |
| bald-pe-arm64-ordinary | 1.000710 | 0.999161–1.002262 | +0.000% |
| bald-pe-branch26-4096 | 0.989478 | 0.988211–0.990746 | -7.658% |
| bald-pe-branch19-4096 | 0.990021 | 0.988765–0.991279 | -7.737% |
| bald-pe-branch14-4096 | 1.002451 | 1.001464–1.003440 | +1.103% |

The final measured universal binary also re-links all 500 preserved random
programs. Every resulting image is byte-for-byte identical to the corresponding
image executed successfully under Wine. All eight semantic cases are additionally
re-linked with that final binary and executed again under Wine, with no skips.
The full integration run plus the new shared-veneer test covers 276 distinct PE
tests; repeated frontend runs are not counted again.

Merge `d6dfc185` incorporates upstream evidence-only commits `0b3eb21f` and
`6f828d21`. `merge-code-identity.json` verifies that production crates, manifests,
the build recipe and benchmark helpers have identical Git objects to measured
commit `059eeecd`. No production changes followed measurement.

`measurements.raw.json.gz` retains all 30,000 paired measurements and their
orders; `measurements.json` provides the compact report. The performance archive
retains generated inputs, outputs, all 60 Callgrind profiles, build/test logs and
separate initial-run/control diagnostics. The runtime archive retains the 508
generated cases, final semantic fixtures, replay hashes and runtime logs. Its
Wine prefix and duplicate random replay images are omitted. Both archive
manifests include per-member hashes and an archive hash; linker binaries are
excluded.

To reproduce timing, build both revisions with the recipe above and copy `bald`
and `bald-pe` into matched-length directories. Run the harness without Python's
isolated mode so it can import the repository's benchmark helpers:

```sh
python3 scripts/results/pe-branch-addends-2026-10-12/reproduce.py \
  /tmp/repro/base /tmp/repro/cand \
  --baseline-revision c6913e6a6e9b2b9b30fa42b2f11adeaab28d6cc6 \
  --candidate-revision 059eeecd24fc5aaba35d46dc845145758fed0983 \
  --cpu 0 --rounds 3000 --work-dir /tmp/repro/inputs \
  --output /tmp/repro/measurements.raw.json
```

Choose an allowed CPU on the reproducing host. Wine execution requires the host
environment where Wine is supported; native Windows-only checks remain separate.
