# Absolute-input argument fast path

The retained parser skips LTO and PE option dispatch for nested absolute input
paths, including their unnecessary case folding and allocation. A second slash
before the first colon proves the token is a path, rather than a PE option key.
`/out:/tmp/app.exe` and other slash-style options still follow normal parsing.
Relative inputs already had a fast path. Input order and positional flags remain
unchanged. This applies to arbitrary paths without host or corpus-name checks.

Retained source commit: `edc0f92b9eaa9e328f7481d131553c2ae1ea2a5a`.
The release binaries were built ordinarily at `7910397ea850d2a0fb55de428afcb0c727d2145a`;
the retained commit restores exactly that source after testing a PE-only variant.
`git diff 7910397e edc0f92b -- crates` is empty. The verified original release pair
was restored losslessly and its hashes rechecked, rather than relinked. The
matching full-package release libraries were rebuilt and match original receipts.
Baseline source: `ba1e4030d29f10cbadd80d4d2bbec3506825c20d`, already including
argument-copy removal. This report makes no new Wild lead claim.

## Retained results

Both measured production binaries and both probes use ordinary copy preparation.
The first-call parser diagnostic measures parsing separately from loading and
collection. Each probe starts fresh, borrows the loaded program name, invokes the
explicit-program parser API, then performs 64 warm parses as supporting evidence.
The schema's `copy_ns` fields now time borrowing, without copying the program.
Rust 1.99, release optimization, ThinLTO, one codegen unit and Bald's allocator
are used. Probe static PIE uses Rust's bundled CRT, unlike the production SDK.

| Case | First parse before → after (µs) | Paired ratio (nominal 95% CI) |
| --- | ---: | ---: |
| chain-9 | 27.77 → 23.79 | 1.156 (1.082–1.235) |
| chain-2000 | 368.96 → 80.90 | 4.450 (4.193–4.723) |
| ripgrep-debug | 139.52 → 77.06 | 1.808 (1.715–1.906) |
| ripgrep-release | 92.72 → 69.59 | 1.317 (1.260–1.377) |

For 2,000 objects this saves about 288 µs of parsing. Warm parser ratios are
1.619, 6.224, 3.205 and 1.760 respectively. These are parser improvements,
not whole-link speedups.

`normalized-phases.json.gz` contains all 2,048 fresh-process observations:
16 independent blocks of 16 balanced pairs for each of four cases. All samples
are retained. Log ratios are averaged within blocks; intervals use Student-t
across blocks. All host/quota checks passed. There is no A/A calibration of this
phase diagnostic; intervals are nominal, not a publication-grade scorecard.

The retained whole-link pilot (`final-native-pilot.json.gz`) has all 4,096
verified fresh links: 16 cases at one and four threads, eight independent blocks
of eight balanced pairs per cell. It includes the original 14 cases plus
relative-path controls for nine and 2,000 objects. No cell is classified as a
loss at the existing 1% practical margin. 31 cells are inconclusive; the relative
2,000-object/four-thread control has a nominal win, which is not attributed to
this shortcut or claimed as a confirmed win. A separate six-cell small-link gate
(`final-gate.json.gz`, 3,072 links) is entirely inconclusive. Inconclusive results
do not establish equivalence or rule out small regressions.

Every actual link retains the unchanged ready/go exec boundary, warm input
page cache, disabled reuse cache, no-fork mode, fresh output, process-group
draining and output verification. Two-CPU affinity provides headroom under the
four-core quota. Every block requires no compiler, quiet-host checks and no new
quota throttling. No final block failed, was discarded, or retried. Whole-link
intervals are nominal pilot intervals, without a complete multiple-comparison
calibration or independent confirmation. Final claim: less parser work, with
no confirmed whole-link win or proof that all leads remain unchanged.

## Why the earlier apparent losses were not retained conclusions

The initial comparisons used a copied baseline and a linker-written candidate.
They repeatedly flagged roughly 8–13% slowdowns even on relative paths and
`--version`. The PE-only revision showed the same pattern. Its resource diagnostic
recorded median 375 versus 419 minor faults. Preparing that exact candidate with
`shutil.copy2`, matching the baseline and ordinary installation, preserved every
executable byte and changed all six small-link classifications to inconclusive.
The copied PE-only 32-cell pilot also had no loss classifications. We restored
the original broader shortcut because it saves substantially more parser work,
then measured it with equal copied preparation. Final unscored resource medians
are 376 versus 375 minor faults (`normalized-resources.json.gz`).

File preparation is therefore a measured confounder. The exact kernel/page-cache
mechanism is not isolated, and no source-code startup speedup is claimed from
copying. Fair future comparisons must prepare every linker arm identically,
including reference linkers. `normalize-copies.py` performs byte-checked ordinary
copies before baseline freezing/timing, records receipts, and updates matching
Cargo cache hardlinks. Do not normalize only one arm of a new comparison.

Original unmatched comparisons, independent repeats, the same-binary control,
matching-path control, resource counters, profiles and phase observations are
archived as diagnostics, not the final score. One auxiliary PE-only uncopied gate
raw file was overwritten during its copied rerun. Its six reported rows are
recovered explicitly in `pe-only-uncopied-gate-summary.json`; individual samples
are unavailable. `copy-transition-partial.json` contains a partial copied rerun,
not the uncopied gate. This auxiliary summary is not primary speedup evidence.
The final normalized phase, gate and whole-link measurements have complete raw
samples. `final-phases.json.gz` precedes equal copy preparation of both probes;
use `normalized-phases.json.gz` for the retained phase claim.

## Correctness and environment readiness

- 74 parser/response tests passed, including nested paths, colon-containing names,
  ordering/as-needed/whole-archive flags, slash option values and unknown options.
- Root all-target Clippy with warnings denied, formatting, 609-crate size checks
  and wildcard-import checks passed for the retained source.
- The ordinary locked two-binary release build used no caller Rust flags/wrappers.
  Exact production/probe/library identities are recorded in receipts.
- 56 fresh corpus links produced 28 byte-identical before/after output pairs.
- 40 direct/response alias links produced 20 identical pairs: explicit WebAssembly,
  wasm-ld/bald-wasm, MinGW and case-insensitive lld-link. PE/wasm headers and
  answer=42 code, plus MinGW heap/base-file behavior, were checked. No execution
  of PE/WebAssembly binaries is claimed.
- Static PIE, the dynamic companion, actual GCC/LLVMgold executable LTO links,
  LLVM full/ThinLTO PE output, fork completion and missing-host diagnostics passed.
- Environment validation passed all 84 functional checks and traced 4,002 inputs.
  Readiness selects the retained release pair. No registry or environment
  publication, merge, or new Wild performance qualification occurred.

The external cloud directory retains original/rejected executable archives,
measured probes, baseline binaries and compressed profiling data. Git includes
scripts, receipts, logs and measurements, not large executables. Workspace paths
in scripts are explicit; adapt them elsewhere. `build-probe.sh` builds the full
package library feature graph (building only bald-args changes feature unification)
and rejects libraries whose receipts differ before creating a separate probe.
Do not rebuild a baseline from candidate libraries. `verify.sh` runs the recorded
alias/output/runtime/environment checks. Shared benchmark helpers and corpus
setup are retained in the base cloud report and environment.

To preserve the output-space guard, this turn's reproducible CI cache was removed
after checks, and superseded global-flag library artifacts and one unused old
standalone ELF cache were losslessly archived before removal. No dataset,
reference linker or frozen baseline was removed. Archive manifests are included;
the large cache archives remain outside Git.
