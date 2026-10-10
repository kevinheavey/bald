# Broad bug search, 2026-10-10–11

This search found a modest group of substantive ELF symbol-assignment bugs,
not a large batch of unrelated linker defects. Runtime regressions reproduce
seven failures in the previous plain release (`f048c712`); two more regressions
reproduce partial-link script failures. The fixes cover:

- Octal `--defsym` values: `result=020` now means 16, matching GNU ld, instead
  of silently becoming decimal 20. The leading-plus form follows the same rule.
- Repeated assignments across numeric, alias and expression storage paths:
  the command-line order now determines the result. Previously an earlier
  alias or expression could override a later constant.
- Intermediate aliases and expressions now capture the value at their
  assignment, and self-updates start from the earlier assignment on each
  convergence pass. For example, `value=1; result=value; value=2` produces
  result 1, and `result=1; result=result+1` settles at 2.
- A `-r` script can read absolute and section-relative object definitions;
  previously the script walk received an empty object-symbol map. Both GNU
  and Bald final links consume the resulting partial objects successfully.

The implementation keeps the existing direct route for ordinary unique
symbols and all-numeric definitions. Assignment history is allocated only
when a nonnumeric definition appears. Repeated mixed definitions use the
existing script walk. The object-symbol collector is shared with final links.
Earlier invalid expressions and undefined aliases remain errors even when
another assignment later overwrites their name.

## Completed search

Every row below completed cleanly. Semantic suites use runtime, independent
layout models or GNU ld comparisons as appropriate; raw logs are committed
alongside this file. Counts are generated cases, not independent bug classes.

| Suite | Cases | Duration / seed | Binary |
|---|---:|---|---|
| Resolution, including partial producer/consumer combinations | 960 | 120s / 10102026 | previous release |
| Symbol options, wrapping, forced archives, exclude-libs | 2,869 | 120s / 10102026 | previous release |
| MEMORY / LMA binary images | 2,164 | 120s / 10102026 | previous release |
| Version binding | 605 | 120s / 10102026 | previous release |
| Dynamic binding, PIE, copy relocations, interposition, LTO | 889 | 120s / 10102027 | previous release |
| TLS models and runtime, x86-64 / AArch64 / RISC-V | 668 | 120s / 10102027 | previous release |
| SECTIONS layout | 1,372 | 120s / 10102027 | previous release |
| ICF graphs, safe and all | 1,168 | 120s / 10102028 | previous release |
| Exception unwinding | 359 (2,513 images) | 120s / 10102028 | previous release |
| COMDAT and GC | 1,107 | 120s / 10102028 | previous release |
| GC reachability graphs | 945 | 120s / 10102028 | previous release |
| Incremental edits | 112 (667 relinks) | 60s / 10102030 | previous release |
| As-needed dependency graphs | 342 | 60s / 10102030 | previous release |
| Emitted relocation semantics | 802 (16,294 records) | 60s / 10102030 | previous release |

A further 200 randomly generated sequential `--defsym` programs (seed
10102032) matched GNU ld at runtime with the fixed release. Together, these
checks completed **14,562 generated semantic cases**. The incremental
suite exercised 300 patches, 23 null links and 344 full links, with every
relink byte-identical to a full link and runtime checked.

Four libFuzzer parser targets completed another **2,696,468 executions**, with
seed 10102029 and 120-second budgets: Mach-O input 439,400; structured COFF
692,508; Wasm input 425,922; archives 1,138,638. These were coverage-instrumented
debug builds (`cargo +nightly fuzz build --dev --sanitizer none`), with debug
assertions and no address sanitizer. Corpus inputs included valid generated
objects and prior local seeds. The logs record coverage and completion.

Additional malformed-input sweeps exercise archive headers, ELF DSO metadata,
Mach-O relocation fields and COFF records against the fixed plain release,
with 60-second budgets and seed 10102031. They completed 62,704 cases: archives 18,458; DSOs 12,208; Mach-O 10,872; COFF 21,166.
These detect crashes, panics and hangs; their name does not imply runtime
semantic equivalence checking.

Two apparent parser/ICF findings were oracle mistakes. The Mach-O oracle now
counts absolute definitions, matching the reader. The ICF oracle requests
`--emit-relocs` to retain folded symbol names and provides an entry `.addrsig`
table so its model agrees with the documented conservative address policy.
They are harness corrections, not additional linker fixes. Earlier incomplete
runs and runs spanning a release rebuild are excluded from these counts.

To repeat a semantic suite, run:

```sh
uv run --script scripts/fuzz-resolution-semantic.py 120 10102026 --bald /path/to/control
```

Substitute the suite, duration and seed from the table. For the four final
malformed-input sweeps, the scripts use `target/release/bald` directly:

```sh
uv run --script scripts/fuzz-archive.py 60 10102031
uv run --script scripts/fuzz-dso.py 60 10102031
uv run --script scripts/fuzz-macho-semantic.py 60 10102031
uv run --script scripts/fuzz-coff.py 60 10102031
```

## Validation and performance

The full workspace run passed: 2,818 tests, zero failures, three ignored.
After the duplicate-table optimization, the 47 symbol/script integration
tests and 57 argument tests passed again. Workspace Clippy with all targets
and warnings denied passed, as did crate-size, wildcard-import and diff
checks. The raw test and Clippy logs are included.

The small-link stress test initially exposed 2.78% extra instructions for
1,000 unique aliases. Replacing the duplicate detector's standard hash table
with the linker's existing `FxHashSet` reduced that to 1.12%, within the
instruction gate's 1.5% budget. Numeric definitions retain their allocation-free
assignment-history route; 1,000 numeric definitions add 0.28% instructions in
the small-link case.

Final measurements use separately saved plain-release control and candidate
artifacts, cache disabled, warm inputs and fresh ext4 outputs. Callgrind uses
one worker and `--no-fork`; timings use the ordinary fork behavior. There are
240 balanced AB/BA rounds for each larger workload and 1,000 for each small
workload, after four warmup pairs. Intervals are paired Student-t 95% intervals
of log ratios, conditional on these two artifacts. Output bytes match across
arms on every pair; shared-library preflights load the output and call
`step0(7)`, expecting 507. Partial-link preflights use LLVM structural checks;
their runtime behavior is covered by the regression tests.

`reproduce-perf.py CONTROL [CANDIDATE]` uses the machine-local 500-object corpus
prepared for the preceding audits under `target/earlier-bug-perf` and
`target/bug-batch-2x`. It also generates its own single-object stress fixture.
Binary hashes, commands, input identities and raw samples are in
`timings.json` and `inputs.json`. Run it with isolated Python to avoid local
module-name collisions:

```sh
uv run --managed-python --python 3.13 python -I \
  scripts/results/broad-bug-search-2026-10-10/reproduce-perf.py /path/to/control
```

| Workload | Instruction delta | Before/after timing ratio [95% CI] |
|---|---:|---|
| defsym-numeric-1000-small | +0.2818% | 1.0075 [1.0013, 1.0137] |
| defsym-alias-1000-small | +1.1238% | 1.0082 [1.0014, 1.0151] |
| elf | +0.0029% | 1.0130 [1.0031, 1.0229] |
| elf-include | +0.0039% | 1.0136 [1.0042, 1.0231] |
| defsym-single | +0.0004% | 1.0180 [1.0089, 1.0273] |
| defsym-numeric-1000 | +0.0060% | 1.0201 [1.0095, 1.0309] |
| defsym-alias-1000 | +0.0352% | 1.0126 [1.0016, 1.0237] |
| partial-script | +0.0023% | 1.0064 [0.9864, 1.0268] |

The independent partial-script confirmation returned 1.0179 [1.0078, 1.0280] over 1,000 balanced rounds. Its original 240-round interval was too wide; both results are retained.

Every final workload meets the 1.5% instruction budget. Seven original timing intervals and the independent partial-script confirmation exclude a slowdown greater than 1%. A ratio above one favors the fixed build. `inconclusive` in the timing JSON is the repository classifier for a stronger 1% speedup or parity claim. The slowdown-budget check uses a lower bound of 1 / 1.01. These measurements do not establish an across-machine or full-scorecard speedup.

The four final malformed-input sweeps and 200 sequential-definition programs used the fixed build before the hash-table optimization; that artifact's identity and preliminary performance samples are retained in `initial-timings.json.gz`. The final production code was rechecked with the argument and runtime regression suites after that optimization. The search began October 10 and validation completed October 11.

To repeat the partial-script confirmation separately:

```sh
uv run --managed-python --python 3.13 python -I \
  scripts/results/broad-bug-search-2026-10-10/reproduce-perf.py \
  /path/to/control target/release/bald partial-script
```

The code fix is commit `9b8f0688ea67d8993f9df98e821b404ebdd36a87`. The standard seven-workload same-run instruction gate passed, with maximum increase **0.36%** (null link); musl was +0.29%, and the remaining workloads were at most +0.02%. `instruction-gate.log.gz` records the counts, artifact hashes and tolerance.
