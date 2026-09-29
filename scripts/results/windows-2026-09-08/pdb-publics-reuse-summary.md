# Reuse resolved public symbols during PDB collection

Fresh native profiles identified repeated symbol-name lookup during PDB module
collection. The candidate records selected input symbol indices during the existing
parallel duplicate-definition check and reuses them during PDB collection. This
avoids another symbol scan and name-table lookup while retaining original object
and symbol order. It only collects indices when a PDB is requested. Allowing
multiple definitions, or subsequently replacing an input definition with a
synthetic definition, falls back to the original collector.

## Profile and rejected experiments

The baseline is published source `10962fcc`. Separate warmup and recorded links for
Godot and Blender passed native runtime/debugger validation and independent
artifact rehash/reclamation. Both ETW traces reported zero lost events. The pinned
executable and PDB GUID/age matched.

Godot had 13,942 aggregate sampled CPU milliseconds, including 1,616 beneath PDB
module collection (11.59%); Blender had 13,984, including 650 beneath collection
(4.65%). These are samples across workers, not elapsed link time.

Instruction addresses resolved against the matching PDB gave more precise Godot
attribution: 309 samples in name equality and 104 in name hashing beneath the
collector's public-symbol lookup, plus 216 at symbol indexing in dead-relocation
collection. This motivated reusing existing resolution work.

Four preceding prototypes were measured and removed. Their 140 links passed native
validation and reclamation audits, and all 56 measured PDB pairs matched. All
samples are retained privately; these timings are separate from the final
candidate.

| Rejected prototype | Godot mean reduction | Blender mean reduction | Decision |
| --- | ---: | ---: | --- |
| Gather and sort selected definitions from the name table | -0.62% | 1.73% | Godot slower; Blender result sensitive to a slow baseline sample |
| Remap symbol records directly into their output buffer | 0.43% | 0.64% | Eight pairs per target did not establish a gain; Clang mean worsened 0.76% |
| Deduplicate source filenames with a hash set | 0.73% | 0.66% | Only two of four pairs faster per target; broad intervals include zero |
| Name-pointer fast path and adjacent relocation-target cache | 0.27% | -0.45% | No established target-wide improvement |

## Retained candidate timing

Two batches used identical immutable baseline and candidate binaries: a Godot/
Blender screen and a six-application confirmation. Each application had one warmup
pair followed by four balanced AB/BA measured pairs per batch. All 80 links passed
native runtime/debugger checks and independent artifact rehash/reclamation audits;
all 32 measured PDB pairs matched byte-for-byte.

| Application | Pairs | Before mean (ms) | Candidate mean (ms) | Mean reduction | Faster pairs | 95% paired difference interval (ms) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Godot | 8 | 1027.549 | 1014.767 | 1.24% | 6/8 | -24.868 to -0.696 |
| Blender | 8 | 2009.957 | 1990.526 | 0.97% | 7/8 | -37.977 to -0.885 |
| SQLite | 4 | 31.841 | 31.848 | -0.02% | 2/4 | -0.808 to +0.822 |
| ripgrep | 4 | 92.975 | 92.709 | 0.29% | 2/4 | -1.824 to +1.291 |
| Clang | 4 | 1164.905 | 1161.631 | 0.28% | 3/4 | -22.422 to +15.875 |
| LLD | 4 | 706.470 | 705.405 | 0.15% | 2/4 | -14.956 to +12.826 |

Intervals are Student-t intervals on candidate-minus-baseline paired times;
negative values favor the candidate. These are exploratory measurements after
screening several prototypes, not guaranteed future performance. Godot improved
in both batches (1.26% and 1.23%), as did Blender (1.63% and 0.29%). The other
intervals include zero: no improvement or regression is established there.
No samples were trimmed. A read-only progress/process inspection occurred during
the last application's confirmation; its LLD samples are retained and no LLD
improvement is claimed.

Timings use full PDBs, fresh outputs, as-is OS caches and statistics/ETW disabled.
Validation, hashing, quiet-host checks and reclamation are outside measured link
time. These compare Bald versions and do not update the RAD competitive score.

Private evidence paths are relative to `D:\bald-workloads\.bald-iteration`:

- Baseline build: `runs\20260908-112545-238293`; executable SHA-256
  `a6ffac4ca5312ba15a698bfaf878f8aa5eec2c3b3befb632cef52d57a6017432`.
- Candidate build: `runs\20260908-134453-649595`; executable SHA-256
  `44f92bd771bcf1d7f743eacec30fae7026ce9f9dd373c35304e20419dd75fbf2`.
- Screen report: `pairs\20260908-134600-095943\paired.json`; SHA-256
  `c28bf197b00402e2719e20a9d03d4d12bad41a3a640cfb4f1cdb6a9c62a58698`.
- Confirmation: `pairs\20260908-135202-680493\paired.json`; SHA-256
  `6a445a6453ae499854102f89385a03fe0e5e4ae7dae9a7caf44d53f4ac622fa3`.

## Correctness and source identity

The 14 debug/link unit tests passed locally and natively. New cases compare cached
and original PDB public-symbol collection, including duplicate selection, aliases,
local/undefined symbols and output order; another checks invalidation after a
synthetic override. The existing duplicate-definition integration case now also
requests and checks a full PDB in its allow-multiple-definition path.

The six selected PE integration targets reported 65 passing cases locally and 66
on Windows; some cases are gated by platform/tool availability. Formatting,
diff checks and Clippy with warnings denied passed. The native release build and
SQLite runtime/debugger smoke passed. All 670 measured source files matched the
local candidate after line-ending normalization, and the native source inventory
was unchanged through measurement.

The first Chromium correctness pair ran candidate then baseline. Both passed
runtime/debugger probes; DLL, PDB and import-library hashes matched. All six
measured output artifacts (17,124,850,620 bytes) were independently rehashed and
reclaimed. Two extra runtime DLL copies were also independently verified against
the measured hashes before reclamation, with a separate private audit record.

The candidate's 75.513-second link was anomalously slow versus the baseline's
16.550 seconds. Phase logs put 56.932 seconds in the first archive-extraction phase
versus 1.802 seconds for baseline, and 4.045 versus 0.232 seconds in loading. These
precede the changed code; the cause of that delay is not established. The original
sample is retained. This pair has statistics enabled and is not a Chromium
performance score. Its private report is
`D:\bald-workloads\perf-validation\pdb-reuse-chromium-ba\diagnostic.json`, SHA-256
`1faa863b6f0866397533d2ec0e0778badb40320431a7e5f5e7f3ddeb0d8a8a35`.

An opposite-order confirmation then took 16.219 seconds for baseline and 16.347
for candidate. The large delay did not recur. Both links passed runtime/debugger
checks; all three output hashes matched again, and the six measured artifacts and
two runtime DLL copies were independently verified and reclaimed. These four
diagnostic links do not establish a Chromium speedup or regression. The repeat
report is
`D:\bald-workloads\perf-validation\pdb-reuse-chromium-confirm-ab\diagnostic.json`,
SHA-256 `5bd8248bd7c4e2d9e917c6e5ba9c6943eda20e3f45b56922b56eff8905f192ce`.
All 670 measured source files still matched after final validation.

Private baseline traces are under
`D:\bald-workloads\.bald-iteration\stacks\20260908-124837-302868`.
Raw profiles, address tables, logs, JSON reports, binaries and temporary helpers
remain private. Only source/tests and this compact note are intended for Git.
