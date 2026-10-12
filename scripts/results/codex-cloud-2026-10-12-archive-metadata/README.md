# Archive metadata experiment and slim-LTO correctness fix

The metadata-reuse experiment did not establish a performance gain and was
not merged. The independently demonstrated slim-LTO correctness fix was
merged and pushed to main. This experiment does not increase the qualified
lead over Wild from earlier reports.

## Sources and retained behavior

Baseline: `e1d94599c67c7304fe7a1fc5e921d896bf4b78af`, using the freshly built
ordinary release pair from `01f302ed7` whose production sources were identical.
Candidate: `8bad86e7c2a1ae59d4b2fd66004401a63ed9b21f`, preserved on
`perf/cloud-archive-metadata`. The candidate contains two separate commits:

- `4e7955223`: preserve LTO section detection when globals are prehashed.
- `8bad86e7c`: reuse scanned globals in the materialization fallback when no
  archive parse pipeline exists. This optimization was rejected.

The parser previously interpreted supplied metadata as proof that there were
no LTO sections. Declined LTO archive members can supply that same metadata.
Skipping detection then disabled the existing slim-LTO rejection. The fix
restores detection while preserving metadata reuse already used elsewhere.
The regression test fails under the previous condition and passes with the fix.
A GCC smoke fixture explicitly registers a plugin that declines every file and
uses both IR and proxy-symbol roots to select the slim member before and after
plugin processing. An unrelated 9 MB archive member enables the parse pipeline.
The baseline incorrectly accepts the selected slim object; the candidate rejects
it with the slim-LTO diagnostic. A declined fat-LTO archive links and runs with
exit status 42 under both versions.

Main `46880df18` retains the correctness fix, excludes the metadata-reuse
experiment, and integrates remote RISC-V commits `e00d516bf` and `e120823c8`.
The frozen performance cohorts do not measure those later RISC-V changes or
isolated correctness-fix performance.

## Fixed experiment and results

The plan in `plan.json` was written before measurement. Three completed cohorts
contain **49,152 verified links**:

| Cohort | Units | Rounds per assignment | Cases / threads | Links |
| --- | ---: | ---: | --- | ---: |
| Same-source control | 128 | 32 | dense archive / 1 | 16,384 |
| Focused comparison | 128 | 32 | dense archive / 1 | 16,384 |
| Corpus screen | 16 | 8 | 16 cases / 1 and 4 | 16,384 |

Each unit includes both source-to-backing-file assignments, with balanced
execution orders. Executables are exact ordinary build bytes; no stripping,
padding, relinking or selection of fast copies. Matching companions remain
beside each binary. Inputs are warm, processes and output paths are fresh,
`BALD_CACHE=0`, CPU affinity is two CPUs, and timing uses the shared ready/go
exec clock through parent exit. Output verification and removal happen outside
timing. Every completed epoch passed the host guard with zero CPU quota
throttling delta. Independent units, rather than individual links, determine
intervals.

Ratios below are baseline elapsed time divided by candidate elapsed time;
values above one favor the candidate. The primary practical margin is 1%.

| Dense archive, one thread | Ratio | 95% interval |
| --- | ---: | --- |
| Identical-source control | 0.999075 | [0.992505, 1.005689] |
| Combined source candidate | 0.999526 | [0.992689, 1.006410] |

The archive has 1,200 members, 10,800 section headers, and only 22,800 bytes
of global symbol names (`archive-shape.json.gz`). Removing that modest amount
of hashing did not produce a practical gain.

The control satisfies the predeclared ±1% gate. The focused candidate does not
satisfy the gain criterion (lower bound >1.01). Its nominal interval lies within
the practical parity band. No independent artifact/reference confirmation was
run because its predeclared trigger failed. We do not claim an isolated gain
from either source change.

All 32 corpus cells are inconclusive under simultaneous 95% family intervals;
there is no qualified screen loss, and this does **not** establish broad parity.
The optimization is not promoted on that evidence.

One preliminary control cohort was aborted during preflight troubleshooting.
The first end-to-end fixture allowed automatic GCC plugin discovery and did
not select the intended member. A parent shell also lacked `set -e`, allowing
timing to begin despite its smoke failure. That incomplete cohort is explicitly
excluded and preserved in `excluded-calibration-preflight.json.gz` (3,072 saved
observations). No completed statistical cohort was retried, pooled, trimmed or
used to change counts, ordering seeds, source bytes or acceptance thresholds.

## Validation and reproducibility

The candidate passed five parser tests, the two new tests on Rust 1.98, 100
integration tests, changed-crate Clippy, formatting, crate-size and wildcard
checks. The filtered ELF LTO suite reported 22 successes, but many cases skipped
because its static-runtime check hardcodes GCC 13 and its LLVM plugin check
expects `/usr/lib/llvm-*`; the skip messages are retained. The explicit GCC smoke
check above did execute both relevant behaviors.

After removing the optimization, the retained source passed five parser tests,
100 integration tests, Clippy and repository checks again. The merged RISC-V
suites executed seven tests successfully. The 100 integration tests also passed
again after integration of the remote commits. The ordinary main release pair
built successfully; all 28 corpus smoke links passed at one and four threads.
The retained release rejected the selected slim member and linked and ran the
declined fat member. Its primary executable is static PIE and its companion is
dynamic PIE. These release checks carry no performance claim.

An earlier main refresh was stopped and its log preserved when the first push
revealed the remote RISC-V commits. The completed release was rebuilt from
`46880df18`; no source changes occurred during that build.

Raw reports and logs are gzip-compressed, with exact script copies, binary
receipts, the plan and `SHA256SUMS` alongside them. Local reproduction uses
`source /workspace/tooling/bald-env.sh`, `/workspace/bench-cloud/run.py`, the
corpus under `/workspace/reference/bench`, and frozen pairs under
`/tmp/bald-metadata-final-20261012`; adapt paths to the local workspace.
`audit.py` checks sample counts, unique sample identities, output verification,
quota guards, frozen hashes, simultaneous screen intervals and the decision.
