# Compact Codex Cloud benchmark diagnostic

One session on 2026-10-11 measured Bald `1edb4ecf892d3f6cea58619a83daf8bfdc8ab2ac`
against Wild `6a9928141efe12ecc2a647e44c36913d5903e777` and Mold
`9fcf4a97d957a44e41f9881dd182dc1c59904ea9`, all plain release builds without
PGO. This is a selected-workload diagnostic, not the canonical scorecard or
a qualification result. Later changes on main are not measured here.

The host reported AMD EPYC 9V74, a four-core cgroup quota, 16 GiB memory
limit, and five allowed CPUs. Every arm was pinned to CPUs 0-3; outputs were
on overlayfs with 23.1 GiB free at the start. Per-link CPU and memory usage
were not measured because measurement cgroups were not delegated.

## Workloads and observations

The suite includes 12 generated workloads and captured ripgrep 15.1.0 debug
and release links. The generated cases cover chains of 9/61/201/2,000
objects, 300-TU C++ debug/debug-with-GC/release programs, a 1,200-member archive
at 1/25/100% extraction, 12,288 custom sections, and a 400-object shared
library. The opened-input inventory contains 4,003 files totaling
351,210,467 bytes, including runtime dependencies. The full large-C++ and
captured-application corpora were not downloaded. The large-C++ corpus
requires more disk and memory than this session provides.

Representative four-thread medians, in milliseconds:

| Workload | Bald | Wild | Mold |
|---|---:|---:|---:|
| 9-object chain | 3.18 | 2.81 | 4.26 |
| 2,000-object chain | 14.17 | 32.11 | 12.87 |
| C++ debug | 8.70 | 22.54 | 27.68 |
| ripgrep debug | 58.90 | 109.52 | 114.04 |
| ripgrep release | 52.92 | 61.24 | 67.17 |

All 56 comparisons, including losses and inconclusive rows, are in
`summary.csv`. At one thread, the unadjusted intervals favor Wild on the
9-object and 61-object chains and the 100%-extraction archive. These are
per-row observations; there is no Holm-adjusted suite-wide verdict.

Three identical-binary A/A controls at four threads failed to establish
parity within the required 1% margin:

| Workload | Copy/original paired ratio | Unadjusted 95% CI | Verdict |
|---|---:|---|---|
| 2,000-object chain | 0.929 | [0.819, 1.053] | inconclusive |
| C++ debug | 0.944 | [0.799, 1.115] | inconclusive |
| ripgrep debug | 0.959 | [0.902, 1.020] | inconclusive |

These controls do not satisfy the benchmark contract. The session is useful
for exercising the benchmark workflow and observing large differences, but
does not qualify precise performance claims or replace the published
scorecard. The raw data retain the outliers.

## Measurement and validation

There are 18 seeded, balanced rounds per workload at both one and four
threads: 1,512 timed comparison links, plus 108 timed A/A links. Every arm
uses `--no-fork`, a fresh output, warm inputs, and `BALD_CACHE=0`. The runner
uses the repository's `bench_exec` ready/go timing boundary, drains
descendants, rejects compiler interference, and waits for at most one other
busy CPU before every sample. The timeout is ten seconds.

Every timed output was verified: generated executables returned their
expected exit status, the shared library was loaded and its `score()` called,
and ripgrep passed version and exact search-output checks. Untimed provenance
links traced opened inputs for every workload and arm; all input hashes were
unchanged after the run. The report records binary/source hashes, host
controls, raw timings, arm orders, load, and input identities. Intervals use
the shared Student-t paired-log-ratio helper at 95%, without early stopping
or multiple-comparison adjustment.

## Saved files and reproduction

- `results.json.gz`: complete raw report, including A/A samples and input hashes.
- `summary.csv`: all per-row comparisons.
- `run.log.gz`: original console output.
- `run.py`, `prepare.sh`, `prepare-synthetic.sh`: original session scripts,
  preserved byte-for-byte; their hashes are in the report.
- `bald-env.sh`: the workspace-local toolchain activation script.
- `environment.json`: prepared workspace inventory; `published: false`
  records that a reusable named cloud environment was not published.

These scripts assume the original `/workspace` layout. They are campaign
artifacts, not a fresh-machine toolchain installer. Preparation requires
Rust 1.99.0 (Bald/Mold) and 1.98.0 (Wild), shared LLVM/Clang/LLD 22.1.8,
uv 0.12.8, managed Python 3.13.15, and `strace`. `bald-env.sh` activates the
local installations under `/workspace/tooling`; installing those tools or
publishing an environment snapshot is a separate step. The sandbox must
allow tracing for provenance, and preparation needs network access.

To repeat the historical run, use a clean checkout of the measured revision
at `/workspace/bald`, with these archived files first copied out to
`/workspace/bench-cloud` and `bald-env.sh` to `/workspace/tooling/bald-env.sh`.
`prepare.sh` rebuilds the pinned reference linkers, Bald, generated objects,
and the two ripgrep captures, using the measured checkout's helper scripts.
It regenerates `prepare-synthetic.sh` from that checkout's `bench-setup.sh`.
Use fresh capture and ripgrep target directories so Cargo actually invokes
the linker rather than reusing a previous build.

```sh
bash /workspace/bench-cloud/prepare.sh
source /workspace/tooling/bald-env.sh
uv run --managed-python --no-project python /workspace/bench-cloud/run.py
```

Run only after all builds finish. The runner overwrites the report and
summary in `/workspace/bench-cloud`, leaving this archived record intact.
The original compressed report also includes descriptive metadata added
after timing (CPU model, script hashes, confidence level and diagnostic
status); a rerun does not automatically add those fields.

Downloaded sources, corpus objects, captures, traces, link outputs and
toolchain binaries are excluded from this Git record. A prepared environment
snapshot can retain the compact corpus and captures for future sessions;
these files alone do not publish that snapshot.
