# Text-stub comment and blank-line fixes, 2026-10-10

The baseline is `d81c0e3b94e699f0baa59ac76dfc2d4573989b36`. Both binaries were built with
`scripts/build-release.sh -p bald`; their SHA-256 identities and the candidate
source-diff hash are recorded in [measurements.json](measurements.json).

## Correctness

Four new regressions all failed against the baseline and pass with the fix:

- Blank lines and whole-line comments must preserve export/reexport blocks.
- Trailing comments must not alter the document version, install name, numeric
  versions, architecture lists, or `exports:` section recognition.
- Comments in multiline lists must not become export names or change bracket
  nesting, including quotes and commas inside comment text.
- Hashes inside quoted paths and symbols must remain literal.

The record scanner already tracked quotes and comments. It now exposes comment
boundaries so records can remove comment text. Ordinary records still borrow
the input; only records containing comments use a temporary string. Newlines
are retained inside multiline lists. Empty records do not reset parser state.

Validation: 27 reader tests and 79 Mach-O integration tests passed (106 total).
Clippy with warnings denied, workspace formatting, the 599-crate size guard,
and wildcard-import checks passed. This is targeted validation, not a rerun of
all workspace tests. No first-party source crate exceeds 1,000 lines.

## Performance

The existing 500-object / 4,500-export synthetic Mach-O text-stub corpus was
measured against the baseline. This is a targeted reader check, not a canonical
application scorecard. Both arms produced the same output bytes; LLVM inspected
the image and its defined consumer symbol. Cross-format output was not executed.
All traced regular-file input identities were unchanged; see [inputs.json](inputs.json).

Callgrind, one worker, `--no-fork --threads=1`, cache disabled:

| Baseline instructions | Candidate instructions | Change |
| ---: | ---: | ---: |
| 4,973,085 | 4,958,290 | -0.298% |

Wall timing: warm inputs, fresh ext4 outputs, cache disabled, default fork in
both arms, identical output removal before each invocation, four warmup pairs,
then 120 balanced AB/BA rounds (240 samples per arm). No compiler or profiling
process ran concurrently with the timed comparisons. Median times were
10.726 ms before and 10.548 ms after.
The paired geometric before/after ratio was 1.01516, with a 95% Student-t
interval of [1.00171, 1.02880]. The repository's 1% practical-margin
verdict is **inconclusive**. No slowdown was observed; this interval does not
establish a speedup above 1% or parity within 1%.

Raw samples, balanced rounds, commands, environment and host controls are in
[measurements.json](measurements.json). Function-level counts are in
[before-instructions.txt](before-instructions.txt) and
[after-instructions.txt](after-instructions.txt). [measure.py](measure.py)
captures the experiment and requires the existing machine-local corpus and
saved binary snapshots under `/tmp/bald-more-bugs`.
