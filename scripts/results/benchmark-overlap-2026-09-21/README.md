# Consolidation candidate checks

Run from the repository root with a Wasm-capable Clang:

```sh
uv run --script scripts/results/benchmark-overlap-2026-09-21/reproduce.py \
  --clang clang-18 --output /tmp/benchmark-overlap-evidence.json
```

[evidence.json](evidence.json) records the checked report hashes, per-case
verdict counts, losses, instruction-guard flags, object/archive content overlap
for the application siblings, and newly compiled Wasm object sizes. The compiler
version and executable hash are retained. No new linker timings are taken.

The compiled source shapes reproduce default-scale `core-dense` and
`core-many-small` from `prepare-wasm-benchmarks.py`, and `dense` and `many-small`
from `wasm-backlog-corpus.py`, including their original optimization levels.
They are a controlled check on one compiler, not a recapture of external inputs.
Compilation uses a temporary directory and leaves no object corpus behind.

RISC-V `gp-pairs-4096` is removed from the maintained corpus after reviewing
its mechanism and 232 recorded comparison verdicts in five campaigns. It had
no recorded loss or guard failure there. The 512/16,384 endpoints and both
relaxation controls stay required. No samples, metrics, runtime checks, or
thread widths were reduced.

The other candidates were retained where evidence showed a production-path
distinction or a historical warning. See the [decision table](../../benchmark-overlap-audit.md)
for the results and limits. The archive-density warnings in particular rule
out a general policy of removing intermediate points.

`rga_fzf` and `rga_preproc` remain candidates, not completed removals: the
retained input corpus is unavailable on this host, and input overlap plus
matching competitive standings does not establish equivalent regression
sensitivity. A controlled replay remains outstanding.
