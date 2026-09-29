# Cold-input links (2026-09-27)

`scripts/bench-cold-inputs.py` on the Mold README corpus, ext4 outputs,
default fork mode, `BALD_CACHE=off`. Before every timed link the workload's
own input files are evicted with `POSIX_FADV_DONTNEED`; `mincore` found 0% of
them resident in every run. Ratios are the median paired ratio with a paired
bootstrap 95% interval.

## The MADV_RANDOM regression

`009aa7e7` (still advising large links' mapped inputs `MADV_RANDOM`) against
the shipped `a86fd2f8`, three rounds ([report](madv-random-before-after.json)):

| Workload | 009aa7e7 | a86fd2f8 | New/old |
|---|---:|---:|---:|
| Firefox release | 1.461 s | 0.427 s | 0.294 [0.271, 0.298] |
| Clang release | 0.705 s | 0.134 s | 0.192 [0.189, 0.195] |

With `--fail-above 1.05` and the arms swapped, the harness flags the old
build (`SLOWER`, exit 1).

## Against Mold

The shipped `a86fd2f8` against Mold 2.42.1, six rounds, default workloads
([report](bald-vs-mold.json)):

| Workload | Bald | Mold | Mold/Bald |
|---|---:|---:|---:|
| Clang debug | 2.567 s | 3.514 s | 1.384 [1.337, 1.459] |
| Firefox release | 0.427 s | 0.474 s | 1.093 [1.013, 1.180] |
| Chrome release x86-64 | 0.963 s | 1.065 s | 1.112 [1.056, 1.161] |
| Geometric mean | | | 1.190 [1.153, 1.229] |
