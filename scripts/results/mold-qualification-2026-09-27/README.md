# Full Mold qualification: 83 wins and 1 inconclusive of 84

Bald at commit `a2b67b64`, the shipped PGO build (`scripts/build-pgo.sh`,
sha256 `73415f6a...`), against Mold 2.42.1 (`99d79c42`) on all 21 workloads
of Mold's README benchmark, in fresh and reused output modes, with and
without fork: 84 cases. `--require-wins` fails on one case.

- Host: AMD EPYC 9454P (48 cores, 96 threads), Linux 6.8, ext4 outputs.
- Runner: `scripts/bench-large-cpp.py --require-wins` with rustup's `ld.lld`
  as the export reference, the same one as the 09-24 run; inputs verified
  against the pinned corpus manifest before and after. The run took 36 minutes.
- Geometric mean Mold/Bald ratio over the 84 cases: 1.446 (09-24: 1.439).
- Inconclusive: chrome-release-arm64, reused output, no fork,
  1.013 [0.963, 1.034] (09-24: 1.065). Closest wins: chrome-release-arm64
  reused fork 1.017, chrome-debug-arm64 reused no-fork 1.046,
  chrome-release-x86_64 reused 1.057 and 1.060.

[All 84 cases](cells.md), with the 09-24 ratio beside each.
[The report](qualification.json) keeps every sample, round order,
validation record and host control; its resolved-input listing is reduced to
per-arm file counts.

## What changed since 09-24

The 09-24 run measured a plain release build of `1d8d9843`. Since then,
chromium-arm64 debug stopped linking at all (fixed in `d900f8ea`) and
gigabyte fresh outputs prefault with eight workers (`2993443e`).

The Chrome release rows lost 5-9% relative to Mold. That loss is the PGO
profile, not the code: on chrome-release-x86_64 reused, 12 paired rounds give
plain `1d8d9843` 0.650 s, plain `a2b67b64` 0.652 s (1.000) and PGO
`a2b67b64` 0.675 s (1.051). Across other workloads the PGO build is mixed
against plain `a2b67b64` (8 paired rounds each):

| Workload | PGO/plain |
|---|---:|
| blender-release fresh | 0.922 |
| tensorflow-release fresh | 0.980 |
| chrome-release-x86_64 fresh | 0.999 |
| pytorch-debug fresh | 1.003 |
| clang-release fresh | 1.005 |
| godot-release reused | 1.014 |
| chrome-release-arm64 reused | 1.015 |
| firefox-release reused | 1.028 |
| chrome-debug-x86_64 fresh | 1.031 |

The PGO corpus and gate contain no Chrome-scale link.
