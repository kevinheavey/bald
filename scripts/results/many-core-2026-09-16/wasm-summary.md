# wasm many-core scorecard

53 workloads; 424 cells in each independent pass. 12/24 paired samples; 3 RSS samples; 4,000 bootstrap resamples.

Wins require a 95% interval below parity in both passes. Unsupported arms stay unavailable. Automatic policy and SMT are separate from matched physical-core scaling. Every Bald output is identical across widths and passes. LTO populations remain separate.

| Configuration | Competitor | Wins | Losses | Inconclusive | Unavailable |
|---|---|---:|---:|---:|---:|
| t1 | lld | 53 | 0 | 0 | 0 |
| t1 | reld | 0 | 0 | 0 | 53 |
| t1 | wild | 39 | 0 | 0 | 14 |
| t1 | wild-pgo | 39 | 0 | 0 | 14 |
| t4 | lld | 53 | 0 | 0 | 0 |
| t4 | reld | 0 | 0 | 0 | 53 |
| t4 | wild | 38 | 0 | 1 | 14 |
| t4 | wild-pgo | 38 | 0 | 1 | 14 |
| t8 | lld | 53 | 0 | 0 | 0 |
| t8 | reld | 0 | 0 | 0 | 53 |
| t8 | wild | 39 | 0 | 0 | 14 |
| t8 | wild-pgo | 39 | 0 | 0 | 14 |
| t16 | lld | 53 | 0 | 0 | 0 |
| t16 | reld | 0 | 0 | 0 | 53 |
| t16 | wild | 39 | 0 | 0 | 14 |
| t16 | wild-pgo | 39 | 0 | 0 | 14 |
| t32 | lld | 53 | 0 | 0 | 0 |
| t32 | reld | 0 | 0 | 0 | 53 |
| t32 | wild | 39 | 0 | 0 | 14 |
| t32 | wild-pgo | 39 | 0 | 0 | 14 |
| t48 | lld | 53 | 0 | 0 | 0 |
| t48 | reld | 0 | 0 | 0 | 53 |
| t48 | wild | 39 | 0 | 0 | 14 |
| t48 | wild-pgo | 39 | 0 | 0 | 14 |
| t96-smt | lld | 51 | 2 | 0 | 0 |
| t96-smt | reld | 0 | 0 | 0 | 53 |
| t96-smt | wild | 37 | 0 | 2 | 14 |
| t96-smt | wild-pgo | 37 | 0 | 2 | 14 |
| auto | lld | 53 | 0 | 0 | 0 |
| auto | reld | 0 | 0 | 0 | 53 |
| auto | wild | 39 | 0 | 0 | 14 |
| auto | wild-pgo | 39 | 0 | 0 | 14 |

Confirmation geometric mean speedups, separated by compilation mode:

| Configuration | Competitor | Population | Comparable cells | Competitor/Bald [95% CI] |
|---|---|---|---:|---:|
| t1 | lld | non-lto | 51 | 3.011× [2.997, 3.022] |
| t1 | wild | non-lto | 39 | 1.554× [1.548, 1.560] |
| t1 | wild-pgo | non-lto | 39 | 1.583× [1.577, 1.589] |
| t1 | lld | full-lto | 1 | 1.341× [1.337, 1.345] |
| t1 | lld | thin-lto | 1 | 1.331× [1.325, 1.337] |
| t4 | lld | non-lto | 51 | 3.245× [3.216, 3.255] |
| t4 | wild | non-lto | 39 | 1.468× [1.458, 1.475] |
| t4 | wild-pgo | non-lto | 39 | 1.471× [1.460, 1.478] |
| t4 | lld | full-lto | 1 | 1.339× [1.336, 1.346] |
| t4 | lld | thin-lto | 1 | 1.275× [1.267, 1.290] |
| t8 | lld | non-lto | 51 | 3.314× [3.291, 3.328] |
| t8 | wild | non-lto | 39 | 1.526× [1.518, 1.534] |
| t8 | wild-pgo | non-lto | 39 | 1.529× [1.521, 1.538] |
| t8 | lld | full-lto | 1 | 1.343× [1.340, 1.352] |
| t8 | lld | thin-lto | 1 | 1.360× [1.336, 1.372] |
| t16 | lld | non-lto | 51 | 3.222× [3.202, 3.233] |
| t16 | wild | non-lto | 39 | 1.615× [1.606, 1.623] |
| t16 | wild-pgo | non-lto | 39 | 1.627× [1.615, 1.634] |
| t16 | lld | full-lto | 1 | 1.341× [1.338, 1.345] |
| t16 | lld | thin-lto | 1 | 1.360× [1.342, 1.384] |
| t32 | lld | non-lto | 51 | 3.005× [2.992, 3.019] |
| t32 | wild | non-lto | 39 | 1.756× [1.749, 1.766] |
| t32 | wild-pgo | non-lto | 39 | 1.769× [1.759, 1.778] |
| t32 | lld | full-lto | 1 | 1.346× [1.344, 1.350] |
| t32 | lld | thin-lto | 1 | 1.359× [1.345, 1.378] |
| t48 | lld | non-lto | 51 | 2.798× [2.781, 2.808] |
| t48 | wild | non-lto | 39 | 2.002× [1.991, 2.012] |
| t48 | wild-pgo | non-lto | 39 | 2.014× [2.004, 2.025] |
| t48 | lld | full-lto | 1 | 1.349× [1.346, 1.354] |
| t48 | lld | thin-lto | 1 | 1.361× [1.344, 1.372] |
| t96-smt | lld | non-lto | 51 | 2.322× [2.272, 2.334] |
| t96-smt | wild | non-lto | 39 | 2.357× [2.302, 2.369] |
| t96-smt | wild-pgo | non-lto | 39 | 2.376× [2.320, 2.393] |
| t96-smt | lld | full-lto | 1 | 1.347× [1.344, 1.353] |
| t96-smt | lld | thin-lto | 1 | 1.365× [1.336, 1.375] |
| auto | lld | non-lto | 51 | 3.468× [3.448, 3.483] |
| auto | wild | non-lto | 39 | 3.503× [3.481, 3.519] |
| auto | wild-pgo | non-lto | 39 | 3.534× [3.513, 3.548] |
| auto | lld | full-lto | 1 | 1.343× [1.332, 1.351] |
| auto | lld | thin-lto | 1 | 1.382× [1.353, 1.400] |
