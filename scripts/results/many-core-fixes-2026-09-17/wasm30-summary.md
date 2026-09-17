# wasm many-core scorecard

53 workloads; 424 cells in each independent pass. 24/48 paired samples; 3 RSS samples; 4,000 bootstrap resamples.

Wins require a 95% interval below parity in both passes. Unsupported arms stay unavailable. Automatic policy and SMT are separate from matched physical-core scaling. Every Bald output is identical across widths and passes. LTO populations remain separate.

| Configuration | Competitor | Wins | Losses | Inconclusive | Unavailable |
|---|---|---:|---:|---:|---:|
| t1 | before | 0 | 2 | 51 | 0 |
| t1 | lld | 53 | 0 | 0 | 0 |
| t1 | reld | 0 | 0 | 0 | 53 |
| t1 | wild | 39 | 0 | 0 | 14 |
| t1 | wild-pgo | 39 | 0 | 0 | 14 |
| t4 | before | 2 | 0 | 51 | 0 |
| t4 | lld | 53 | 0 | 0 | 0 |
| t4 | reld | 0 | 0 | 0 | 53 |
| t4 | wild | 39 | 0 | 0 | 14 |
| t4 | wild-pgo | 39 | 0 | 0 | 14 |
| t8 | before | 2 | 0 | 51 | 0 |
| t8 | lld | 53 | 0 | 0 | 0 |
| t8 | reld | 0 | 0 | 0 | 53 |
| t8 | wild | 39 | 0 | 0 | 14 |
| t8 | wild-pgo | 39 | 0 | 0 | 14 |
| t16 | before | 2 | 0 | 51 | 0 |
| t16 | lld | 53 | 0 | 0 | 0 |
| t16 | reld | 0 | 0 | 0 | 53 |
| t16 | wild | 39 | 0 | 0 | 14 |
| t16 | wild-pgo | 39 | 0 | 0 | 14 |
| t32 | before | 2 | 1 | 50 | 0 |
| t32 | lld | 53 | 0 | 0 | 0 |
| t32 | reld | 0 | 0 | 0 | 53 |
| t32 | wild | 39 | 0 | 0 | 14 |
| t32 | wild-pgo | 39 | 0 | 0 | 14 |
| t48 | before | 2 | 1 | 50 | 0 |
| t48 | lld | 53 | 0 | 0 | 0 |
| t48 | reld | 0 | 0 | 0 | 53 |
| t48 | wild | 39 | 0 | 0 | 14 |
| t48 | wild-pgo | 39 | 0 | 0 | 14 |
| t96-smt | before | 12 | 0 | 41 | 0 |
| t96-smt | lld | 53 | 0 | 0 | 0 |
| t96-smt | reld | 0 | 0 | 0 | 53 |
| t96-smt | wild | 39 | 0 | 0 | 14 |
| t96-smt | wild-pgo | 39 | 0 | 0 | 14 |
| auto | before | 0 | 0 | 53 | 0 |
| auto | lld | 53 | 0 | 0 | 0 |
| auto | reld | 0 | 0 | 0 | 53 |
| auto | wild | 39 | 0 | 0 | 14 |
| auto | wild-pgo | 39 | 0 | 0 | 14 |

Confirmation geometric mean speedups, separated by compilation mode:

| Configuration | Competitor | Population | Comparable cells | Competitor/Bald [95% CI] |
|---|---|---|---:|---:|
| t1 | lld | non-lto | 51 | 2.945× [2.936, 2.958] |
| t1 | before | non-lto | 51 | 0.991× [0.988, 0.995] |
| t1 | wild | non-lto | 39 | 1.535× [1.529, 1.540] |
| t1 | wild-pgo | non-lto | 39 | 1.563× [1.556, 1.567] |
| t1 | lld | full-lto | 1 | 1.337× [1.331, 1.344] |
| t1 | before | full-lto | 1 | 1.002× [0.997, 1.004] |
| t1 | lld | thin-lto | 1 | 1.332× [1.328, 1.334] |
| t1 | before | thin-lto | 1 | 1.000× [0.997, 1.002] |
| t4 | lld | non-lto | 51 | 3.154× [3.132, 3.170] |
| t4 | before | non-lto | 51 | 1.001× [0.995, 1.010] |
| t4 | wild | non-lto | 39 | 1.451× [1.440, 1.457] |
| t4 | wild-pgo | non-lto | 39 | 1.454× [1.443, 1.461] |
| t4 | lld | full-lto | 1 | 1.339× [1.336, 1.345] |
| t4 | before | full-lto | 1 | 1.002× [1.000, 1.003] |
| t4 | lld | thin-lto | 1 | 1.279× [1.271, 1.286] |
| t4 | before | thin-lto | 1 | 1.003× [0.995, 1.008] |
| t8 | lld | non-lto | 51 | 3.266× [3.235, 3.276] |
| t8 | before | non-lto | 51 | 0.996× [0.990, 1.003] |
| t8 | wild | non-lto | 39 | 1.511× [1.494, 1.515] |
| t8 | wild-pgo | non-lto | 39 | 1.513× [1.495, 1.518] |
| t8 | lld | full-lto | 1 | 1.345× [1.340, 1.352] |
| t8 | before | full-lto | 1 | 1.001× [0.998, 1.004] |
| t8 | lld | thin-lto | 1 | 1.349× [1.324, 1.361] |
| t8 | before | thin-lto | 1 | 1.000× [0.992, 1.008] |
| t16 | lld | non-lto | 51 | 3.150× [3.123, 3.162] |
| t16 | before | non-lto | 51 | 1.002× [0.997, 1.010] |
| t16 | wild | non-lto | 39 | 1.598× [1.583, 1.604] |
| t16 | wild-pgo | non-lto | 39 | 1.605× [1.587, 1.609] |
| t16 | lld | full-lto | 1 | 1.346× [1.343, 1.350] |
| t16 | before | full-lto | 1 | 1.002× [0.999, 1.005] |
| t16 | lld | thin-lto | 1 | 1.336× [1.314, 1.341] |
| t16 | before | thin-lto | 1 | 0.996× [0.991, 1.009] |
| t32 | lld | non-lto | 51 | 3.026× [3.010, 3.035] |
| t32 | before | non-lto | 51 | 1.017× [1.013, 1.024] |
| t32 | wild | non-lto | 39 | 1.783× [1.773, 1.791] |
| t32 | wild-pgo | non-lto | 39 | 1.781× [1.771, 1.789] |
| t32 | lld | full-lto | 1 | 1.347× [1.342, 1.352] |
| t32 | before | full-lto | 1 | 0.999× [0.997, 1.002] |
| t32 | lld | thin-lto | 1 | 1.347× [1.337, 1.358] |
| t32 | before | thin-lto | 1 | 0.988× [0.982, 1.001] |
| t48 | lld | non-lto | 51 | 2.836× [2.822, 2.844] |
| t48 | before | non-lto | 51 | 1.024× [1.019, 1.029] |
| t48 | wild | non-lto | 39 | 2.048× [2.038, 2.056] |
| t48 | wild-pgo | non-lto | 39 | 2.052× [2.042, 2.060] |
| t48 | lld | full-lto | 1 | 1.348× [1.344, 1.354] |
| t48 | before | full-lto | 1 | 0.999× [0.996, 1.003] |
| t48 | lld | thin-lto | 1 | 1.362× [1.354, 1.371] |
| t48 | before | thin-lto | 1 | 1.010× [0.994, 1.014] |
| t96-smt | lld | non-lto | 51 | 2.506× [2.497, 2.514] |
| t96-smt | before | non-lto | 51 | 1.072× [1.068, 1.077] |
| t96-smt | wild | non-lto | 39 | 2.567× [2.556, 2.576] |
| t96-smt | wild-pgo | non-lto | 39 | 2.592× [2.581, 2.601] |
| t96-smt | lld | full-lto | 1 | 1.344× [1.340, 1.350] |
| t96-smt | before | full-lto | 1 | 1.000× [0.996, 1.002] |
| t96-smt | lld | thin-lto | 1 | 1.347× [1.338, 1.365] |
| t96-smt | before | thin-lto | 1 | 0.994× [0.981, 1.005] |
| auto | lld | non-lto | 51 | 3.451× [3.424, 3.461] |
| auto | before | non-lto | 51 | 1.002× [0.996, 1.009] |
| auto | wild | non-lto | 39 | 3.478× [3.450, 3.488] |
| auto | wild-pgo | non-lto | 39 | 3.491× [3.465, 3.504] |
| auto | lld | full-lto | 1 | 1.347× [1.344, 1.349] |
| auto | before | full-lto | 1 | 1.000× [0.998, 1.002] |
| auto | lld | thin-lto | 1 | 1.387× [1.378, 1.398] |
| auto | before | thin-lto | 1 | 1.006× [0.992, 1.019] |
