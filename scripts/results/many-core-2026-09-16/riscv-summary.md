# riscv many-core scorecard

19 workloads; 152 cells in each independent pass. 12/24 paired samples; 3 RSS samples; 4,000 bootstrap resamples.

Wins require a 95% interval below parity in both passes. Unsupported arms stay unavailable. Automatic policy and SMT are separate from matched physical-core scaling. Every Bald output is identical across widths and passes. LTO populations remain separate.

| Configuration | Competitor | Wins | Losses | Inconclusive | Unavailable |
|---|---|---:|---:|---:|---:|
| t1 | lld | 19 | 0 | 0 | 0 |
| t1 | mold | 18 | 0 | 0 | 1 |
| t1 | reld | 18 | 0 | 0 | 1 |
| t1 | wild | 18 | 0 | 0 | 1 |
| t1 | wild-pgo | 18 | 0 | 0 | 1 |
| t4 | lld | 19 | 0 | 0 | 0 |
| t4 | mold | 18 | 0 | 0 | 1 |
| t4 | reld | 15 | 0 | 3 | 1 |
| t4 | wild | 16 | 0 | 2 | 1 |
| t4 | wild-pgo | 15 | 0 | 3 | 1 |
| t8 | lld | 19 | 0 | 0 | 0 |
| t8 | mold | 18 | 0 | 0 | 1 |
| t8 | reld | 18 | 0 | 0 | 1 |
| t8 | wild | 18 | 0 | 0 | 1 |
| t8 | wild-pgo | 18 | 0 | 0 | 1 |
| t16 | lld | 19 | 0 | 0 | 0 |
| t16 | mold | 18 | 0 | 0 | 1 |
| t16 | reld | 18 | 0 | 0 | 1 |
| t16 | wild | 18 | 0 | 0 | 1 |
| t16 | wild-pgo | 18 | 0 | 0 | 1 |
| t32 | lld | 19 | 0 | 0 | 0 |
| t32 | mold | 17 | 0 | 1 | 1 |
| t32 | reld | 16 | 0 | 2 | 1 |
| t32 | wild | 18 | 0 | 0 | 1 |
| t32 | wild-pgo | 18 | 0 | 0 | 1 |
| t48 | lld | 19 | 0 | 0 | 0 |
| t48 | mold | 16 | 0 | 2 | 1 |
| t48 | reld | 16 | 0 | 2 | 1 |
| t48 | wild | 17 | 0 | 1 | 1 |
| t48 | wild-pgo | 16 | 0 | 2 | 1 |
| t96-smt | lld | 17 | 0 | 2 | 0 |
| t96-smt | mold | 14 | 2 | 2 | 1 |
| t96-smt | reld | 15 | 1 | 2 | 1 |
| t96-smt | wild | 15 | 1 | 2 | 1 |
| t96-smt | wild-pgo | 15 | 1 | 2 | 1 |
| auto | lld | 19 | 0 | 0 | 0 |
| auto | mold | 17 | 0 | 1 | 1 |
| auto | reld | 18 | 0 | 0 | 1 |
| auto | wild | 18 | 0 | 0 | 1 |
| auto | wild-pgo | 18 | 0 | 0 | 1 |

Confirmation geometric mean speedups, separated by compilation mode:

| Configuration | Competitor | Population | Comparable cells | Competitor/Bald [95% CI] |
|---|---|---|---:|---:|
| t1 | wild | non-lto | 18 | 1.457× [1.446, 1.470] |
| t1 | reld | non-lto | 18 | 1.459× [1.448, 1.474] |
| t1 | mold | non-lto | 18 | 1.677× [1.662, 1.699] |
| t1 | lld | non-lto | 19 | 3.792× [3.763, 3.825] |
| t1 | wild-pgo | non-lto | 18 | 1.474× [1.462, 1.487] |
| t4 | wild | non-lto | 18 | 1.436× [1.423, 1.445] |
| t4 | reld | non-lto | 18 | 1.378× [1.368, 1.388] |
| t4 | mold | non-lto | 18 | 1.667× [1.652, 1.689] |
| t4 | lld | non-lto | 19 | 4.190× [4.156, 4.221] |
| t4 | wild-pgo | non-lto | 18 | 1.429× [1.415, 1.439] |
| t8 | wild | non-lto | 18 | 1.389× [1.377, 1.396] |
| t8 | reld | non-lto | 18 | 1.339× [1.330, 1.348] |
| t8 | mold | non-lto | 18 | 1.718× [1.702, 1.738] |
| t8 | lld | non-lto | 19 | 4.200× [4.172, 4.221] |
| t8 | wild-pgo | non-lto | 18 | 1.393× [1.382, 1.403] |
| t16 | wild | non-lto | 18 | 1.321× [1.311, 1.330] |
| t16 | reld | non-lto | 18 | 1.277× [1.265, 1.283] |
| t16 | mold | non-lto | 18 | 1.670× [1.658, 1.691] |
| t16 | lld | non-lto | 19 | 3.840× [3.806, 3.856] |
| t16 | wild-pgo | non-lto | 18 | 1.319× [1.308, 1.327] |
| t32 | wild | non-lto | 18 | 1.233× [1.224, 1.242] |
| t32 | reld | non-lto | 18 | 1.201× [1.188, 1.207] |
| t32 | mold | non-lto | 18 | 1.567× [1.554, 1.586] |
| t32 | lld | non-lto | 19 | 3.187× [3.152, 3.207] |
| t32 | wild-pgo | non-lto | 18 | 1.231× [1.223, 1.243] |
| t48 | wild | non-lto | 18 | 1.233× [1.222, 1.245] |
| t48 | reld | non-lto | 18 | 1.206× [1.196, 1.215] |
| t48 | mold | non-lto | 18 | 1.525× [1.507, 1.539] |
| t48 | lld | non-lto | 19 | 2.668× [2.648, 2.691] |
| t48 | wild-pgo | non-lto | 18 | 1.238× [1.228, 1.250] |
| t96-smt | wild | non-lto | 18 | 1.587× [1.569, 1.599] |
| t96-smt | reld | non-lto | 18 | 1.573× [1.561, 1.587] |
| t96-smt | mold | non-lto | 18 | 1.488× [1.469, 1.503] |
| t96-smt | lld | non-lto | 19 | 2.347× [2.329, 2.361] |
| t96-smt | wild-pgo | non-lto | 18 | 1.601× [1.585, 1.613] |
| auto | wild | non-lto | 18 | 2.794× [2.772, 2.815] |
| auto | reld | non-lto | 18 | 2.752× [2.725, 2.769] |
| auto | mold | non-lto | 18 | 1.728× [1.706, 1.744] |
| auto | lld | non-lto | 19 | 3.971× [3.949, 3.991] |
| auto | wild-pgo | non-lto | 18 | 2.803× [2.783, 2.823] |
