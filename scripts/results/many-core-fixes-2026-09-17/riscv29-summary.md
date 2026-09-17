# riscv many-core scorecard

19 workloads; 152 cells in each independent pass. 24/48 paired samples; 3 RSS samples; 4,000 bootstrap resamples.

Wins require a 95% interval below parity in both passes. Unsupported arms stay unavailable. Automatic policy and SMT are separate from matched physical-core scaling. Every Bald output is identical across widths and passes. LTO populations remain separate.

| Configuration | Competitor | Wins | Losses | Inconclusive | Unavailable |
|---|---|---:|---:|---:|---:|
| t1 | before | 10 | 0 | 9 | 0 |
| t1 | lld | 19 | 0 | 0 | 0 |
| t1 | mold | 18 | 0 | 0 | 1 |
| t1 | reld | 18 | 0 | 0 | 1 |
| t1 | wild | 18 | 0 | 0 | 1 |
| t1 | wild-pgo | 18 | 0 | 0 | 1 |
| t4 | before | 15 | 0 | 4 | 0 |
| t4 | lld | 19 | 0 | 0 | 0 |
| t4 | mold | 18 | 0 | 0 | 1 |
| t4 | reld | 18 | 0 | 0 | 1 |
| t4 | wild | 18 | 0 | 0 | 1 |
| t4 | wild-pgo | 18 | 0 | 0 | 1 |
| t8 | before | 12 | 0 | 7 | 0 |
| t8 | lld | 19 | 0 | 0 | 0 |
| t8 | mold | 18 | 0 | 0 | 1 |
| t8 | reld | 18 | 0 | 0 | 1 |
| t8 | wild | 18 | 0 | 0 | 1 |
| t8 | wild-pgo | 18 | 0 | 0 | 1 |
| t16 | before | 8 | 0 | 11 | 0 |
| t16 | lld | 19 | 0 | 0 | 0 |
| t16 | mold | 18 | 0 | 0 | 1 |
| t16 | reld | 18 | 0 | 0 | 1 |
| t16 | wild | 18 | 0 | 0 | 1 |
| t16 | wild-pgo | 18 | 0 | 0 | 1 |
| t32 | before | 12 | 2 | 5 | 0 |
| t32 | lld | 19 | 0 | 0 | 0 |
| t32 | mold | 18 | 0 | 0 | 1 |
| t32 | reld | 18 | 0 | 0 | 1 |
| t32 | wild | 18 | 0 | 0 | 1 |
| t32 | wild-pgo | 18 | 0 | 0 | 1 |
| t48 | before | 19 | 0 | 0 | 0 |
| t48 | lld | 19 | 0 | 0 | 0 |
| t48 | mold | 18 | 0 | 0 | 1 |
| t48 | reld | 18 | 0 | 0 | 1 |
| t48 | wild | 18 | 0 | 0 | 1 |
| t48 | wild-pgo | 18 | 0 | 0 | 1 |
| t96-smt | before | 14 | 0 | 5 | 0 |
| t96-smt | lld | 19 | 0 | 0 | 0 |
| t96-smt | mold | 17 | 0 | 1 | 1 |
| t96-smt | reld | 18 | 0 | 0 | 1 |
| t96-smt | wild | 18 | 0 | 0 | 1 |
| t96-smt | wild-pgo | 18 | 0 | 0 | 1 |
| auto | before | 17 | 0 | 2 | 0 |
| auto | lld | 19 | 0 | 0 | 0 |
| auto | mold | 18 | 0 | 0 | 1 |
| auto | reld | 18 | 0 | 0 | 1 |
| auto | wild | 18 | 0 | 0 | 1 |
| auto | wild-pgo | 18 | 0 | 0 | 1 |

Confirmation geometric mean speedups, separated by compilation mode:

| Configuration | Competitor | Population | Comparable cells | Competitor/Bald [95% CI] |
|---|---|---|---:|---:|
| t1 | wild | non-lto | 18 | 1.548× [1.543, 1.556] |
| t1 | reld | non-lto | 18 | 1.550× [1.543, 1.560] |
| t1 | mold | non-lto | 18 | 1.746× [1.732, 1.759] |
| t1 | lld | non-lto | 19 | 4.029× [4.011, 4.043] |
| t1 | wild-pgo | non-lto | 18 | 1.560× [1.552, 1.566] |
| t1 | before | non-lto | 19 | 1.057× [1.050, 1.063] |
| t4 | wild | non-lto | 18 | 1.584× [1.578, 1.589] |
| t4 | reld | non-lto | 18 | 1.522× [1.517, 1.527] |
| t4 | mold | non-lto | 18 | 1.699× [1.691, 1.712] |
| t4 | lld | non-lto | 19 | 4.660× [4.644, 4.675] |
| t4 | wild-pgo | non-lto | 18 | 1.574× [1.568, 1.581] |
| t4 | before | non-lto | 19 | 1.080× [1.075, 1.085] |
| t8 | wild | non-lto | 18 | 1.488× [1.482, 1.494] |
| t8 | reld | non-lto | 18 | 1.438× [1.432, 1.444] |
| t8 | mold | non-lto | 18 | 1.652× [1.640, 1.661] |
| t8 | lld | non-lto | 19 | 4.532× [4.512, 4.546] |
| t8 | wild-pgo | non-lto | 18 | 1.489× [1.483, 1.495] |
| t8 | before | non-lto | 19 | 1.059× [1.054, 1.063] |
| t16 | wild | non-lto | 18 | 1.384× [1.378, 1.391] |
| t16 | reld | non-lto | 18 | 1.343× [1.336, 1.347] |
| t16 | mold | non-lto | 18 | 1.572× [1.559, 1.584] |
| t16 | lld | non-lto | 19 | 4.047× [4.028, 4.062] |
| t16 | wild-pgo | non-lto | 18 | 1.382× [1.377, 1.389] |
| t16 | before | non-lto | 19 | 1.054× [1.047, 1.062] |
| t32 | wild | non-lto | 18 | 1.378× [1.373, 1.383] |
| t32 | reld | non-lto | 18 | 1.343× [1.338, 1.348] |
| t32 | mold | non-lto | 18 | 1.518× [1.508, 1.528] |
| t32 | lld | non-lto | 19 | 3.574× [3.559, 3.587] |
| t32 | wild-pgo | non-lto | 18 | 1.377× [1.372, 1.381] |
| t32 | before | non-lto | 19 | 1.106× [1.101, 1.111] |
| t48 | wild | non-lto | 18 | 1.557× [1.551, 1.564] |
| t48 | reld | non-lto | 18 | 1.530× [1.521, 1.536] |
| t48 | mold | non-lto | 18 | 1.622× [1.610, 1.632] |
| t48 | lld | non-lto | 19 | 3.361× [3.344, 3.377] |
| t48 | wild-pgo | non-lto | 18 | 1.560× [1.553, 1.569] |
| t48 | before | non-lto | 19 | 1.248× [1.242, 1.256] |
| t96-smt | wild | non-lto | 18 | 1.813× [1.790, 1.826] |
| t96-smt | reld | non-lto | 18 | 1.803× [1.782, 1.815] |
| t96-smt | mold | non-lto | 18 | 1.676× [1.661, 1.692] |
| t96-smt | lld | non-lto | 19 | 2.685× [2.663, 2.704] |
| t96-smt | wild-pgo | non-lto | 18 | 1.828× [1.810, 1.841] |
| t96-smt | before | non-lto | 19 | 1.169× [1.158, 1.184] |
| auto | wild | non-lto | 18 | 3.129× [3.111, 3.143] |
| auto | reld | non-lto | 18 | 3.093× [3.077, 3.110] |
| auto | mold | non-lto | 18 | 1.933× [1.922, 1.949] |
| auto | lld | non-lto | 19 | 4.441× [4.430, 4.459] |
| auto | wild-pgo | non-lto | 18 | 3.157× [3.140, 3.175] |
| auto | before | non-lto | 19 | 1.109× [1.104, 1.114] |
