# All 84 cases

Ratios are paired geometric means; >1 favors Bald. Confidence intervals use
the runner's sequential-look error budget. Individual verdicts apply to one
case; family verdicts apply Holm adjustment over the complete 84-case suite.

| Workload | Output | Fork | Bald median ms | Mold median ms | Mold/Bald [CI] | Individual | Family |
|---|---|---|---:|---:|---:|---|---|
| blender-debug | fresh | no-fork | 1755.9 | 1683.5 | 0.979 [0.928, 1.033] | inconclusive | not established |
| blender-debug | fresh | fork | 1681.1 | 1675.0 | 0.990 [0.962, 1.019] | inconclusive | not established |
| blender-debug | reuse | no-fork | 1337.1 | 1543.9 | 1.171 [1.122, 1.221] | win | win |
| blender-debug | reuse | fork | 1219.8 | 1444.3 | 1.217 [1.128, 1.314] | win | win |
| blender-release | fresh | no-fork | 256.2 | 322.9 | 1.277 [1.196, 1.363] | win | win |
| blender-release | fresh | fork | 255.7 | 312.7 | 1.250 [1.159, 1.348] | win | win |
| blender-release | reuse | no-fork | 219.4 | 283.3 | 1.294 [1.232, 1.358] | win | win |
| blender-release | reuse | fork | 205.6 | 266.6 | 1.282 [1.211, 1.357] | win | win |
| clang-debug | fresh | no-fork | 3384.3 | 2842.8 | 0.834 [0.792, 0.878] | loss | loss |
| clang-debug | fresh | fork | 3140.2 | 2745.2 | 0.874 [0.831, 0.919] | loss | not established |
| clang-debug | reuse | no-fork | 2417.8 | 2592.4 | 1.060 [1.021, 1.101] | win | not established |
| clang-debug | reuse | fork | 2205.0 | 2495.6 | 1.173 [1.064, 1.293] | win | not established |
| clang-release | fresh | no-fork | 137.0 | 226.9 | 1.651 [1.603, 1.700] | win | win |
| clang-release | fresh | fork | 125.6 | 216.7 | 1.720 [1.663, 1.779] | win | win |
| clang-release | reuse | no-fork | 128.2 | 184.7 | 1.448 [1.372, 1.529] | win | win |
| clang-release | reuse | fork | 119.3 | 177.9 | 1.487 [1.427, 1.549] | win | win |
| clickhouse-debug | fresh | no-fork | 2893.6 | 2833.7 | 0.993 [0.951, 1.036] | inconclusive | not established |
| clickhouse-debug | fresh | fork | 2788.1 | 2660.6 | 0.952 [0.915, 0.991] | inconclusive | not established |
| clickhouse-debug | reuse | no-fork | 1867.5 | 2108.1 | 1.126 [1.104, 1.149] | win | win |
| clickhouse-debug | reuse | fork | 1707.3 | 2004.3 | 1.171 [1.088, 1.260] | win | win |
| clickhouse-release | fresh | no-fork | 773.9 | 904.1 | 1.171 [1.129, 1.215] | win | win |
| clickhouse-release | fresh | fork | 724.4 | 849.7 | 1.184 [1.131, 1.240] | win | win |
| clickhouse-release | reuse | no-fork | 641.8 | 737.4 | 1.146 [1.122, 1.170] | win | win |
| clickhouse-release | reuse | fork | 594.2 | 679.5 | 1.141 [1.107, 1.175] | win | win |
| firefox-debug | fresh | no-fork | 1528.5 | 1687.2 | 1.100 [1.079, 1.122] | win | win |
| firefox-debug | fresh | fork | 1434.5 | 1564.5 | 1.075 [1.028, 1.124] | win | not established |
| firefox-debug | reuse | no-fork | 1278.0 | 2095.3 | 1.634 [1.491, 1.790] | win | win |
| firefox-debug | reuse | fork | 1111.3 | 1563.8 | 1.444 [1.225, 1.702] | win | not established |
| firefox-release | fresh | no-fork | 326.7 | 372.9 | 1.184 [1.092, 1.284] | win | win |
| firefox-release | fresh | fork | 288.8 | 337.3 | 1.169 [1.136, 1.204] | win | win |
| firefox-release | reuse | no-fork | 305.8 | 415.2 | 1.395 [1.293, 1.505] | win | win |
| firefox-release | reuse | fork | 273.6 | 338.0 | 1.242 [1.203, 1.282] | win | win |
| godot-debug | fresh | no-fork | 942.9 | 746.5 | 0.794 [0.757, 0.834] | loss | loss |
| godot-debug | fresh | fork | 887.2 | 730.2 | 0.820 [0.790, 0.850] | loss | loss |
| godot-debug | reuse | no-fork | 616.0 | 645.9 | 1.107 [1.020, 1.201] | win | not established |
| godot-debug | reuse | fork | 546.7 | 609.4 | 1.121 [1.085, 1.158] | win | win |
| godot-release | fresh | no-fork | 140.6 | 178.4 | 1.281 [1.238, 1.326] | win | win |
| godot-release | fresh | fork | 125.8 | 172.3 | 1.376 [1.324, 1.430] | win | win |
| godot-release | reuse | no-fork | 103.3 | 151.5 | 1.469 [1.453, 1.486] | win | win |
| godot-release | reuse | fork | 92.5 | 143.7 | 1.529 [1.360, 1.719] | win | win |
| libmergedlo.so-debug | fresh | no-fork | 1011.3 | 1045.4 | 1.054 [0.991, 1.120] | inconclusive | not established |
| libmergedlo.so-debug | fresh | fork | 795.1 | 834.0 | 1.029 [0.964, 1.099] | inconclusive | not established |
| libmergedlo.so-debug | reuse | no-fork | 891.1 | 1206.9 | 1.352 [1.308, 1.397] | win | win |
| libmergedlo.so-debug | reuse | fork | 675.6 | 839.9 | 1.303 [1.199, 1.416] | win | win |
| libmergedlo.so-release | fresh | no-fork | 294.2 | 301.7 | 1.023 [1.008, 1.039] | inconclusive | not established |
| libmergedlo.so-release | fresh | fork | 264.1 | 260.5 | 0.991 [0.931, 1.056] | inconclusive | not established |
| libmergedlo.so-release | reuse | no-fork | 268.4 | 349.6 | 1.321 [1.178, 1.481] | win | win |
| libmergedlo.so-release | reuse | fork | 231.6 | 259.5 | 1.122 [1.082, 1.162] | win | win |
| pytorch-debug | fresh | no-fork | 1957.8 | 1895.3 | 0.993 [0.956, 1.031] | inconclusive | not established |
| pytorch-debug | fresh | fork | 1826.3 | 1745.6 | 0.947 [0.912, 0.983] | loss | not established |
| pytorch-debug | reuse | no-fork | 1253.9 | 2408.7 | 1.879 [1.714, 2.060] | win | win |
| pytorch-debug | reuse | fork | 1182.1 | 1766.0 | 1.493 [1.429, 1.560] | win | win |
| pytorch-release | fresh | no-fork | 197.4 | 275.7 | 1.437 [1.275, 1.620] | win | win |
| pytorch-release | fresh | fork | 176.1 | 254.5 | 1.438 [1.348, 1.534] | win | win |
| pytorch-release | reuse | no-fork | 178.4 | 334.1 | 1.878 [1.799, 1.960] | win | win |
| pytorch-release | reuse | fork | 155.6 | 253.3 | 1.643 [1.512, 1.786] | win | win |
| tensorflow-debug | fresh | no-fork | 6026.5 | 5764.2 | 0.952 [0.915, 0.991] | inconclusive | not established |
| tensorflow-debug | fresh | fork | 5652.4 | 5463.8 | 0.949 [0.909, 0.992] | inconclusive | not established |
| tensorflow-debug | reuse | no-fork | 4410.4 | 7463.2 | 1.707 [1.594, 1.828] | win | win |
| tensorflow-debug | reuse | fork | 4318.9 | 5814.8 | 1.349 [1.230, 1.478] | win | win |
| tensorflow-release | fresh | no-fork | 792.0 | 916.9 | 1.193 [1.132, 1.257] | win | win |
| tensorflow-release | fresh | fork | 747.2 | 880.1 | 1.180 [1.103, 1.262] | win | not established |
| tensorflow-release | reuse | no-fork | 673.3 | 1083.7 | 1.623 [1.530, 1.723] | win | win |
| tensorflow-release | reuse | fork | 636.3 | 863.7 | 1.357 [1.339, 1.375] | win | win |
| chrome-debug-x86_64 | fresh | no-fork | 3997.4 | 4007.2 | 1.012 [0.990, 1.034] | inconclusive | not established |
| chrome-debug-x86_64 | fresh | fork | 3119.6 | 3266.3 | 1.038 [1.009, 1.068] | inconclusive | not established |
| chrome-debug-x86_64 | reuse | no-fork | 3313.6 | 3771.0 | 1.136 [1.068, 1.208] | win | win |
| chrome-debug-x86_64 | reuse | fork | 2537.8 | 2816.7 | 1.121 [1.065, 1.179] | win | win |
| chrome-debug-arm64 | fresh | no-fork | 4221.3 | 4336.9 | 1.021 [0.997, 1.045] | inconclusive | not established |
| chrome-debug-arm64 | fresh | fork | 3491.3 | 3580.9 | 1.032 [1.017, 1.048] | win | not established |
| chrome-debug-arm64 | reuse | no-fork | 3708.6 | 3915.3 | 1.067 [1.017, 1.120] | win | not established |
| chrome-debug-arm64 | reuse | fork | 2937.6 | 3203.7 | 1.088 [1.052, 1.125] | win | not established |
| chrome-release-x86_64 | fresh | no-fork | 1041.0 | 1235.9 | 1.185 [1.139, 1.232] | win | win |
| chrome-release-x86_64 | fresh | fork | 996.2 | 1073.8 | 1.079 [1.045, 1.114] | win | win |
| chrome-release-x86_64 | reuse | no-fork | 897.0 | 1156.2 | 1.296 [1.240, 1.355] | win | win |
| chrome-release-x86_64 | reuse | fork | 849.8 | 998.8 | 1.174 [1.132, 1.218] | win | win |
| chrome-release-arm64 | fresh | no-fork | 1167.3 | 1397.3 | 1.194 [1.168, 1.221] | win | win |
| chrome-release-arm64 | fresh | fork | 1129.7 | 1237.5 | 1.101 [1.082, 1.119] | win | win |
| chrome-release-arm64 | reuse | no-fork | 1006.1 | 1308.7 | 1.295 [1.266, 1.326] | win | win |
| chrome-release-arm64 | reuse | fork | 961.4 | 1145.8 | 1.186 [1.167, 1.205] | win | win |
| firefox-debug-arm64 | fresh | no-fork | 1630.3 | 1802.6 | 1.109 [1.076, 1.143] | win | win |
| firefox-debug-arm64 | fresh | fork | 1530.1 | 1648.5 | 1.074 [1.031, 1.120] | win | not established |
| firefox-debug-arm64 | reuse | no-fork | 1286.7 | 2103.9 | 1.664 [1.576, 1.758] | win | win |
| firefox-debug-arm64 | reuse | fork | 1209.6 | 1721.3 | 1.426 [1.374, 1.480] | win | win |
