# Per-case ARM AES Mold comparison

Mold/Bald ratios above 1 favor Bald. Intervals are individual 95% intervals;
family verdicts use the complete 84-comparison Holm adjustment.

| Case | Bald ms | Mold ms | Mold/Bald [95% CI] | Individual | Family | Previous family |
|---|---:|---:|---|---|---|---|
| blender-debug.ext4.fresh.no-fork | 1441.1 | 1837.7 | 1.249 [1.125, 1.386] | win | win | not established |
| blender-debug.ext4.fresh.fork | 1323.3 | 1673.3 | 1.240 [1.169, 1.316] | win | win | not established |
| blender-debug.ext4.reuse.no-fork | 1265.2 | 1507.7 | 1.189 [1.128, 1.254] | win | win | win |
| blender-debug.ext4.reuse.fork | 1160.9 | 1435.7 | 1.272 [1.180, 1.371] | win | win | win |
| blender-release.ext4.fresh.no-fork | 254.0 | 331.1 | 1.300 [1.260, 1.340] | win | win | win |
| blender-release.ext4.fresh.fork | 247.3 | 310.7 | 1.267 [1.201, 1.337] | win | win | win |
| blender-release.ext4.reuse.no-fork | 214.1 | 281.9 | 1.409 [1.153, 1.722] | win | win | win |
| blender-release.ext4.reuse.fork | 200.4 | 262.6 | 1.325 [1.255, 1.398] | win | win | win |
| clang-debug.ext4.fresh.no-fork | 2617.4 | 2872.2 | 1.097 [1.063, 1.132] | win | win | loss |
| clang-debug.ext4.fresh.fork | 2365.7 | 2750.4 | 1.173 [1.118, 1.231] | win | win | not established |
| clang-debug.ext4.reuse.no-fork | 2230.7 | 2609.3 | 1.156 [1.102, 1.214] | win | win | not established |
| clang-debug.ext4.reuse.fork | 2031.9 | 2524.2 | 1.243 [1.130, 1.368] | win | win | not established |
| clang-release.ext4.fresh.no-fork | 121.1 | 224.4 | 1.850 [1.774, 1.931] | win | win | win |
| clang-release.ext4.fresh.fork | 110.3 | 213.6 | 1.933 [1.867, 2.000] | win | win | win |
| clang-release.ext4.reuse.no-fork | 114.0 | 188.5 | 1.651 [1.603, 1.700] | win | win | win |
| clang-release.ext4.reuse.fork | 103.2 | 179.2 | 1.735 [1.718, 1.754] | win | win | win |
| clickhouse-debug.ext4.fresh.no-fork | 2496.0 | 2928.7 | 1.164 [1.107, 1.225] | win | win | not established |
| clickhouse-debug.ext4.fresh.fork | 2272.6 | 2761.3 | 1.216 [1.156, 1.279] | win | win | not established |
| clickhouse-debug.ext4.reuse.no-fork | 1676.9 | 2331.3 | 1.355 [1.178, 1.559] | win | win | win |
| clickhouse-debug.ext4.reuse.fork | 1537.7 | 1986.4 | 1.296 [1.185, 1.419] | win | win | win |
| clickhouse-release.ext4.fresh.no-fork | 720.0 | 908.4 | 1.326 [1.213, 1.449] | win | win | win |
| clickhouse-release.ext4.fresh.fork | 681.9 | 854.5 | 1.262 [1.168, 1.365] | win | win | win |
| clickhouse-release.ext4.reuse.no-fork | 610.1 | 749.7 | 1.223 [1.154, 1.296] | win | win | win |
| clickhouse-release.ext4.reuse.fork | 550.7 | 678.6 | 1.240 [1.206, 1.276] | win | win | win |
| firefox-debug.ext4.fresh.no-fork | 1359.4 | 1697.9 | 1.246 [1.198, 1.296] | win | win | win |
| firefox-debug.ext4.fresh.fork | 1282.6 | 1611.3 | 1.264 [1.158, 1.380] | win | win | not established |
| firefox-debug.ext4.reuse.no-fork | 1175.9 | 2226.2 | 1.892 [1.763, 2.031] | win | win | win |
| firefox-debug.ext4.reuse.fork | 1057.7 | 1632.4 | 1.515 [1.359, 1.689] | win | win | not established |
| firefox-release.ext4.fresh.no-fork | 315.6 | 377.7 | 1.181 [1.102, 1.267] | win | win | win |
| firefox-release.ext4.fresh.fork | 281.6 | 343.5 | 1.218 [1.208, 1.227] | win | win | win |
| firefox-release.ext4.reuse.no-fork | 295.9 | 421.3 | 1.422 [1.346, 1.503] | win | win | win |
| firefox-release.ext4.reuse.fork | 262.9 | 340.7 | 1.285 [1.242, 1.329] | win | win | win |
| godot-debug.ext4.fresh.no-fork | 706.0 | 777.4 | 1.089 [1.041, 1.139] | win | win | loss |
| godot-debug.ext4.fresh.fork | 629.3 | 748.2 | 1.182 [1.148, 1.216] | win | win | loss |
| godot-debug.ext4.reuse.no-fork | 568.4 | 643.8 | 1.128 [1.082, 1.176] | win | win | not established |
| godot-debug.ext4.reuse.fork | 506.8 | 607.3 | 1.197 [1.170, 1.225] | win | win | win |
| godot-release.ext4.fresh.no-fork | 127.2 | 185.7 | 1.437 [1.356, 1.523] | win | win | win |
| godot-release.ext4.fresh.fork | 108.8 | 172.3 | 1.597 [1.489, 1.712] | win | win | win |
| godot-release.ext4.reuse.no-fork | 102.2 | 151.8 | 1.477 [1.416, 1.539] | win | win | win |
| godot-release.ext4.reuse.fork | 89.8 | 140.0 | 1.507 [1.342, 1.691] | win | win | win |
| libmergedlo.so-debug.ext4.fresh.no-fork | 946.8 | 1062.8 | 1.129 [1.097, 1.162] | win | win | not established |
| libmergedlo.so-debug.ext4.fresh.fork | 717.6 | 859.0 | 1.185 [1.104, 1.271] | win | win | not established |
| libmergedlo.so-debug.ext4.reuse.no-fork | 870.5 | 1302.1 | 1.496 [1.409, 1.588] | win | win | win |
| libmergedlo.so-debug.ext4.reuse.fork | 641.2 | 842.3 | 1.310 [1.281, 1.339] | win | win | win |
| libmergedlo.so-release.ext4.fresh.no-fork | 302.8 | 303.5 | 0.998 [0.932, 1.068] | inconclusive | not established | not established |
| libmergedlo.so-release.ext4.fresh.fork | 261.5 | 260.9 | 1.004 [0.987, 1.021] | inconclusive | not established | not established |
| libmergedlo.so-release.ext4.reuse.no-fork | 259.4 | 352.3 | 1.341 [1.227, 1.465] | win | win | win |
| libmergedlo.so-release.ext4.reuse.fork | 224.2 | 265.5 | 1.181 [1.130, 1.234] | win | win | win |
| pytorch-debug.ext4.fresh.no-fork | 1552.0 | 1888.9 | 1.212 [1.169, 1.256] | win | win | not established |
| pytorch-debug.ext4.fresh.fork | 1464.9 | 1760.8 | 1.182 [1.129, 1.237] | win | win | not established |
| pytorch-debug.ext4.reuse.no-fork | 1160.9 | 2472.1 | 2.104 [1.877, 2.359] | win | win | win |
| pytorch-debug.ext4.reuse.fork | 1048.0 | 1788.9 | 1.654 [1.471, 1.860] | win | win | win |
| pytorch-release.ext4.fresh.no-fork | 170.3 | 286.3 | 1.699 [1.495, 1.930] | win | win | win |
| pytorch-release.ext4.fresh.fork | 150.2 | 257.6 | 1.724 [1.599, 1.857] | win | win | win |
| pytorch-release.ext4.reuse.no-fork | 153.3 | 360.6 | 2.388 [2.062, 2.764] | win | win | win |
| pytorch-release.ext4.reuse.fork | 128.9 | 256.4 | 1.988 [1.909, 2.071] | win | win | win |
| tensorflow-debug.ext4.fresh.no-fork | 5513.6 | 5818.1 | 1.048 [1.010, 1.088] | inconclusive | not established | not established |
| tensorflow-debug.ext4.fresh.fork | 5106.1 | 5523.6 | 1.067 [1.029, 1.106] | win | win | not established |
| tensorflow-debug.ext4.reuse.no-fork | 4299.5 | 7902.5 | 1.860 [1.691, 2.045] | win | win | win |
| tensorflow-debug.ext4.reuse.fork | 3822.2 | 5917.3 | 1.552 [1.421, 1.695] | win | win | win |
| tensorflow-release.ext4.fresh.no-fork | 751.4 | 922.4 | 1.252 [1.178, 1.332] | win | win | win |
| tensorflow-release.ext4.fresh.fork | 713.3 | 871.5 | 1.220 [1.169, 1.273] | win | win | not established |
| tensorflow-release.ext4.reuse.no-fork | 631.4 | 1095.9 | 1.735 [1.700, 1.770] | win | win | win |
| tensorflow-release.ext4.reuse.fork | 601.1 | 870.2 | 1.440 [1.391, 1.491] | win | win | win |
| chrome-debug-x86_64.ext4.fresh.no-fork | 3794.9 | 4095.3 | 1.100 [1.058, 1.145] | win | win | not established |
| chrome-debug-x86_64.ext4.fresh.fork | 2998.1 | 3282.8 | 1.084 [1.051, 1.119] | win | win | not established |
| chrome-debug-x86_64.ext4.reuse.no-fork | 3136.8 | 3793.4 | 1.199 [1.138, 1.263] | win | win | win |
| chrome-debug-x86_64.ext4.reuse.fork | 2407.2 | 2834.2 | 1.201 [1.135, 1.271] | win | win | win |
| chrome-debug-arm64.ext4.fresh.no-fork | 3975.7 | 4394.7 | 1.093 [1.048, 1.139] | win | win | not established |
| chrome-debug-arm64.ext4.fresh.fork | 3214.3 | 3625.2 | 1.121 [1.101, 1.142] | win | win | not established |
| chrome-debug-arm64.ext4.reuse.no-fork | 3532.8 | 3936.3 | 1.126 [1.081, 1.173] | win | win | not established |
| chrome-debug-arm64.ext4.reuse.fork | 2798.1 | 3164.3 | 1.134 [1.080, 1.191] | win | win | not established |
| chrome-release-x86_64.ext4.fresh.no-fork | 1013.7 | 1248.8 | 1.226 [1.185, 1.269] | win | win | win |
| chrome-release-x86_64.ext4.fresh.fork | 965.2 | 1092.5 | 1.134 [1.108, 1.160] | win | win | win |
| chrome-release-x86_64.ext4.reuse.no-fork | 908.8 | 1170.0 | 1.293 [1.219, 1.372] | win | win | win |
| chrome-release-x86_64.ext4.reuse.fork | 852.9 | 1001.7 | 1.165 [1.101, 1.232] | win | win | win |
| chrome-release-arm64.ext4.fresh.no-fork | 1165.5 | 1404.8 | 1.205 [1.179, 1.232] | win | win | win |
| chrome-release-arm64.ext4.fresh.fork | 1105.3 | 1247.8 | 1.131 [1.098, 1.165] | win | win | win |
| chrome-release-arm64.ext4.reuse.no-fork | 1028.5 | 1313.7 | 1.253 [1.127, 1.393] | win | win | win |
| chrome-release-arm64.ext4.reuse.fork | 959.4 | 1156.4 | 1.204 [1.179, 1.230] | win | win | win |
| firefox-debug-arm64.ext4.fresh.no-fork | 1382.3 | 1862.8 | 1.342 [1.273, 1.414] | win | win | win |
| firefox-debug-arm64.ext4.fresh.fork | 1333.6 | 1685.6 | 1.266 [1.218, 1.316] | win | win | not established |
| firefox-debug-arm64.ext4.reuse.no-fork | 1191.8 | 2272.5 | 1.855 [1.606, 2.142] | win | win | win |
| firefox-debug-arm64.ext4.reuse.fork | 1107.2 | 1706.5 | 1.557 [1.410, 1.718] | win | win | win |
