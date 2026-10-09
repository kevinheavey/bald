| Workload | Output | Fork | Bald | Mold 2.42.1 | Mold 3.0.0 | 2.42.1/Bald | 3.0.0/Bald, 95% CI | Verdict vs 3.0.0 |
|---|---|---|---:|---:|---:|---:|---:|---|
| clang-debug | fresh | no-fork | 1.879 s | 3.016 s | 2.557 s | 1.601 | 1.361 [1.301, 1.422] | win |
| clang-debug | fresh | fork | 1.735 s | 2.755 s | 2.535 s | 1.566 | 1.450 [1.284, 1.638] | win |
| clang-debug | reuse | no-fork | 1.700 s | 2.604 s | 2.160 s | 1.520 | 1.271 [1.262, 1.279] | win |
| clang-debug | reuse | fork | 1.581 s | 2.403 s | 2.009 s | 1.507 | 1.271 [1.265, 1.277] | win |
| clang-release | fresh | no-fork | 0.095 s | 0.175 s | 0.171 s | 1.839 | 1.804 [1.781, 1.826] | win |
| clang-release | fresh | fork | 0.093 s | 0.173 s | 0.172 s | 1.864 | 1.860 [1.817, 1.904] | win |
| clang-release | reuse | no-fork | 0.106 s | 0.167 s | 0.166 s | 1.577 | 1.570 [1.507, 1.635] | win |
| clang-release | reuse | fork | 0.094 s | 0.164 s | 0.154 s | 1.747 | 1.648 [1.518, 1.790] | win |
| clickhouse-debug | fresh | no-fork | 1.704 s | 2.514 s | 3.238 s | 1.471 | 1.924 [1.206, 3.077] | win |
| clickhouse-debug | fresh | fork | 1.650 s | 2.203 s | 2.065 s | 1.186 | 1.157 [0.843, 1.274] | inconclusive |
| clickhouse-debug | reuse | no-fork | 1.626 s | 1.978 s | 1.772 s | 1.243 | 1.105 [0.758, 1.387] | inconclusive |
| clickhouse-debug | reuse | fork | 1.544 s | 1.896 s | 2.257 s | 1.204 | 1.456 [1.213, 1.566] | win |
| clickhouse-release | fresh | no-fork | 0.676 s | 0.776 s | 0.756 s | 1.161 | 1.136 [1.079, 1.173] | win |
| clickhouse-release | fresh | fork | 0.655 s | 0.749 s | 0.742 s | 1.155 | 1.112 [0.638, 1.151] | inconclusive |
| clickhouse-release | reuse | no-fork | 0.629 s | 0.714 s | 0.697 s | 1.143 | 1.128 [1.083, 1.142] | win |
| clickhouse-release | reuse | fork | 0.601 s | 0.690 s | 0.680 s | 1.141 | 1.145 [1.100, 1.166] | win |
| firefox-debug | fresh | no-fork | 1.174 s | 1.359 s | 1.372 s | 1.158 | 1.164 [1.155, 1.237] | win |
| firefox-debug | fresh | fork | 1.161 s | 1.355 s | 1.338 s | 1.172 | 1.146 [1.130, 1.199] | win |
| firefox-debug | reuse | no-fork | 1.119 s | 1.504 s | 1.432 s | 1.344 | 1.280 [1.273, 1.288] | win |
| firefox-debug | reuse | fork | 1.068 s | 1.357 s | 1.342 s | 1.254 | 1.258 [1.196, 1.340] | win |
| firefox-release | fresh | no-fork | 0.222 s | 0.310 s | 0.312 s | 1.396 | 1.405 [1.394, 1.416] | win |
| firefox-release | fresh | fork | 0.246 s | 0.324 s | 0.315 s | 1.320 | 1.278 [1.259, 1.410] | win |
| firefox-release | reuse | no-fork | 0.211 s | 0.328 s | 0.333 s | 1.549 | 1.575 [1.544, 1.606] | win |
| firefox-release | reuse | fork | 0.224 s | 0.323 s | 0.312 s | 1.442 | 1.391 [1.363, 1.419] | win |
| godot-debug | fresh | no-fork | 0.516 s | 0.651 s | 0.634 s | 1.247 | 1.244 [1.205, 1.272] | win |
| godot-debug | fresh | fork | 0.507 s | 0.630 s | 0.633 s | 1.244 | 1.263 [1.170, 2.674] | win |
| godot-debug | reuse | no-fork | 0.490 s | 0.595 s | 0.585 s | 1.223 | 1.200 [1.152, 1.211] | win |
| godot-debug | reuse | fork | 0.491 s | 0.567 s | 0.575 s | 1.155 | 1.156 [1.154, 2.709] | win |
| godot-release | fresh | no-fork | 0.095 s | 0.149 s | 0.152 s | 1.562 | 1.593 [1.566, 1.620] | win |
| godot-release | fresh | fork | 0.097 s | 0.152 s | 0.154 s | 1.572 | 1.594 [1.510, 1.684] | win |
| godot-release | reuse | no-fork | 0.083 s | 0.138 s | 0.149 s | 1.664 | 1.789 [1.702, 1.879] | win |
| godot-release | reuse | fork | 0.080 s | 0.136 s | 0.142 s | 1.700 | 1.772 [1.672, 1.878] | win |
| libmergedlo.so-debug | fresh | no-fork | 0.748 s | 0.819 s | 0.809 s | 1.098 | 1.077 [1.053, 1.121] | win |
| libmergedlo.so-debug | fresh | fork | 0.711 s | 0.814 s | 0.802 s | 1.156 | 1.132 [1.089, 1.173] | win |
| libmergedlo.so-debug | reuse | no-fork | 0.725 s | 0.851 s | 0.843 s | 1.181 | 1.158 [1.149, 2.177] | win |
| libmergedlo.so-debug | reuse | fork | 0.679 s | 0.808 s | 0.808 s | 1.187 | 1.187 [1.162, 1.490] | win |
| libmergedlo.so-release | fresh | no-fork | 0.193 s | 0.230 s | 0.229 s | 1.196 | 1.192 [1.073, 1.230] | win |
| libmergedlo.so-release | fresh | fork | 0.184 s | 0.227 s | 0.221 s | 1.192 | 1.200 [1.111, 1.235] | win |
| libmergedlo.so-release | reuse | no-fork | 0.175 s | 0.237 s | 0.239 s | 1.350 | 1.361 [1.337, 1.386] | win |
| libmergedlo.so-release | reuse | fork | 0.158 s | 0.239 s | 0.238 s | 1.519 | 1.502 [1.140, 1.565] | win |
| pytorch-debug | fresh | no-fork | 1.232 s | 1.409 s | 1.365 s | 1.174 | 1.099 [0.756, 1.323] | inconclusive |
| pytorch-debug | fresh | fork | 1.096 s | 1.412 s | 1.307 s | 1.284 | 1.207 [1.156, 1.276] | win |
| pytorch-debug | reuse | no-fork | 1.040 s | 2.093 s | 2.165 s | 1.945 | 2.044 [1.705, 2.450] | win |
| pytorch-debug | reuse | fork | 0.983 s | 1.901 s | 1.808 s | 1.898 | 1.783 [1.422, 2.236] | win |
| pytorch-release | fresh | no-fork | 0.131 s | 0.198 s | 0.199 s | 1.511 | 1.517 [1.499, 1.536] | win |
| pytorch-release | fresh | fork | 0.127 s | 0.196 s | 0.191 s | 1.508 | 1.517 [1.196, 1.567] | win |
| pytorch-release | reuse | no-fork | 0.126 s | 0.215 s | 0.215 s | 1.709 | 1.709 [1.677, 1.742] | win |
| pytorch-release | reuse | fork | 0.113 s | 0.192 s | 0.192 s | 1.697 | 1.699 [1.670, 1.728] | win |
| tensorflow-debug | fresh | no-fork | 4.278 s | 4.646 s | 4.468 s | 1.097 | 1.081 [0.720, 1.129] | inconclusive |
| tensorflow-debug | fresh | fork | 3.942 s | 5.129 s | 4.702 s | 1.286 | 1.130 [0.997, 1.309] | inconclusive |
| tensorflow-debug | reuse | no-fork | 8.887 s | 14.528 s | 25.671 s | 1.808 | 2.234 [1.221, 4.902] | win |
| tensorflow-debug | reuse | fork | 18.323 s | 18.135 s | 20.177 s | 1.286 | 0.995 [0.610, 2.352] | inconclusive |
| tensorflow-release | fresh | no-fork | 0.567 s | 0.722 s | 0.694 s | 1.285 | 1.230 [1.170, 1.261] | win |
| tensorflow-release | fresh | fork | 0.563 s | 0.707 s | 0.670 s | 1.250 | 1.190 [1.174, 1.229] | win |
| tensorflow-release | reuse | no-fork | 0.581 s | 0.743 s | 0.719 s | 1.278 | 1.236 [1.211, 1.253] | win |
| tensorflow-release | reuse | fork | 0.574 s | 0.690 s | 0.687 s | 1.199 | 1.197 [1.177, 1.250] | win |
| chrome-debug-x86_64 | fresh | no-fork | 3.313 s | 4.288 s | 4.294 s | 1.287 | 1.303 [1.095, 1.327] | win |
| chrome-debug-x86_64 | fresh | fork | 3.269 s | 4.317 s | 4.256 s | 1.320 | 1.302 [1.291, 1.313] | win |
| chrome-debug-x86_64 | reuse | no-fork | 3.085 s | 4.384 s | 4.356 s | 1.421 | 1.412 [1.403, 1.420] | win |
| chrome-debug-x86_64 | reuse | fork | 3.142 s | 3.803 s | 4.105 s | 1.134 | 1.119 [1.086, 1.319] | win |
| chrome-release-x86_64 | fresh | no-fork | 1.102 s | 1.336 s | 1.311 s | 1.215 | 1.195 [1.176, 1.203] | win |
| chrome-release-x86_64 | fresh | fork | 1.079 s | 1.326 s | 1.292 s | 1.230 | 1.204 [1.104, 1.927] | win |
| chrome-release-x86_64 | reuse | no-fork | 0.998 s | 1.320 s | 1.674 s | 1.322 | 1.627 [1.273, 2.079] | win |
| chrome-release-x86_64 | reuse | fork | 0.996 s | 1.300 s | 1.644 s | 1.305 | 1.607 [1.285, 2.010] | win |
| chrome-release-arm64 | fresh | no-fork | 1.287 s | 1.641 s | 1.526 s | 1.276 | 1.196 [1.149, 1.211] | win |
| chrome-release-arm64 | fresh | fork | 1.281 s | 1.603 s | 1.499 s | 1.271 | 1.162 [1.147, 1.773] | win |
| chrome-release-arm64 | reuse | no-fork | 1.203 s | 2.002 s | 1.894 s | 1.634 | 1.545 [1.284, 1.859] | win |
| chrome-release-arm64 | reuse | fork | 1.195 s | 1.633 s | 1.480 s | 1.367 | 1.229 [1.190, 1.272] | win |
| firefox-debug-arm64 | fresh | no-fork | 1.279 s | 1.589 s | 1.545 s | 1.225 | 1.209 [0.792, 1.244] | inconclusive |
| firefox-debug-arm64 | fresh | fork | 1.246 s | 1.517 s | 1.538 s | 1.209 | 1.211 [0.940, 1.264] | inconclusive |
| firefox-debug-arm64 | reuse | no-fork | 1.207 s | 1.678 s | 1.643 s | 1.395 | 1.348 [1.290, 1.376] | win |
| firefox-debug-arm64 | reuse | fork | 1.191 s | 1.529 s | 1.515 s | 1.275 | 1.275 [1.219, 1.312] | win |
| chrome-debug-arm64 | fresh | no-fork | 3.700 s¹ | — | 4.353 s | — | 1.174 [1.112, 1.297] | win |
| chrome-debug-arm64 | fresh | fork | 3.449 s¹ | — | 4.750 s | — | 1.375 [1.302, 1.453] | win |
| chrome-debug-arm64 | reuse | no-fork | 3.548 s¹ | — | 4.338 s | — | 1.148 [1.129, 1.368] | win |
| chrome-debug-arm64 | reuse | fork | 3.289 s¹ | — | 4.655 s | — | 1.415 [1.406, 1.425] | win |

| blender-debug | fresh | no-fork | 1.063 s² | — | 1.299 s | — | 1.225 [1.184, 1.241] | win |
| blender-debug | fresh | fork | 1.005 s² | — | 1.289 s | — | 1.265 [1.246, 1.322] | win |
| blender-debug | reuse | no-fork | 1.031 s² | — | 1.198 s | — | 1.167 [1.157, 1.169] | win |
| blender-debug | reuse | fork | 0.965 s² | — | 1.181 s | — | 1.212 [1.206, 1.232] | win |
| blender-release | fresh | no-fork | 0.174 s² | — | 0.250 s | — | 1.437 [1.423, 1.450] | win |
| blender-release | fresh | fork | 0.181 s² | — | 0.245 s | — | 1.357 [1.356, 1.358] | win |
| blender-release | reuse | no-fork | 0.154 s² | — | 0.237 s | — | 1.535 [1.525, 1.545] | win |
| blender-release | reuse | fork | 0.149 s² | — | 0.242 s | — | 1.620 [1.538, 1.707] | win |

¹ Separate run: Bald PGO `cfc36e40`; Mold 2.42.1 refuses this workload.
² Separate run: Bald PGO `3eb24e54`, with `libjack.so.0` from Ubuntu's `libjack-jackd2-0` 1.9.21 through `--runtime-library-dir`.
