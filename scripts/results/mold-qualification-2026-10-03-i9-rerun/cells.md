| Workload | Output | Fork | Bald median | Mold median | Mold/Bald, 95% CI | Morning Mold/Bald | Verdict |
|---|---|---|---:|---:|---:|---:|---|
| clang-debug | fresh | no-fork | 2.544 s | 2.528 s | 0.994 [0.954, 1.211] | 0.875 | inconclusive |
| clang-debug | fresh | fork | 2.449 s | 2.420 s | 0.993 [0.953, 1.011] | 0.905 | inconclusive |
| clang-debug | reuse | no-fork | 2.340 s | 2.154 s | 0.933 [0.659, 1.190] | 0.785 | inconclusive |
| clang-debug | reuse | fork | 2.275 s | 2.179 s | 1.003 [0.701, 1.261] | 0.818 | inconclusive |
| clang-release | fresh | no-fork | 0.143 s | 0.185 s | 1.292 [1.278, 1.306] | 1.388 | win |
| clang-release | fresh | fork | 0.127 s | 0.185 s | 1.465 [1.319, 1.627] | 1.254 | win |
| clang-release | reuse | no-fork | 0.110 s | 0.158 s | 1.438 [1.325, 1.560] | 1.569 | win |
| clang-release | reuse | fork | 0.102 s | 0.169 s | 1.662 [1.466, 1.884] | 1.732 | win |
| clickhouse-debug (rerun) | fresh | no-fork | 2.229 s | 2.290 s | 1.065 [0.963, 1.159] | 0.946 | inconclusive |
| clickhouse-debug (rerun) | fresh | fork | 2.176 s | 1.987 s | 0.916 [0.906, 0.942] | 0.841 | loss |
| clickhouse-debug (rerun) | reuse | no-fork | 1.989 s | 1.699 s | 0.846 [0.727, 0.862] | 0.715 | loss |
| clickhouse-debug (rerun) | reuse | fork | 2.061 s | 1.647 s | 0.792 [0.602, 0.842] | 0.727 | loss |
| clickhouse-release | fresh | no-fork | 0.759 s | 0.796 s | 1.044 [1.017, 1.054] | 0.930 | win |
| clickhouse-release | fresh | fork | 0.746 s | 0.770 s | 1.035 [1.017, 1.046] | 0.919 | win |
| clickhouse-release | reuse | no-fork | 0.689 s | 0.714 s | 1.033 [1.009, 1.050] | 0.861 | win |
| clickhouse-release | reuse | fork | 0.680 s | 0.694 s | 1.024 [1.003, 1.053] | 0.871 | win |
| firefox-debug | fresh | no-fork | 1.365 s | 1.415 s | 1.038 [1.022, 1.045] | 0.933 | win |
| firefox-debug | fresh | fork | 1.337 s | 1.369 s | 1.023 [1.016, 1.042] | 0.946 | win |
| firefox-debug | reuse | no-fork | 1.297 s | 1.521 s | 1.195 [1.042, 1.418] | 1.102 | win |
| firefox-debug | reuse | fork | 1.269 s | 1.397 s | 1.094 [1.056, 1.120] | 1.019 | win |
| firefox-release | fresh | no-fork | 0.235 s | 0.291 s | 1.243 [1.141, 1.265] | 1.329 | win |
| firefox-release | fresh | fork | 0.232 s | 0.289 s | 1.232 [1.118, 1.315] | 1.413 | win |
| firefox-release | reuse | no-fork | 0.219 s | 0.302 s | 1.377 [1.375, 1.379] | 1.421 | win |
| firefox-release | reuse | fork | 0.214 s | 0.467 s | 2.009 [1.330, 3.034] | 1.349 | win |
| godot-debug | fresh | no-fork | 0.656 s | 0.659 s | 1.003 [0.948, 1.049] | 0.962 | inconclusive |
| godot-debug | fresh | fork | 0.741 s | 0.874 s | 1.139 [0.970, 1.393] | 0.950 | inconclusive |
| godot-debug | reuse | no-fork | 0.607 s | 0.655 s | 1.061 [0.844, 1.118] | 0.910 | inconclusive |
| godot-debug | reuse | fork | 0.581 s | 0.617 s | 1.061 [1.035, 1.115] | 0.873 | win |
| godot-release | fresh | no-fork | 0.148 s | 0.171 s | 1.348 [1.061, 2.590] | 1.402 | win |
| godot-release | fresh | fork | 0.112 s | 0.162 s | 1.445 [1.426, 1.463] | 1.420 | win |
| godot-release | reuse | no-fork | 0.094 s | 0.156 s | 1.674 [1.535, 1.826] | 1.493 | win |
| godot-release | reuse | fork | 0.200 s | 0.277 s | 1.423 [1.273, 1.591] | 1.632 | win |
| libmergedlo.so-debug | fresh | no-fork | 0.883 s | 0.836 s | 0.947 [0.935, 0.978] | 0.796 | loss |
| libmergedlo.so-debug | fresh | fork | 0.842 s | 0.823 s | 0.982 [0.960, 1.003] | 0.836 | inconclusive |
| libmergedlo.so-debug | reuse | no-fork | 0.706 s | 0.850 s | 1.202 [1.145, 1.244] | 1.037 | win |
| libmergedlo.so-debug | reuse | fork | 0.681 s | 0.832 s | 1.249 [1.168, 2.228] | 1.010 | win |
| libmergedlo.so-release | fresh | no-fork | 0.205 s | 0.240 s | 1.165 [1.137, 1.291] | 0.728 | win |
| libmergedlo.so-release | fresh | fork | 0.193 s | 0.231 s | 1.203 [1.176, 1.213] | 0.739 | win |
| libmergedlo.so-release | reuse | no-fork | 0.179 s | 0.251 s | 1.398 [1.356, 1.442] | 1.467 | win |
| libmergedlo.so-release | reuse | fork | 0.165 s | 0.231 s | 1.394 [1.382, 1.406] | 1.443 | win |
| pytorch-debug | fresh | no-fork | 1.371 s | 1.391 s | 1.028 [1.010, 1.404] | 0.961 | win |
| pytorch-debug | fresh | fork | 1.330 s | 1.346 s | 1.011 [1.001, 1.040] | 0.945 | win |
| pytorch-debug | reuse | no-fork | 1.176 s | 1.831 s | 1.555 [1.468, 1.647] | 1.225 | win |
| pytorch-debug | reuse | fork | 1.180 s | 1.743 s | 1.378 [1.164, 1.835] | 1.134 | win |
| pytorch-release | fresh | no-fork | 0.156 s | 0.210 s | 1.349 [1.279, 1.422] | 1.393 | win |
| pytorch-release | fresh | fork | 0.142 s | 0.197 s | 1.387 [1.319, 1.458] | 1.254 | win |
| pytorch-release | reuse | no-fork | 0.142 s | 0.213 s | 1.508 [1.423, 1.597] | 1.577 | win |
| pytorch-release | reuse | fork | 0.137 s | 0.215 s | 1.571 [1.550, 1.592] | 1.501 | win |
| tensorflow-debug (rerun) | fresh | no-fork | 5.348 s | 4.827 s | 0.931 [0.827, 1.091] | 0.921 | inconclusive |
| tensorflow-debug (rerun) | fresh | fork | 5.576 s | 4.471 s | 0.880 [0.687, 0.933] | 0.870 | loss |
| tensorflow-debug (rerun) | reuse | no-fork | 8.271 s | 14.403 s | 1.825 [1.213, 2.483] | 1.355 | win |
| tensorflow-release | fresh | no-fork | 0.715 s | 0.724 s | 1.025 [1.001, 1.037] | 0.927 | win |
| tensorflow-release | fresh | fork | 0.690 s | 0.709 s | 1.027 [1.016, 1.051] | 0.928 | win |
| tensorflow-release | reuse | no-fork | 0.631 s | 0.737 s | 1.168 [1.124, 1.224] | 1.073 | win |
| tensorflow-release | reuse | fork | 0.625 s | 0.699 s | 1.118 [1.101, 1.178] | 1.057 | win |
| chrome-debug-x86_64 | fresh | no-fork | 3.535 s | 4.311 s | 1.074 [1.013, 1.211] | 0.855 | win |
| chrome-debug-x86_64 | fresh | fork | 3.319 s | 3.656 s | 1.069 [1.022, 1.192] | 0.886 | win |
| chrome-debug-x86_64 | reuse | no-fork | 3.312 s | 3.587 s | 1.089 [0.927, 1.253] | 0.854 | inconclusive |
| chrome-debug-x86_64 | reuse | fork | 3.064 s | 4.066 s | 1.328 [1.309, 1.346] | 0.858 | win |
| chrome-release-x86_64 | fresh | no-fork | 1.254 s | 1.344 s | 1.066 [1.058, 1.096] | 1.072 | win |
| chrome-release-x86_64 | fresh | fork | 1.203 s | 1.321 s | 1.100 [1.090, 1.110] | 1.092 | win |
| chrome-release-x86_64 | reuse | no-fork | 1.242 s | 1.322 s | 1.065 [1.051, 1.087] | 1.027 | win |
| chrome-release-x86_64 | reuse | fork | 1.179 s | 1.309 s | 1.108 [1.084, 1.137] | 1.081 | win |
| chrome-release-arm64 | fresh | no-fork | 1.493 s | 1.635 s | 1.092 [1.078, 1.108] | 1.102 | win |
| chrome-release-arm64 | fresh | fork | 1.448 s | 1.610 s | 1.113 [1.099, 1.125] | 1.120 | win |
| chrome-release-arm64 | reuse | no-fork | 1.544 s | 1.609 s | 1.048 [1.031, 1.108] | 1.072 | win |
| chrome-release-arm64 | reuse | fork | 1.465 s | 1.567 s | 1.070 [1.049, 1.094] | 1.070 | win |
| firefox-debug-arm64 | fresh | no-fork | 1.469 s | 1.588 s | 1.087 [1.058, 1.103] | 1.031 | win |
| firefox-debug-arm64 | fresh | fork | 1.498 s | 1.563 s | 1.038 [0.758, 1.065] | 1.007 | inconclusive |
| firefox-debug-arm64 | reuse | no-fork | 1.377 s | 2.415 s | 1.753 [1.748, 1.759] | 1.076 | win |
| firefox-debug-arm64 | reuse | fork | 1.387 s | 1.575 s | 1.121 [0.838, 1.171] | 1.036 | inconclusive |
