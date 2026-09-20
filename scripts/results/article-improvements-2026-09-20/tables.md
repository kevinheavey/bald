# Measured comparisons

Baseline/candidate > 1 favors the candidate. Intervals are pointwise paired-bootstrap 95% intervals.

## final-worker-policy

| Workload / filesystem / mode | Baseline ms | Candidate ms | Baseline/candidate [95% interval] |
|---|---:|---:|---:|
| clang-release.ext4.fresh.tauto | 233.4 | 231.0 | 1.021 [0.919, 1.113] |
| clang-release.ext4.reuse.tauto | 251.5 | 254.2 | 0.992 [0.965, 1.018] |
| clang-release.tmpfs.fresh.tauto | 232.9 | 229.4 | 0.996 [0.940, 1.048] |
| clang-release.tmpfs.reuse.tauto | 224.6 | 229.0 | 0.988 [0.968, 1.009] |
| godot-debug.ext4.fresh.tauto | 1199.1 | 1141.6 | 1.049 [1.026, 1.066] |
| godot-debug.ext4.reuse.tauto | 946.3 | 860.2 | 1.097 [1.049, 1.129] |
| godot-debug.tmpfs.fresh.tauto | 890.1 | 838.3 | 1.061 [1.033, 1.097] |
| godot-debug.tmpfs.reuse.tauto (superseded; external load) | 810.6 | 730.2 | 1.115 [1.094, 1.153] |

## final-worker-repeat

| Workload / filesystem / mode | Baseline ms | Candidate ms | Baseline/candidate [95% interval] |
|---|---:|---:|---:|
| godot-debug.tmpfs.reuse.tauto | 836.1 | 756.8 | 1.101 [1.045, 1.125] |

## final-pgo-article

| Workload / filesystem / mode | Baseline ms | Candidate ms | Baseline/candidate [95% interval] |
|---|---:|---:|---:|
| clang-release.ext4.fresh.tauto | 209.5 | 232.6 | 0.909 [0.819, 1.153] |
| clang-release.ext4.reuse.tauto | 223.7 | 224.1 | 0.984 [0.894, 1.039] |
| blender-release.ext4.fresh.tauto | 436.7 | 479.8 | 0.943 [0.875, 0.998] |
| blender-release.ext4.reuse.tauto | 404.9 | 410.6 | 0.990 [0.964, 1.131] |
| godot-debug.ext4.fresh.tauto | 1193.5 | 1128.9 | 1.057 [1.031, 1.094] |
| godot-debug.ext4.reuse.tauto | 939.3 | 890.4 | 1.051 [0.950, 1.104] |
| blender-debug.ext4.fresh.tauto | 1732.2 | 1733.5 | 1.000 [0.962, 1.023] |
| blender-debug.ext4.reuse.tauto | 1858.4 | 1867.8 | 0.995 [0.984, 1.013] |

## blender-pgo-confirmation

| Workload / filesystem / mode | Baseline ms | Candidate ms | Baseline/candidate [95% interval] |
|---|---:|---:|---:|
| blender-release.ext4.fresh.tauto | 468.5 | 448.8 | 1.033 [1.004, 1.095] |

## blender-pgo-prior

| Workload / filesystem / mode | Baseline ms | Candidate ms | Baseline/candidate [95% interval] |
|---|---:|---:|---:|
| blender-release.ext4.fresh.tauto | 440.1 | 445.7 | 0.999 [0.973, 1.037] |

