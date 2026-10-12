#!/usr/bin/env bash
set -euo pipefail
source /workspace/tooling/bald-env.sh
r=/workspace/bench-cloud/cpu-startup-2026-10-11
snap=/tmp/bald-cpu-replicas-20261011
python "$r/precision-matrix.py" --label replica-calibration-cpu2 --before "$snap/copy00/before/bald" --after "$snap/copy01/before/bald" --cases chain-9 --blocks 128 --rounds-per-block 64 --threads 1 --two-arm --calibration --cpu-limit 2 > "$r/replica-calibration-cpu2.log" 2>&1
python "$r/precision-matrix.py" --label replica-precision-cpu2 --before "$snap/copy00/before/bald" --after "$snap/copy00/after1/bald" --reference-directory "$snap/copy00" --cases chain-9 --blocks 256 --rounds-per-block 32 --threads 1 --cpu-limit 2 > "$r/replica-precision-cpu2.log" 2>&1
