#!/usr/bin/env bash
set -euo pipefail
source /workspace/tooling/bald-env.sh
root=/workspace/bench-cloud/startup-threads-2026-10-11
python "$root/matrix.py" --label calibration-cpu2-fresh --before /tmp/bald-startup-cloud-20261011/before/bald --after /tmp/bald-startup-cloud-20261011/before/bald --cases chain-9 --blocks 128 --rounds-per-block 64 --threads 1 --two-arm --calibration --cpu-limit 2 2>&1 | tee "$root/calibration-cpu2-fresh.log"
python "$root/matrix.py" --label small-reference-confirmation-cpu2-fresh --before /tmp/bald-startup-cloud-20261011/before/bald --after /tmp/bald-startup-cloud-20261011/after1/bald --cases chain-9,chain-61,chain-201 --blocks 32 --rounds-per-block 32 --threads 1 --cpu-limit 2 2>&1 | tee "$root/small-reference-confirmation-cpu2-fresh.log"
