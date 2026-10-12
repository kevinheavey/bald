#!/usr/bin/env bash
set -euo pipefail
source /workspace/tooling/bald-env.sh
cd /workspace/bald
root=/workspace/bench-cloud/args-paths-2026-10-11
python "$root/end-to-end-matrix.py" --label revised-gate \
 --before "$root/baseline/bald" --after /workspace/bald/target/release/bald \
 --cases chain-9,chain-61,chain-9-relative --blocks 16 --rounds-per-block 16 \
 --threads 1,4 --two-arm --cpu-limit 2 2>&1 | tee "$root/revised-gate.log"
