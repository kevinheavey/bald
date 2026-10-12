#!/usr/bin/env bash
set -euo pipefail
source /workspace/tooling/bald-env.sh
r=/workspace/bench-cloud/cpu-startup-2026-10-11
python "$r/common-inode.py" --label common-calibration --calibration --blocks 64 --rounds 32 --cpu-limit 1 > "$r/common-calibration.log" 2>&1
python "$r/common-inode.py" --label common-small --blocks 128 --rounds 64 --cpu-limit 1 > "$r/common-small.log" 2>&1
python "$r/common-inode.py" --label common-corpus --blocks 8 --rounds 8 --threads 1,4 --cpu-limit 2 --cases chain-9,chain-61,chain-201,chain-2000,cpp-debug,cpp-debug-gc,cpp-release,archive-01-percent,archive-25-percent,archive-100-percent,custom-sections-12288,shared-library-400,ripgrep-debug,ripgrep-release,chain-9-relative,chain-2000-relative > "$r/common-corpus.log" 2>&1
