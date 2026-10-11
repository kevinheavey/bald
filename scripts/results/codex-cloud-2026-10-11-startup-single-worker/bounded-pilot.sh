#!/usr/bin/env bash
set -euo pipefail
source /workspace/tooling/bald-env.sh
root=/workspace/bench-cloud/startup-threads-2026-10-11
python "$root/matrix.py" --label bounded-corpus-pilot --before /tmp/bald-startup-cloud-20261011/before/bald --after /tmp/bald-startup-cloud-20261011/after1/bald --cases chain-9,chain-61,chain-201,chain-2000,cpp-debug,cpp-debug-gc,cpp-release,archive-01-percent,archive-25-percent,archive-100-percent,custom-sections-12288,shared-library-400,ripgrep-debug,ripgrep-release,chain-9-relative,chain-2000-relative --blocks 8 --rounds-per-block 8 --threads 1,4 --two-arm --cpu-limit 2 2>&1 | tee "$root/bounded-corpus-pilot.log"
