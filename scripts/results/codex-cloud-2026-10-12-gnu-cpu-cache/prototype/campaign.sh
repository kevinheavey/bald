#!/usr/bin/env bash
set -euo pipefail
source /workspace/tooling/bald-env.sh
root=/workspace/bench-cloud/cpu-startup-2026-10-11
for cpus in 1 2; do
 python "$root/matrix.py" --label calibration-cpu$cpus --before /tmp/bald-cpu-cloud-20261011/before/bald --after /tmp/bald-cpu-cloud-20261011/before/bald --cases chain-9 --blocks 128 --rounds-per-block 64 --threads 1 --two-arm --calibration --cpu-limit "$cpus" > "$root/calibration-cpu$cpus.log" 2>&1
 python "$root/matrix.py" --label small-confirmation-cpu$cpus --before /tmp/bald-cpu-cloud-20261011/before/bald --after /tmp/bald-cpu-cloud-20261011/after1/bald --cases chain-9,chain-61,chain-201 --blocks 32 --rounds-per-block 32 --threads 1 --cpu-limit "$cpus" > "$root/small-confirmation-cpu$cpus.log" 2>&1
done
 python "$root/matrix.py" --label corpus-pilot --before /tmp/bald-cpu-cloud-20261011/before/bald --after /tmp/bald-cpu-cloud-20261011/after1/bald --cases chain-9,chain-61,chain-201,chain-2000,cpp-debug,cpp-debug-gc,cpp-release,archive-01-percent,archive-25-percent,archive-100-percent,custom-sections-12288,shared-library-400,ripgrep-debug,ripgrep-release,chain-9-relative,chain-2000-relative --blocks 8 --rounds-per-block 8 --threads 1,4 --two-arm --cpu-limit 2 > "$root/corpus-pilot.log" 2>&1
