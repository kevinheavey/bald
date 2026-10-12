#!/usr/bin/env bash
set -euo pipefail
source /workspace/tooling/bald-env.sh
cd /workspace/bald
root=/workspace/bench-cloud/startup-threads-2026-10-11
python "$root/check-identical.py" 2>&1 | tee "$root/identical.log"
python "$root/check-routing.py" 2>&1 | tee "$root/routing.log"
python scripts/check-linux-release-runtime.py --binary target/release/bald --llvm-library /workspace/tooling/llvm/usr/lib/llvm-22/lib/libLTO.so.22.1 --adapter target/release/build/bald-lto-built-d5e9695296f27bf1/out/libbald-lto-22.so 2>&1 | tee "$root/runtime.log"
python /workspace/bench-cloud/validate.py 2>&1 | tee "$root/validate.log"
