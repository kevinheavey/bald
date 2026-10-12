#!/usr/bin/env bash
set -euo pipefail
source /workspace/tooling/bald-env.sh
cd /workspace/bald
root=/workspace/bench-cloud/cpu-startup-2026-10-11
python "$root/check-identical.py" > "$root/identical.log" 2>&1
python "$root/check-routing.py" > "$root/routing.log" 2>&1
python "$root/check-cache.py" > "$root/cache.log" 2>&1
python scripts/check-linux-release-runtime.py --binary target/release/bald --llvm-library /workspace/tooling/llvm/usr/lib/llvm-22/lib/libLTO.so.22.1 --adapter target/release/build/bald-lto-built-d5e9695296f27bf1/out/libbald-lto-22.so > "$root/runtime.log" 2>&1
python /workspace/bench-cloud/validate.py > "$root/validate.log" 2>&1
