#!/usr/bin/env bash
set -euo pipefail
source /workspace/tooling/bald-env.sh
cd /workspace/bald
validation_root=/workspace/bench-cloud/args-copy-removal-2026-10-11
python "$validation_root/check-routing.py" 2>&1 | tee "$validation_root/routing.log"
python "$validation_root/check-identical.py" 2>&1 | tee "$validation_root/identical.log"
python scripts/check-linux-release-runtime.py \
  --binary target/release/bald \
  --llvm-library /workspace/tooling/llvm/usr/lib/llvm-22/lib/libLTO.so.22.1 \
  --adapter target/release/build/bald-lto-built-d5e9695296f27bf1/out/libbald-lto-22.so \
  2>&1 | tee "$validation_root/runtime.log"
python /workspace/bench-cloud/validate.py 2>&1 | tee "$validation_root/validate.log"
python scripts/check-crate-size.py
python scripts/check-wildcard-imports.py
git diff --check
