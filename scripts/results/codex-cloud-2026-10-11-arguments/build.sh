#!/usr/bin/env bash
set -euo pipefail
source /workspace/tooling/bald-env.sh
cd /workspace/bald
# Use unchanged cached release libraries; receipts.json records their hashes.
rustc --edition=2024 -C opt-level=3 -C lto=thin -C codegen-units=1 \
  -C debuginfo=line-tables-only -C target-feature=+crt-static -C relocation-model=pic \
  -L dependency=target/release/deps \
  --extern bald_args=target/release/deps/libbald_args-3c19cbccd50c65f5.rlib \
  --extern bald_response=target/release/deps/libbald_response-c5594f8987449b0c.rlib \
  --extern bald_bumpalloc=target/release/deps/libbald_bumpalloc-3e8ba15f3a51dd0e.rlib \
  /workspace/bench-cloud/args-2026-10-11/probe.rs \
  -o /workspace/bench-cloud/args-2026-10-11/probe
