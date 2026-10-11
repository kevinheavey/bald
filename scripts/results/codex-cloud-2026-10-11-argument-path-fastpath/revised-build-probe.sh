#!/usr/bin/env bash
set -euo pipefail
source /workspace/tooling/bald-env.sh
cd /workspace/bald
root=/workspace/bench-cloud/args-paths-2026-10-11
# Build the full package library graph; building only bald-args changes feature unification.
env -u RUSTFLAGS -u RUSTC_WRAPPER -u RUSTC_WORKSPACE_WRAPPER cargo build --release --locked -p bald --lib
python - <<'CHECK'
import hashlib,json
from pathlib import Path
r=Path('/workspace/bench-cloud/args-paths-2026-10-11')
for item in json.loads((r/'revised-probe-receipts.json').read_text())['artifacts']:
    p=Path(item['path'])
    if p.suffix == '.rlib':
        assert hashlib.sha256(p.read_bytes()).hexdigest() == item['sha256'], f'Stale library: {p}'
CHECK
rustc --edition=2024 -C opt-level=3 -C lto=thin -C codegen-units=1 \
  -C debuginfo=line-tables-only -C target-feature=+crt-static -C relocation-model=pic \
  -L dependency=target/release/deps \
  --extern bald_args=target/release/deps/libbald_args-3c19cbccd50c65f5.rlib \
  --extern bald_args_diagnostics=target/release/deps/libbald_args_diagnostics-beebe5996b5e80bd.rlib \
  --extern bald_response=target/release/deps/libbald_response-c5594f8987449b0c.rlib \
  --extern bald_bumpalloc=target/release/deps/libbald_bumpalloc-3e8ba15f3a51dd0e.rlib \
  "$root/probe.rs" -o "$root/rebuilt-after-probe"
# Original measured probes stay intact. Adapt paths and regenerate receipts for other toolchains.
