#!/bin/bash
set -euo pipefail
export PATH=/root/.cargo/bin:/root/.local/bin:$PATH
while systemctl is-active --quiet bald-arm-20261013-stream-screen; do sleep 5; done
r=/home/user/bald-arm-20261013-evidence
python3 - <<'CHECK'
import json
from pathlib import Path
p=json.load(open('/home/user/bald-arm-20261013-evidence/nul-screen.json'))
assert p['complete'] and len(p['cells'])==12
ratios=[c['candidate_over_base'] for c in p['cells']]
assert any(hi<.99 for _,lo,hi in ratios), 'No meaningful established discovery benefit'
assert not any(lo>1.01 for _,lo,hi in ratios), 'Discovery regression'
CHECK
uv run --python 3.13 python /home/user/bald-lo-evidence/run-fixed.py /home/user/bald-arm-20261013 --inputs /home/user/reference/large-cpp/bench --bald "$r/bald-nul" --rival control="$r/bald-control" --rival mold=/home/user/reference/mold/target/release/mold --reference /root/.rustup/toolchains/1.99.0-aarch64-unknown-linux-gnu/lib/rustlib/aarch64-unknown-linux-gnu/bin/gcc-ld/ld.lld --workload libmergedlo.so-release --workload clang-release --workload clang-debug --workload blender-release --workload godot-release --workload tensorflow-release --workload tensorflow-debug --filesystem ext4 --settle 1.5 --output-root "$r/nul-qualified-out" --json "$r/nul-qualified.json" > "$r/nul-qualified.log" 2>&1
uv run --python 3.13 python /home/user/bald-arm-20261013-small.py > "$r/nul-small.log" 2>&1
