#!/bin/bash
set -euo pipefail
export PATH=/root/.cargo/bin:/root/.local/bin:$PATH
while systemctl is-active --quiet bald-arm-outline-qualify; do sleep 5; done
cd /home/user/bald-lo
uv run --python 3.13 python - <<'PY'
import json,sys
sys.path.insert(0,'scripts')
from bench_stats import holm,one_sided_p
base='/home/user/bald-arm-outline-evidence/'
r=json.load(open(base+'qualified.json'));assert r['complete'] and not r['failures'] and len(r['cells'])==24
values=[v for c in r['cells'] for v in c['rival_over_bald'].values()]
for f in ['confirm64.json','clang-confirm256.json']:
 c=json.load(open(base+f))['cells'][0];v={a:[s['ms'] for s in c['samples'] if s['arm']==a] for a in ['base','candidate']};values.append({'p':one_sided_p(v['candidate'],v['base'])})
assert len(values)==50 and not any(holm([v['p']['loss'] for v in values]))
assert holm([v['p']['win'] for v in values])[-2]
assert json.load(open(base+'safety-summary.json'))['passes_stricter_gate']
PY
mkdir -p /home/user/bald-arm-current-seed /home/user/bald-arm-current-seed-evidence
tar -xf /home/user/bald-arm-current-seed-base.tar -C /home/user/bald-arm-current-seed
ln -s /home/user/bald-lo/scripts /home/user/bald-arm-current-seed/scripts
cd /home/user/bald-arm-current-seed
export CARGO_TARGET_DIR=/home/user/bald-arm-current-seed-target
cargo build --release -p bald > /home/user/bald-arm-current-seed-evidence/control-build.log 2>&1
cp "$CARGO_TARGET_DIR/release/bald" /home/user/bald-arm-current-seed-evidence/bald-control
git apply /home/user/prototype.patch
cargo test -p bald-input-storage -p bald-memory-advice -p bald-pool > /home/user/bald-arm-current-seed-evidence/tests.log 2>&1
cargo clippy -p bald-input-storage -p bald-native-runtime --all-targets -- -D warnings > /home/user/bald-arm-current-seed-evidence/clippy.log 2>&1
cargo build --release -p bald > /home/user/bald-arm-current-seed-evidence/candidate-build.log 2>&1
cp "$CARGO_TARGET_DIR/release/bald" /home/user/bald-arm-current-seed-evidence/bald-candidate
touch crates/bald-input-storage/src/lib.rs crates/bald-native-runtime/src/lib.rs
cargo build --release -p bald > /home/user/bald-arm-current-seed-evidence/forced-build.log 2>&1
cmp "$CARGO_TARGET_DIR/release/bald" /home/user/bald-arm-current-seed-evidence/bald-candidate > /home/user/bald-arm-current-seed-evidence/forced-identical.txt
uv run --python 3.13 python /home/user/bald-arm-arena-evidence/screen-equal-labels.py /home/user/bald-arm-current-seed /home/user/bald-arm-current-seed-evidence/bald-control /home/user/bald-arm-current-seed-evidence/bald-candidate /home/user/reference/large-cpp/bench /home/user/bald-arm-current-seed-evidence/clang-confirm256.json --workload clang-release --case reuse.fork --rounds 256 > /home/user/bald-arm-current-seed-evidence/clang-confirm256.log 2>&1
uv run --python 3.13 python /home/user/bald-arm-arena-evidence/screen-equal-labels.py /home/user/bald-arm-current-seed /home/user/bald-arm-current-seed-evidence/bald-control /home/user/bald-arm-current-seed-evidence/bald-candidate /home/user/reference/large-cpp/bench /home/user/bald-arm-current-seed-evidence/confirm64.json --workload libmergedlo.so-release --case fresh.fork --rounds 64 > /home/user/bald-arm-current-seed-evidence/confirm64.log 2>&1
