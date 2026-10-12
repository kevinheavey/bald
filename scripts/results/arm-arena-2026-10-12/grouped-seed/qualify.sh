#!/bin/bash
set -euo pipefail
export PATH=/root/.cargo/bin:/root/.local/bin:$PATH
while systemctl is-active --quiet bald-arm-grouped-screen; do sleep 5; done
cd /home/user/bald-arm-current-seed
python3 - <<'PY' > /home/user/bald-arm-grouped-evidence/discovery-gate.json
import json
r=json.load(open('/home/user/bald-arm-grouped-evidence/screen.json'));assert r['complete'] and len(r['cells'])==8 and not r['failures']
lo=[c for c in r['cells'] if 'libmergedlo' in c['key']];clang=[c for c in r['cells'] if 'clang' in c['key']]
supports=all(c['rival_over_bald']['control']['ratio_ci'][0]>1 for c in lo) and all(c['rival_over_bald']['control']['ratio_ci'][2]>=1 for c in clang)
print(json.dumps({'supports_independent_confirmation':supports},indent=2))
assert supports, 'Discovery does not support next stage'
PY
uv run --python 3.13 python /home/user/bald-arm-arena-evidence/screen-equal-labels.py /home/user/bald-arm-current-seed /home/user/bald-arm-current-seed-evidence/bald-control /home/user/bald-arm-grouped-evidence/bald-candidate /home/user/reference/large-cpp/bench /home/user/bald-arm-grouped-evidence/clang-confirm512.json --workload clang-release --case reuse.fork --rounds 512 > /home/user/bald-arm-grouped-evidence/clang-confirm512.log 2>&1
uv run --python 3.13 python /home/user/bald-arm-arena-evidence/screen-equal-labels.py /home/user/bald-arm-current-seed /home/user/bald-arm-current-seed-evidence/bald-control /home/user/bald-arm-grouped-evidence/bald-candidate /home/user/reference/large-cpp/bench /home/user/bald-arm-grouped-evidence/confirm64.json --workload libmergedlo.so-release --case fresh.fork --rounds 64 > /home/user/bald-arm-grouped-evidence/confirm64.log 2>&1
uv run --python 3.13 python - <<'PY' > /home/user/bald-arm-grouped-evidence/safety-summary.json
import json,sys
sys.path.insert(0,'scripts')
from bench_stats import paired_ratio
r=json.load(open('/home/user/bald-arm-grouped-evidence/clang-confirm512.json'));assert r['complete'] and r['rounds']==512 and len(r['cells'])==1
c=r['cells'][0];assert len(set(c['output_sha256'].values()))==1
v={a:[s['ms'] for s in c['samples'] if s['arm']==a] for a in ['base','candidate']};assert all(len(t)==512 for t in v.values())
ratio=paired_ratio(v['candidate'],v['base']);lower=paired_ratio(v['candidate'],v['base'],level=.98)[1];passes=lower>.995 and ratio[2]>=1
print(json.dumps({'control_over_candidate':ratio,'one_sided_99_lower':lower,'excludes_slowdown_over_half_percent':lower>.995,'no_established_zero_margin_slowdown':ratio[2]>=1,'passes_stricter_gate':passes},indent=2))
PY
python3 - <<'PY'
import json
assert json.load(open('/home/user/bald-arm-grouped-evidence/safety-summary.json'))['passes_stricter_gate'], 'Final stricter safety gate failed; no matrix/adoption'
PY
uv run --python 3.13 python /home/user/bald-lo-evidence/run-fixed.py /home/user/bald-arm-current-seed --inputs /home/user/reference/large-cpp/bench --bald /home/user/bald-arm-grouped-evidence/bald-candidate --rival control=/home/user/bald-arm-current-seed-evidence/bald-control --rival mold=/home/user/reference/mold/target/release/mold --reference /root/.rustup/toolchains/1.99.0-aarch64-unknown-linux-gnu/lib/rustlib/aarch64-unknown-linux-gnu/bin/gcc-ld/ld.lld --workload libmergedlo.so-release --workload tensorflow-release --workload firefox-debug-arm64 --workload clang-release --workload blender-release --workload godot-release --filesystem ext4 --settle 1.5 --output-root /home/user/bald-arm-grouped-evidence/qualified-out --json /home/user/bald-arm-grouped-evidence/qualified.json > /home/user/bald-arm-grouped-evidence/qualified.log 2>&1
