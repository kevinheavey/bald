#!/bin/bash
set -euo pipefail
export PATH=/root/.cargo/bin:/root/.local/bin:$PATH
while systemctl is-active --quiet bald-arm-seed-safety; do sleep 5; done
cd /home/user/bald-lo
uv run --python 3.13 python - <<'PY' > /home/user/bald-arm-seed-evidence/safety-summary.json
import json,sys
sys.path.insert(0,'scripts')
from bench_stats import paired_ratio
r=json.load(open('/home/user/bald-arm-seed-evidence/clang-confirm256.json'))
assert r['complete'] and r['rounds']==256 and len(r['cells'])==1
c=r['cells'][0];assert len(set(c['output_sha256'].values()))==1
v={a:[s['ms'] for s in c['samples'] if s['arm']==a] for a in ['base','candidate']}
assert all(len(t)==256 for t in v.values())
ratio=paired_ratio(v['candidate'],v['base']); lower=paired_ratio(v['candidate'],v['base'],level=.98)[1]
print(json.dumps({'control_over_candidate':ratio,'one_sided_99_lower':lower,'excludes_slowdown_over_one_percent':lower>.99},indent=2))
PY
python3 - <<'PY'
import json
assert json.load(open('/home/user/bald-arm-seed-evidence/safety-summary.json'))['excludes_slowdown_over_one_percent'], 'Final safety gate failed; no qualification or adoption'
PY
python3 - <<'MANIFEST'
from pathlib import Path
p=Path('crates/bald-input-storage/Cargo.toml')
s=p.read_text().replace('bald-memory-advice = { path = "../bald-memory-advice" }\nlibc.workspace = true\n','')
s=s.replace('[lints]', '[target.\'cfg(all(target_os = "linux", target_arch = "aarch64"))\'.dependencies]\nbald-memory-advice = { path = "../bald-memory-advice" }\nlibc.workspace = true\n\n[lints]')
p.write_text(s)
MANIFEST
CARGO_TARGET_DIR=/home/user/bald-arm-opt/target cargo build --release -p bald > /home/user/bald-arm-seed-evidence/targeted-build.log 2>&1
python3 /home/user/bald-arm-seed-evidence/compare-loaded.py /home/user/bald-arm-seed-evidence/bald-candidate /home/user/bald-arm-opt/target/release/bald > /home/user/bald-arm-seed-evidence/targeted-loaded.json
python3 - <<'VERIFY'
import json
r=json.load(open('/home/user/bald-arm-seed-evidence/targeted-loaded.json'))
assert set(r['changed_sections']) <= {'.note.gnu.build-id'}, 'Runtime changed; stop and requalify'
VERIFY
uv run --python 3.13 python /home/user/bald-lo-evidence/run-fixed.py /home/user/bald-lo --inputs /home/user/reference/large-cpp/bench --bald /home/user/bald-arm-seed-evidence/bald-candidate --rival control=/home/user/bald-arm-arena-evidence/bald-current-control --rival mold=/home/user/reference/mold/target/release/mold --reference /root/.rustup/toolchains/1.99.0-aarch64-unknown-linux-gnu/lib/rustlib/aarch64-unknown-linux-gnu/bin/gcc-ld/ld.lld --workload libmergedlo.so-release --workload tensorflow-release --workload firefox-debug-arm64 --workload clang-release --workload blender-release --workload godot-release --filesystem ext4 --settle 1.5 --output-root /home/user/bald-arm-seed-evidence/qualified-out --json /home/user/bald-arm-seed-evidence/qualified.json > /home/user/bald-arm-seed-evidence/qualified.log 2>&1
uv run --python 3.13 python /home/user/bald-arm-arena-evidence/screen-equal-labels.py /home/user/bald-lo /home/user/bald-arm-arena-evidence/bald-current-control /home/user/bald-arm-seed-evidence/bald-candidate /home/user/reference/large-cpp/bench /home/user/bald-arm-seed-evidence/confirm64.json --workload libmergedlo.so-release --case fresh.fork --rounds 64 > /home/user/bald-arm-seed-evidence/confirm64.log 2>&1
