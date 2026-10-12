#!/usr/bin/env bash
set -euo pipefail
source /workspace/tooling/bald-env.sh
r=/workspace/bench-cloud/cpu-cache-2026-10-12
python "$r/crossover.py" --label cross-calibration-fixed --calibration --units 64 --rounds 32 --cpu-limit 1 > "$r/cross-calibration-fixed.log" 2>&1
python - <<'PY'
import json
from pathlib import Path
p=Path('/workspace/bench-cloud/cpu-cache-2026-10-12/cross-calibration-fixed.json');d=json.loads(p.read_text());ratio=d['rows'][0]['ratio']
assert d['status']=='completed' and ratio[1]>=.99 and ratio[2]<=1.01,('Crossover calibration did not qualify',ratio)
PY
python "$r/crossover.py" --label cross-small --units 128 --rounds 32 --cpu-limit 1 > "$r/cross-small.log" 2>&1
python "$r/crossover.py" --label cross-corpus --units 8 --rounds 8 --threads 1,4 --cpu-limit 2 --cases chain-9,chain-61,chain-201,chain-2000,cpp-debug,cpp-debug-gc,cpp-release,archive-01-percent,archive-25-percent,archive-100-percent,custom-sections-12288,shared-library-400,ripgrep-debug,ripgrep-release,chain-9-relative,chain-2000-relative > "$r/cross-corpus.log" 2>&1
