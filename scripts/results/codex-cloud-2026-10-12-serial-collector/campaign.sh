#!/usr/bin/env bash
set -euo pipefail
source /workspace/tooling/bald-env.sh
cd /workspace/bench-cloud/serial-collector-2026-10-12
python3 snapshot-candidate.py
python3 crossover.py --label calibration --calibration --units 128 --rounds 32 --cpu-limit 2 --cases chain-9,archive-100-percent --threads 1 | tee calibration.log
python3 - <<'PY'
import json
x=json.load(open('calibration.json'));passed=all(r['ratio'][1]>=.99 and r['ratio'][2]<=1.01 for r in x['rows']);json.dump(dict(passed=passed,policy='No retry; source gain claims remain unqualified if either control misses its gate',rows=x['rows']),open('calibration-decision.json','w'),indent=2);print('Calibration gate',passed)
PY
cases=chain-9,chain-61,chain-201,chain-2000,cpp-debug,cpp-debug-gc,cpp-release,archive-01-percent,archive-25-percent,archive-100-percent,custom-sections-12288,shared-library-400,ripgrep-debug,ripgrep-release,chain-9-relative,chain-2000-relative
python3 crossover.py --label screen --units 8 --rounds 4 --cpu-limit 2 --cases "$cases" --threads 1,4 | tee screen.log
python3 crossover.py --label focused --units 64 --rounds 16 --cpu-limit 2 --cases archive-100-percent --threads 1 | tee focused.log
python3 crossover.py --label corpus --units 16 --rounds 8 --cpu-limit 2 --cases "$cases" --threads 1,4 | tee corpus.log
python3 artifact-matrix.py | tee artifact-matrix.log
python3 artifact-inference.py | tee artifact-inference.log
