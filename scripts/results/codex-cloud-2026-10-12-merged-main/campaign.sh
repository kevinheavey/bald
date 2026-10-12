#!/usr/bin/env bash
set -euo pipefail
source /workspace/tooling/bald-env.sh
cd /workspace/bench-cloud/merged-main-2026-10-12
python3 snapshot.py
python3 crossover.py --label calibration --calibration --units 64 --rounds 32 --cpu-limit 1 | tee calibration.log
python3 - <<'PY'
import json
x=json.load(open('calibration.json'));r=x['rows'][0]['ratio'];assert x['status']=='completed' and r[1]>.99 and r[2]<1.01, ('calibration failed; no source-only qualification',r)
PY
python3 crossover.py --label tiny --units 128 --rounds 32 --cpu-limit 1 | tee tiny.log
python3 artifact-matrix.py | tee artifact-matrix.log
python3 artifact-inference.py | tee artifact-inference.log
python3 crossover.py --label corpus --units 16 --rounds 8 --cpu-limit 2 --threads 1,4 --cases chain-9,chain-61,chain-201,chain-2000,cpp-debug,cpp-debug-gc,cpp-release,archive-01-percent,archive-25-percent,archive-100-percent,custom-sections-12288,shared-library-400,ripgrep-debug,ripgrep-release,chain-9-relative,chain-2000-relative | tee corpus.log
python3 crossover.py --label ripgrep-release-precision --units 256 --rounds 8 --cpu-limit 2 --threads 1 --cases ripgrep-release | tee ripgrep-release-precision.log
python3 reference-corpus.py | tee reference-corpus.log
python3 reference-corpus-inference.py | tee reference-corpus-inference.log
