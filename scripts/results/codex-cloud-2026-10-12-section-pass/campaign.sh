#!/usr/bin/env bash
set -euo pipefail
source /workspace/tooling/bald-env.sh
cd /workspace/bench-cloud/section-pass-2026-10-12
python3 crossover.py --label calibration --calibration --units 128 --rounds 32 --cpu-limit 2 --cases custom-sections-12288,archive-100-percent --threads 1 | tee calibration.log
python3 crossover.py --label focused --units 128 --rounds 32 --cpu-limit 2 --cases custom-sections-12288,archive-100-percent --threads 1 | tee focused.log
cases=chain-9,chain-61,chain-201,chain-2000,cpp-debug,cpp-debug-gc,cpp-release,archive-01-percent,archive-25-percent,archive-100-percent,custom-sections-12288,shared-library-400,ripgrep-debug,ripgrep-release,chain-9-relative,chain-2000-relative
python3 crossover.py --label corpus --units 16 --rounds 8 --cpu-limit 2 --cases "$cases" --threads 1,4 | tee corpus.log
python3 decision.py | tee decision.log
for case in custom-sections-12288 archive-100-percent; do
 if python3 - "$case" <<'CHECK'
import json,sys
x=json.load(open('preconfirmation-decision.json'));sys.exit(0 if sys.argv[1] in x['confirmation_cases'] else 1)
CHECK
 then
  python3 artifact-matrix.py --label "artifact-$case" --case "$case" | tee "artifact-$case.log"
  python3 artifact-inference.py --label "artifact-$case" | tee "artifact-$case-inference.log"
 fi
done
