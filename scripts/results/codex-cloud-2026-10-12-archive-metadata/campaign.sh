#!/usr/bin/env bash
set -euo pipefail
source /workspace/tooling/bald-env.sh
cd /workspace/bench-cloud/archive-metadata-2026-10-12
python3 crossover.py --label calibration --calibration --units 128 --rounds 32 --cpu-limit 2 --cases archive-100-percent --threads 1 | tee calibration.log
python3 crossover.py --label focused --units 128 --rounds 32 --cpu-limit 2 --cases archive-100-percent --threads 1 | tee focused.log
cases=chain-9,chain-61,chain-201,chain-2000,cpp-debug,cpp-debug-gc,cpp-release,archive-01-percent,archive-25-percent,archive-100-percent,custom-sections-12288,shared-library-400,ripgrep-debug,ripgrep-release,chain-9-relative,chain-2000-relative
python3 crossover.py --label corpus --units 16 --rounds 8 --cpu-limit 2 --cases "$cases" --threads 1,4 | tee corpus.log
if python3 - <<'CHECK'
import json,sys
cal=json.load(open('calibration.json'));focus=json.load(open('focused.json')); passed=all(r['ratio'][1]>=.99 and r['ratio'][2]<=1.01 for r in cal['rows']);gain=focus['rows'][0]['ratio'][1]>1.01;decision=dict(calibration_passed=passed,focused_gain=gain,run_confirmation=passed and gain);json.dump(decision,open('preconfirmation-decision.json','w'),indent=2);print(decision);sys.exit(0 if passed and gain else 1)
CHECK
then
 python3 artifact-matrix.py | tee artifact-matrix.log
 python3 artifact-inference.py | tee artifact-inference.log
fi
