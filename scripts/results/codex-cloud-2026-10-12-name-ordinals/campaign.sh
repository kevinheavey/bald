#!/usr/bin/env bash
set -euo pipefail
source /workspace/tooling/bald-env.sh
cd /workspace/bench-cloud/name-ordinals-2026-10-12
python3 snapshot-candidate.py
python3 crossover.py --label screen-primary --units 16 --rounds 16 --cpu-limit 2 --cases archive-100-percent,custom-sections-12288,cpp-debug-gc --threads 1 | tee screen-primary.log
cases=chain-9,chain-61,chain-201,chain-2000,cpp-debug,cpp-debug-gc,cpp-release,archive-01-percent,archive-25-percent,archive-100-percent,custom-sections-12288,shared-library-400,ripgrep-debug,ripgrep-release,chain-9-relative,chain-2000-relative
python3 crossover.py --label screen-corpus --units 8 --rounds 4 --cpu-limit 2 --cases "$cases" --threads 1,4 | tee screen-corpus.log
python3 screen-decision.py | tee screen-decision.log
chosen=$(python3 - <<'CHECK'
import json
print(','.join(json.load(open('screen-decision.json'))['qualification_cases']))
CHECK
)
if [ -z "$chosen" ]; then exit 0; fi
python3 crossover.py --label calibration --calibration --units 128 --rounds 32 --cpu-limit 2 --cases "$chosen" --threads 1 | tee calibration.log
python3 crossover.py --label focused --units 128 --rounds 32 --cpu-limit 2 --cases "$chosen" --threads 1 | tee focused.log
python3 crossover.py --label corpus --units 16 --rounds 8 --cpu-limit 2 --cases "$cases" --threads 1,4 | tee corpus.log
python3 qualification-decision.py | tee qualification-decision.log
for case in archive-100-percent custom-sections-12288 cpp-debug-gc; do
 if python3 - "$case" <<'CHECK'
import json,sys
sys.exit(0 if sys.argv[1] in json.load(open('qualification-decision.json'))['confirmation_cases'] else 1)
CHECK
 then
  rm -rf /tmp/bald-name-ordinals-crossover-20261012
  python3 artifact-matrix.py --label "artifact-$case" --case "$case" | tee "artifact-$case.log"
  python3 artifact-inference.py --label "artifact-$case" | tee "artifact-$case-inference.log"
 fi
done
