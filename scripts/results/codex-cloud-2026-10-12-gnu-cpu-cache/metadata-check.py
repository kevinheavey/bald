"""Fail protocol metadata mistakes before running any timed links."""
import json,subprocess
from pathlib import Path
r=Path('/workspace/bench-cloud/cpu-cache-2026-10-12')
for name in ['artifact-plan.json','crossover-plan.json']:json.loads((r/name).read_text())
subprocess.run(['python3',str(r/'artifact-matrix.py'),'--dry-run'],check=True)
subprocess.run(['python3',str(r/'crossover.py'),'--label','dry-run','--dry-run'],check=True)
print('Both protocol metadata preflights passed')
