#!/usr/bin/env python3
"""One independent fixed-count follow-up for every first-stage inconclusive case."""
import json
from pathlib import Path
import subprocess
import sys

directory = Path(__file__).resolve().parent
sys.path.insert(0, str(directory.parents[1]))
import bench_stats

initial = json.loads((directory / 'measurements.json').read_text())
names = initial['noninferiority']['inconclusive']
plan = {'cases': names, 'rounds_per_case': 4000, 'suite_alpha': 0.025,
        'initial_suite_alpha': 0.025, 'combined_alpha_at_most': 0.05,
        'stopping': 'fixed count, no pooling and no further looks'}
(directory / 'follow-up-plan.json').write_text(json.dumps(plan, indent=2) + '\n')
for name in names:
    subprocess.run([sys.executable, str(directory / 'reproduce.py'),
                    initial['builds']['base']['path'], initial['builds']['cand']['path'],
                    '--baseline-revision', initial['baseline_revision'],
                    '--candidate-revision', initial['candidate_revision'], '--rounds', '4000',
                    '--case', name, '--output', str(directory / f'follow-up-{name}.json')], check=True)
rows = {name: json.loads((directory / f'follow-up-{name}.json').read_text())['cases'][name]
        for name in names}
decisions = bench_stats.holm([rows[name]['noninferiority_p_1_percent'] for name in names], alpha=0.025)
result = dict(plan, cleared=[name for name, clear in zip(names, decisions) if clear],
              inconclusive=[name for name, clear in zip(names, decisions) if not clear])
(directory / 'follow-up-verdict.json').write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps(result), flush=True)
