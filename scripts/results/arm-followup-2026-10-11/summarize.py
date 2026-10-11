"""Summarize the completed fixed-sample report without changing raw results."""
import gzip
import json
import math
import sys
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from bench_stats import holm

path = Path(sys.argv[1])
with gzip.open(path, 'rt') if path.suffix == '.gz' else path.open() as stream:
    report = json.load(stream)
assert report['complete'] and not report['failures']
assert len(report['cells']) == report['expected_cells'] == 84
assert report['rounds'] == 12 and report['interim_alpha'] == {}
summary = {'combined_family': report['family'], 'comparisons': {}}
for rival in ['mold', 'control']:
    values = [cell['rival_over_bald'][rival] for cell in report['cells']]
    wins = holm([value['p']['win'] for value in values], 0.05)
    losses = holm([value['p']['loss'] for value in values], 0.05)
    summary['comparisons'][rival] = {
        'geomean_rival_over_bald': math.exp(sum(math.log(v['ratio_ci'][0]) for v in values) / 84),
        'combined_family_verdicts': dict(Counter(v['family_verdict'] for v in values)),
        'rival_only_family': {'comparisons': 84, 'alpha': 0.05,
                              'wins': sum(wins), 'losses': sum(losses),
                              'not_established': 84 - sum(wins) - sum(losses)},
        'not_combined_family_wins': [cell['key'] for cell, value in zip(report['cells'], values)
                                   if value['family_verdict'] != 'win'],
    }
summary['validation_records'] = sum(len(cell['validation']) for cell in report['cells'])
summary['poisoned_reuse_checks'] = dict(Counter(
    v['poisoned_reuse'] for v in report.get('stale_output_validation', {}).values()))
summary['aa_control'] = report.get('aa_control', {})
summary['timed_samples'] = sum(sum(s['round'] >= 0 for s in cell['samples'])
                               for cell in report['cells'])
assert summary['timed_samples'] == 84 * 12 * 3
assert summary['validation_records'] == 84 * 3
assert summary['poisoned_reuse_checks'] == {'passed': 21 * 3}
assert len(summary['aa_control']) == 3
assert all(v['verdict'] not in ['win', 'loss'] for v in summary['aa_control'].values())
path.with_name('summary.json').write_text(json.dumps(summary, indent=2) + '\n')
rows = ['| Case | Control/Bald [95% CI] | Mold/Bald [95% CI] | Adjusted control | Adjusted Mold |',
        '|---|---:|---:|---|---|']
for cell in report['cells']:
    values = cell['rival_over_bald']
    ratios = ['{:.4f} [{:.4f}, {:.4f}]'.format(*values[r]['ratio_ci']) for r in ['control', 'mold']]
    rows.append('| {} | {} | {} | {} | {} |'.format(cell['key'], *ratios,
                values['control']['family_verdict'], values['mold']['family_verdict']))
path.with_name('cells.md').write_text('\n'.join(rows) + '\n')
print(json.dumps({r: summary['comparisons'][r] for r in ['mold', 'control']}, indent=2))
