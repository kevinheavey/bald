"""Retain the fixed qualification's results and check its completeness."""
import gzip
import json
from collections import Counter
from pathlib import Path

root = Path(__file__).resolve().parent
report = json.load(gzip.open(root / 'qualified.json.gz'))
assert report['complete'] and not report['failures']
assert len(report['cells']) == 16 and report['rounds'] == 24
assert report['interim_alpha'] == {} and report['family']['comparisons'] == 32
counts = {
    rival: dict(Counter(cell['rival_over_bald'][rival]['family_verdict']
                       for cell in report['cells']))
    for rival in ['control', 'mold']
}
assert counts['mold'] == {'win': 16}
assert counts['control'].get('loss', 0) == 0
assert next(cell for cell in report['cells']
            if cell['key'] == 'libmergedlo.so-release.ext4.fresh.fork'
            )['rival_over_bald']['control']['family_verdict'] == 'win'
assert all(control['verdict'] not in ['win', 'loss']
           for control in report['aa_control'].values())
samples = sum(sample['round'] >= 0 for cell in report['cells']
              for sample in cell['samples'])
assert samples == 1152
assert len(report['stale_output_validation']) == 12
assert all(record['poisoned_reuse'] == 'passed'
           for record in report['stale_output_validation'].values())
validation = sum(len(cell['validation']) for cell in report['cells'])
assert validation == 48
summary = {
    'family': report['family'], 'counts': counts, 'timed_samples': samples,
    'validation_records': validation,
    'poisoned_reuse': report['stale_output_validation'],
    'aa_control': report['aa_control'], 'binaries': report['binaries'],
    'libreoffice': {cell['key']: cell['rival_over_bald']
                   for cell in report['cells'] if 'libmergedlo' in cell['key']},
}
(root / 'summary.json').write_text(json.dumps(summary, indent=2) + '\n')
rows = ['| Case | Incumbent/Bald [95% interval] | Verdict | Mold/Bald [95% interval] | Verdict |',
        '|---|---:|---|---:|---|']
for cell in report['cells']:
    row = [cell['key']]
    for rival in ['control', 'mold']:
        result = cell['rival_over_bald'][rival]
        ratio, lower, upper = result['ratio_ci']
        row += [f'{ratio:.6f} [{lower:.6f}, {upper:.6f}]', result['family_verdict']]
    rows.append('| ' + ' | '.join(row) + ' |')
(root / 'cells.md').write_text('\n'.join(rows) + '\n')
print(json.dumps({'counts': counts, 'timed_samples': samples,
                  'family': report['family'], 'libreoffice': summary['libreoffice']}, indent=2))
