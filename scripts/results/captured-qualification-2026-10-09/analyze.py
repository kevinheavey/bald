"""Verdicts for the 10-09 captured-corpus run under the current contract: each
row's final samples are its 30-pair confirmation when it had one, else its
12-pair primary; 95% t interval, 1% practical margin, Holm across all rows of
both rivals (wins and losses as separate families)."""
import gzip
import json
import math
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parents[1]))
import bench_stats  # noqa: E402

WORK = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT


def rows(name):
    for path, read in ((WORK / (name + '.json'), Path.read_text),
                       (WORK / (name + '.json.gz'), lambda path: gzip.decompress(path.read_bytes()))):
        if path.exists():
            return {(r['project_id'], r['binary'], r['lto_stratum']): r for r in json.loads(read(path))['results']}
    return {}


final = []
for rival in ('mold', 'wild'):
    primary, confirmation = rows(rival + '-primary'), rows(rival + '-confirmation')
    for key, row in sorted(primary.items()):
        row = confirmation.get(key, row)
        if row['errors'] or not row['a_ms'] or len(row['a_ms']) != len(row['b_ms']):
            final.append({'rival': rival, 'key': key, 'verdict': 'unavailable', 'errors': row['errors']})
            continue
        interval = bench_stats.paired_ratio(row['a_ms'], row['b_ms'])
        final.append({'rival': rival, 'key': key, 'pairs': len(row['a_ms']), 'interval': interval,
                      'verdict': bench_stats.verdict(interval), 'p': bench_stats.one_sided_p(row['a_ms'], row['b_ms']),
                      'confirmed': key in confirmation})
measured = [r for r in final if 'p' in r]
for family in ('win', 'loss'):
    for r, rejected in zip(measured, bench_stats.holm([r['p'][family] for r in measured])):
        r['holm_' + family] = rejected
summary = {}
for rival in ('mold', 'wild'):
    mine = [r for r in final if r['rival'] == rival]
    entry = {'verdicts': dict(Counter(r['verdict'] for r in mine)),
             'holm_wins': sum(r.get('holm_win', False) for r in mine),
             'holm_losses': sum(r.get('holm_loss', False) for r in mine)}
    for stratum in ('non-lto', 'full-lto'):
        logs = [math.log(r['interval'][0]) for r in mine if 'interval' in r and r['key'][2] == stratum]
        entry[stratum + '_geomean'] = math.exp(sum(logs) / len(logs)) if logs else None
        entry[stratum + '_rows'] = len(logs)
    entry['not_wins'] = [{'key': r['key'], 'verdict': r['verdict'], 'interval': r.get('interval'),
                          'errors': r.get('errors')} for r in mine if r['verdict'] != 'win']
    summary[rival] = entry
(ROOT / 'verdicts.json.gz').write_bytes(gzip.compress(
    (json.dumps({'summary': summary, 'rows': final}, indent=1, default=list) + '\n').encode(), mtime=0))
print(json.dumps({rival: {k: v for k, v in entry.items() if k != 'not_wins'} for rival, entry in summary.items()}, indent=1))
