"""Independent current-main primary gain and known-risk safety gate."""
import json
import sys
from pathlib import Path

root = Path(__file__).resolve().parent
sys.path.insert(0, str(next(p for p in root.parents if (p / 'bench_stats.py').is_file())))
from bench_stats import holm, one_sided_p, paired_ratio

values = []
reports = []
for filename, rounds, key in [('confirm64.json',64,'libmergedlo.so-release.fresh.fork'),('clang-confirm256.json',256,'clang-release.reuse.fork')]:
    report = json.load(open(root / filename))
    assert report['complete'] and report['rounds']==rounds and len(report['cells'])==1
    cell=report['cells'][0]
    assert cell['key']==key and len(set(cell['output_sha256'].values()))==1
    times={a:[s['ms'] for s in cell['samples'] if s['arm']==a] for a in ['base','candidate']}
    assert all(len(v)==rounds for v in times.values())
    values.append({'key':key,'ratio_ci':paired_ratio(times['candidate'],times['base']),
                   'p':one_sided_p(times['candidate'],times['base']),
                   'one_sided_99_lower':paired_ratio(times['candidate'],times['base'],level=.98)[1]})
    reports.append(report)
assert reports[0]['binaries']==reports[1]['binaries']
wins=holm([v['p']['win'] for v in values]);losses=holm([v['p']['loss'] for v in values])
for value,win,loss in zip(values,wins,losses):
    value['verdict']='win' if win else 'loss' if loss else 'not_established'
passes=values[1]['one_sided_99_lower']>.995 and values[1]['ratio_ci'][2]>=1
summary={'eligible_to_adopt':not any(losses) and wins[0] and passes,
         'primary':values[0],'clang':values[1],'passes_stricter_clang_gate':passes,
         'binaries':reports[0]['binaries'],'timed_samples':640,
         'family':{'comparisons':2,'alpha':.05,'wins':sum(wins),'losses':sum(losses)}}
(root/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
print(json.dumps(summary,indent=2))
