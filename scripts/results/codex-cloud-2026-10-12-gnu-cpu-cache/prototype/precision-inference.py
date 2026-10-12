"""Fixed five-comparison family; independent blocks; independent-copy A/A gate."""
import json,math,statistics,sys
from pathlib import Path
sys.path.insert(0,'/workspace/bench-cloud');import run as c
r=Path('/workspace/bench-cloud/cpu-startup-2026-10-11')
x=json.loads((r/'replica-precision-cpu2.json').read_text());aa=json.loads((r/'replica-calibration-cpu2.json').read_text())
assert x['status']==aa['status']=='completed'
assert len(x['samples'])==32768 and len(aa['samples'])==16384
parity=aa['rows'][0]['ratio'];calibrated=parity[1]>=.99 and parity[2]<=1.01
values={}
for s in x['samples']:values[s['block'],s['round'],s['arm']]=s['wall_ms']
rows=[]
for numerator,denominator in [('before','after'),('wild','after'),('mold','after'),('wild','before'),('mold','before')]:
 logs=[statistics.fmean(math.log(values[b,i,numerator]/values[b,i,denominator]) for i in range(32)) for b in range(256)]
 ratio=c.bench_stats.paired_ratio([1.0]*256,[math.exp(v) for v in logs],level=1-.05/5)
 rows.append(dict(numerator=numerator,denominator=denominator,ratio=ratio,verdict=c.bench_stats.verdict(ratio),block_log_ratios=logs))
report=dict(status='completed',method='256 independent block means; five simultaneous intervals with Bonferroni family alpha=.05; fresh independent executable preparation',calibration=dict(ratio=parity,passes_one_percent_parity=calibrated),median_wall_ms={arm:statistics.median(s['wall_ms'] for s in x['samples'] if s['arm']==arm) for arm in ['before','after','wild','mold']},rows=rows)
(r/'precision-inference.json').write_text(json.dumps(report,indent=2)+'\n')
print('Independent-copy calibration:',parity,'passes',calibrated)
print('Medians (descriptive):',report['median_wall_ms'])
for row in rows:print(row['numerator']+'/'+row['denominator'],row['ratio'],row['verdict'])
