"""Confidence intervals across independent executable preparations, with a negative control."""
import json,math,statistics,sys
from pathlib import Path
sys.path.insert(0,'/workspace/bench-cloud');import run as c
r=Path('/workspace/bench-cloud/merged-main-2026-10-12');x=json.loads((r/'artifact-matrix.json').read_text());assert x['status']=='completed' and len(x['samples'])==32000
values={(s['replica'],s['block'],s['round'],s['arm']):s['wall_ms'] for s in x['samples']};rows=[]
for numerator,denominator in [('before','after'),('control','before'),('wild','after'),('mold','after'),('wild','before'),('mold','before')]:
 logs=[statistics.fmean(math.log(values[rp,b,i,numerator]/values[rp,b,i,denominator]) for b in range(8) for i in range(40)) for rp in range(20)]
 ratio=c.bench_stats.paired_ratio([1.0]*20,[math.exp(v) for v in logs],level=1-.05/6)
 rows.append(dict(numerator=numerator,denominator=denominator,ratio=ratio,verdict=c.bench_stats.verdict(ratio),preparation_log_ratios=logs))
control=rows[1]['ratio'];bias=max(1,control[2],1/control[1])
for row in rows:
 row['conservative_lower_ratio']=row['ratio'][1]/bias
 row['qualified_win']=row['verdict']=='win' and row['conservative_lower_ratio']>1.01
report=dict(status='completed',method='Twenty preparation-cluster means; six simultaneous Bonferroni intervals at family alpha=.05; no trimming or pooling; negative-control uncertainty additionally subtracted from positive lower bounds',negative_control=dict(ratio=control,bias_bound=bias),median_wall_ms={arm:statistics.median(s['wall_ms'] for s in x['samples'] if s['arm']==arm) for arm in ['before','after','control','wild','mold']},rows=rows)
(r/'artifact-inference.json').write_text(json.dumps(report,indent=2)+'\n');print('Negative-control bias bound',bias)
for row in rows:print(row['numerator']+'/'+row['denominator'],row['ratio'],'qualified',row['qualified_win'],'conservative lower',row['conservative_lower_ratio'])
