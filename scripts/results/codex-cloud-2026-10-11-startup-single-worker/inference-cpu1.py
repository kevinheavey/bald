"""Fixed-family confirmation: block-clustered intervals, Bonferroni across nine comparisons."""
import json,math,statistics,sys
from pathlib import Path
sys.path.insert(0,'/workspace/bench-cloud');import run as c
r=Path('/workspace/bench-cloud/startup-threads-2026-10-11')
x=json.loads((r/'small-reference-confirmation-cpu1.json').read_text());aa=json.loads((r/'calibration-cpu1.json').read_text())
assert x['status']==aa['status']=='completed'
assert len(x['samples'])==12288 and len(aa['samples'])==16384
parity=aa['rows'][0]['ratio'];calibrated=parity[1]>=.99 and parity[2]<=1.01
rows=[]
for case in ['chain-9','chain-61','chain-201']:
 for rival in ['before','wild','mold']:
  logs=[]
  for block in range(32):
   values={(s['arm'],s['round']):s['wall_ms'] for s in x['samples'] if s['case']==case and s['block']==block}
   logs.append(statistics.fmean(math.log(values[(rival,i)]/values[('after',i)]) for i in range(32)))
  ratio=c.bench_stats.paired_ratio([1.0]*32,[math.exp(v) for v in logs],level=1-.05/9)
  rows.append(dict(case=case,rival=rival,ratio=ratio,verdict=c.bench_stats.verdict(ratio),block_log_ratios=logs))
report=dict(status='completed',method='32 independent block means per cell; nine simultaneous confidence intervals with Bonferroni family alpha=.05',calibration=dict(ratio=parity,passes_one_percent_parity=calibrated),scope='Fresh-process grouped warm-CPU small-link confirmation on this host with one-CPU affinity for every linker arm; tmpfs executable snapshots, overlayfs outputs; not idle-cadence or cross-host qualification',rows=rows)
(r/'inference-cpu1.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
