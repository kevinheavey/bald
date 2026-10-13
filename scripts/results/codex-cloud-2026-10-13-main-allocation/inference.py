"""Predeclared simultaneous source/control contrasts clustered by preparation."""
import collections,hashlib,json,math,statistics,sys
from pathlib import Path
sys.path.insert(0,'/workspace/bench-cloud');import run as c
r=Path(sys.argv[1]);x=json.loads((r/'results.json').read_text());p=json.loads((r/'plan.json').read_text())
assert x['status']=='completed' and x['plan']==p
assert len(x['samples'])==p['planned_links'] and all(s['verified'] for s in x['samples'])
assert x['campaign_start']['nr_throttled']==x['campaign_end']['nr_throttled']
assert all(b['cpu_delta']['nr_throttled']==0 for b in x['blocks'])
cells=sorted({(s['case'],s['threads']) for s in x['samples']});family=2*len(cells);assert family==p['family_contrasts']
assert len(x['blocks'])==p['replicas']*p['blocks']*len(cells)
v={(s['replica'],s['block'],s['case'],s['threads'],s['round'],s['arm']):s['wall_ms'] for s in x['samples']};assert len(v)==p['planned_links']
assert len(x['preparations'])==p['replicas']*3
for arm in p['arms']:
 assert collections.Counter(z['order'].index(arm) for z in x['preparations'] if z['arm']==arm)=={0:p['replicas']//3,1:p['replicas']//3,2:p['replicas']//3}
positions=collections.defaultdict(collections.Counter)
for s in x['samples']:positions[s['replica'],s['block'],s['case'],s['threads'],s['arm']][s['position']]+=1
assert len(positions)==p['replicas']*p['blocks']*len(cells)*3 and all(z=={0:p['rounds']//3,1:p['rounds']//3,2:p['rounds']//3} for z in positions.values())
receipts=json.loads((r/'receipts.json').read_text())
for z in receipts['binaries']:assert c.bench_manifest.sha256(Path(z['path']))==z['compressed_sha256']
rows=[]
for case,threads in cells:
 for numerator,denominator in [('before','after'),('control','before')]:
  logs=[statistics.fmean(math.log(v[u,b,case,threads,i,numerator]/v[u,b,case,threads,i,denominator]) for b in range(p['blocks']) for i in range(p['rounds'])) for u in range(p['replicas'])]
  ratio=c.bench_stats.paired_ratio([1.]*p['replicas'],[math.exp(z) for z in logs],level=1-.05/family)
  rows.append(dict(case=case,threads=threads,numerator=numerator,denominator=denominator,ratio=ratio,preparation_log_ratios=logs))
controls=[z['ratio'] for z in rows if z['numerator']=='control'];bias=max([1]+[z[2] for z in controls]+[1/z[1] for z in controls])
for z in rows:
 if z['numerator']=='before':z.update(corrected_lower=z['ratio'][1]/bias,corrected_upper=z['ratio'][2]*bias,qualified_gain=z['ratio'][1]/bias>1.01,qualified_loss=z['ratio'][2]*bias<.99)
source=[z for z in rows if z['numerator']=='before'];report=dict(status='completed',verified_links=len(v),family_contrasts=family,bias_bound=bias,rows=rows,any_gain=any(z['qualified_gain'] for z in source),any_loss=any(z['qualified_loss'] for z in source))
(r/'inference.json').write_text(json.dumps(report,indent=2)+'\n')
for z in source:print({k:v for k,v in z.items() if k!='preparation_log_ratios'})
print('bias',bias,'any gain',report['any_gain'],'any loss',report['any_loss'])
