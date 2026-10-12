"""Predeclared inline-geometry inference clustered by independent preparation."""
import collections,hashlib,json,math,statistics,sys
from pathlib import Path
sys.path.insert(0,'/workspace/bench-cloud');import run as c
r=Path(__file__).parent;x=json.loads((r/'results.json').read_text());p=json.loads((r/'plan.json').read_text());assert x['plan']==p and x['status']=='completed'
assert len(x['samples'])==27648 and all(s['verified'] for s in x['samples'])
v={(s['replica'],s['block'],s['case'],s['round'],s['arm']):s['wall_ms'] for s in x['samples']};assert len(v)==27648
assert len(x['blocks'])==384 and all(b['cpu_delta']['nr_throttled']==0 for b in x['blocks']);assert len({(b['replica'],b['block'],b['case']) for b in x['blocks']})==384
assert x['campaign_end']['nr_throttled']==x['campaign_start']['nr_throttled']
assert len(x['preparations'])==144 and len({(z['replica'],z['arm']) for z in x['preparations']})==144
for arm in p['arms']:assert collections.Counter(z['order'].index(arm) for z in x['preparations'] if z['arm']==arm)=={0:16,1:16,2:16}
positions=collections.defaultdict(collections.Counter)
for s in x['samples']:positions[s['replica'],s['block'],s['case'],s['arm']][s['position']]+=1
assert len(positions)==48*4*2*3 and all(z=={0:8,1:8,2:8} for z in positions.values())
receipts=json.loads((r/'receipts.json').read_text())
for image in receipts['binaries']:assert hashlib.sha256(Path(image['path']).read_bytes()).hexdigest()==image['sha256']
rows=[]
for case in p['cases']:
 for num,den in [('before','after'),('control','before')]:
  logs=[statistics.fmean(math.log(v[replica,block,case,i,num]/v[replica,block,case,i,den]) for block in range(4) for i in range(24)) for replica in range(48)]
  ratio=c.bench_stats.paired_ratio([1.]*48,[math.exp(z) for z in logs],level=1-.05/4);rows.append(dict(case=case,numerator=num,denominator=den,ratio=ratio,preparation_log_ratios=logs))
controls=[z['ratio'] for z in rows if z['numerator']=='control'];bias=max([1]+[z[2] for z in controls]+[1/z[1] for z in controls])
for row in rows:
 if row['numerator']=='before':row.update(bias_bound=bias,corrected_lower=row['ratio'][1]/bias,corrected_upper=row['ratio'][2]*bias,qualified_loss=row['ratio'][2]*bias<.99,qualified_gain=row['ratio'][1]/bias>1.01)
source={z['case']:z for z in rows if z['numerator']=='before'}
report=dict(status='completed',verified_links=27648,simultaneous_contrasts=4,rows=rows,bias_bound=bias,retained=bool(any(z['qualified_gain'] for z in source.values()) and not any(z['qualified_loss'] for z in source.values())),scope='Original candidate / inline-geometry prototype, not baseline30bb or Wild comparison; broader new-source validation required for promotion')
(r/'inference.json').write_text(json.dumps(report,indent=2)+'\n')
for row in rows:print({k:v for k,v in row.items() if k!='preparation_log_ratios'})
print('retained',report['retained'])
