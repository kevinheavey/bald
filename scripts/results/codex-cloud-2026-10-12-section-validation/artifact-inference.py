"""Independent preparation-cluster inference with simultaneous intervals and a same-code control."""
import argparse,json,math,statistics,sys
from pathlib import Path
sys.path.insert(0,'/workspace/bench-cloud');import run as c
p=argparse.ArgumentParser();p.add_argument('--label',required=True);args=p.parse_args();r=Path(__file__).parent;x=json.loads((r/(args.label+'.json')).read_text());a=x['arguments'];assert x['status']=='completed' and len(x['samples'])==48*4*24*4
v={(s['replica'],s['block'],s['round'],s['arm']):s['wall_ms'] for s in x['samples']};rows=[]
for num,den in [('before','after'),('control','before'),('wild','after'),('wild','before')]:
 logs=[statistics.fmean(math.log(v[p,b,i,num]/v[p,b,i,den]) for b in range(a['blocks']) for i in range(a['rounds'])) for p in range(a['replicas'])];ratio=c.bench_stats.paired_ratio([1.]*len(logs),[math.exp(z) for z in logs],level=1-.05/12);rows.append(dict(numerator=num,denominator=den,ratio=ratio,preparation_log_ratios=logs))
control=rows[1]['ratio'];bias=max(1,control[2],1/control[1])
for row in rows:row.update(conservative_lower_ratio=row['ratio'][1]/bias,conservative_upper_ratio=row['ratio'][2]*bias,qualified_win=row['ratio'][1]/bias>1.01,qualified_loss=row['ratio'][2]*bias<.99)
report=dict(status='completed',method=__doc__,family_alpha=.05,contrasts=12,case=x['arguments']['case'],negative_control=dict(ratio=control,bias_bound=bias),median_wall_ms={arm:statistics.median(s['wall_ms'] for s in x['samples'] if s['arm']==arm) for arm in ['before','after','control','wild']},rows=rows)
(r/(args.label+'-inference.json')).write_text(json.dumps(report,indent=2)+'\n')
for row in rows:print(row['numerator']+'/'+row['denominator'],row['ratio'],'qualified win/loss',row['qualified_win'],row['qualified_loss'],'corrected lower',row['conservative_lower_ratio'])
