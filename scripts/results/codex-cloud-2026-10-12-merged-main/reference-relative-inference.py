"""Report independent-preparation ratios with explicit multiplicity and controls."""
import json,math,statistics,sys
from pathlib import Path
sys.path.insert(0,'/workspace/bench-cloud');import run as c
r=Path(__file__).parent;x=json.loads((r/'reference-relative.json').read_text());assert x['status']=='completed' and len(x['samples'])==1000
cells=sorted({(s['case'],s['threads']) for s in x['samples']});contrasts=[('before','after'),('control','before'),('wild','after'),('mold','after')];rows=[]
for case,threads in cells:
 v={(s['replica'],s['block'],s['round'],s['arm']):s['wall_ms'] for s in x['samples'] if (s['case'],s['threads'])==(case,threads)}
 cell=[]
 for num,den in contrasts:
  logs=[statistics.fmean(math.log(v[p,b,i,num]/v[p,b,i,den]) for b in range(1) for i in range(10)) for p in range(20)]
  ratio=c.bench_stats.paired_ratio([1.]*20,[math.exp(z) for z in logs]);sim=c.bench_stats.paired_ratio([1.]*20,[math.exp(z) for z in logs],level=1-.05/(len(cells)*len(contrasts)))
  cell.append(dict(case=case,threads=threads,numerator=num,denominator=den,ratio=ratio,simultaneous_ratio=sim,preparation_log_ratios=logs))
 ctrl=cell[1]['simultaneous_ratio'];bias=max(1,ctrl[2],1/ctrl[1])
 for row in cell:
  row['negative_control_bias_bound']=bias;row['conservative_lower_ratio']=row['simultaneous_ratio'][1]/bias;row['qualified_win']=row['conservative_lower_ratio']>1.01;row['conservative_upper_ratio']=row['simultaneous_ratio'][2]*bias;row['qualified_loss']=row['conservative_upper_ratio']<.99;rows.append(row)
report=dict(status='completed',family_alpha=.05,contrasts=len(cells)*len(contrasts),method=__doc__,rows=rows)
(r/'reference-relative-inference.json').write_text(json.dumps(report,indent=2)+'\n')
for row in sorted((z for z in rows if z['numerator']=='wild'),key=lambda z:z['ratio'][0]):print(row['case'],row['threads'],row['ratio'],'qualified',row['qualified_win'])
