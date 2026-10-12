import json,math,sys
from pathlib import Path
sys.path.insert(0,'/workspace/bench-cloud');import run as c
r=Path(__file__).parent;p=json.loads((r/'screen-primary.json').read_text());x=json.loads((r/'screen-corpus.json').read_text());assert p['status']==x['status']=='completed';losses=[]
for row in x['rows']:
 logs=row['unit_log_ratios'];v=c.bench_stats.paired_ratio([1.]*len(logs),[math.exp(z) for z in logs],level=1-.05/32)
 if v[2]<.97:losses.append(dict(case=row['case'],threads=row['threads'],ratio=v))
cases=[row['case'] for row in p['rows'] if row['ratio'][0]>=1.02 and not losses];d=dict(qualification_cases=cases,screen_losses=losses,primary_rows=p['rows'],qualifying_evidence=False);(r/'screen-decision.json').write_text(json.dumps(d,indent=2)+'\n');print('Screen decision',cases,'losses',losses)
