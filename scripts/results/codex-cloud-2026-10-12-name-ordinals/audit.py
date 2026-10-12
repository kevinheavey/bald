import hashlib,json,math,sys
from pathlib import Path
sys.path.insert(0,'/workspace/bench-cloud');import run as c
r=Path(__file__).parent;cohorts=[];links=0
def cohort(label,expected,units,family):
 global links
 x=json.loads((r/(label+'.json')).read_text());assert x['status']=='completed' and len(x['samples'])==expected and len(x['epochs'])==units*2;assert all(s['verified'] for s in x['samples']);assert all(e['cpu_delta']['nr_throttled']==0 for e in x['epochs']);assert len({(s['unit'],s['epoch'],s['round'],s['case'],s['threads'],s['arm']) for s in x['samples']})==expected;rows=[]
 for row in x['rows']:
  logs=row['unit_log_ratios'];v=c.bench_stats.paired_ratio([1.]*len(logs),[math.exp(z) for z in logs],level=1-.05/family);rows.append(dict(case=row['case'],threads=row['threads'],ratio=v,verdict=c.bench_stats.verdict(v)))
 result=dict(label=label,verified_links=expected,zero_throttle=True,rows=rows);cohorts.append(result);links+=expected;return rows
primary=cohort('screen-primary',3072,16,3);screen=cohort('screen-corpus',4096,8,32);d=json.loads((r/'screen-decision.json').read_text());chosen=d['qualification_cases'];confirmations=[];losses=[]
if chosen:
 controls=cohort('calibration',16384*len(chosen),128,3);focused=cohort('focused',16384*len(chosen),128,3);corpus=cohort('corpus',16384,16,32);losses=[v for v in corpus if v['ratio'][2]<.99];q=json.loads((r/'qualification-decision.json').read_text())
 for case in q['confirmation_cases']:
  x=json.loads((r/('artifact-'+case+'.json')).read_text());assert x['status']=='completed' and len(x['samples'])==18432;assert all(s['verified'] for s in x['samples']);assert all(e['cpu_delta']['nr_throttled']==0 for e in x['blocks']);assert len({(s['replica'],s['block'],s['round'],s['arm']) for s in x['samples']})==18432;confirmations.append(json.loads((r/('artifact-'+case+'-inference.json')).read_text()));links+=18432
receipts=json.loads((r/'receipts.json').read_text())
for b in receipts['binaries']:assert hashlib.sha256(Path(b['path']).read_bytes()).hexdigest()==b['sha256']
wins=[x['case'] for x in confirmations if x['rows'][0]['qualified_win']];report=dict(status='passed',verified_links=links,screen_decision=d,cohorts=cohorts,confirmations=confirmations,qualified_primary_wins=wins,screen_losses=losses,retained=bool(wins and not losses));(r/'audit.json').write_text(json.dumps(report,indent=2)+'\n');print({k:v for k,v in report.items() if k not in ['cohorts','confirmations','screen_decision']})
